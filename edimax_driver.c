#include <stdio.h>
#include <stdarg.h>
#include <time.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <fcntl.h>
#include <errno.h>
#include <signal.h>
#include <pthread.h>
#include <poll.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <spawn.h>
#include <dispatch/dispatch.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <sys/sysctl.h>
#include <sys/wait.h>
#include <libkern/OSByteOrder.h>
#include <SystemConfiguration/SystemConfiguration.h>
#include <sys/ioctl.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <sys/syslimits.h>
#include <net/if.h>
#include <net/bpf.h>

#include <CoreFoundation/CoreFoundation.h>
#include <IOKit/IOKitLib.h>
#include <IOKit/IOCFPlugIn.h>
#include <IOKit/usb/IOUSBLib.h>

#ifndef EDIMAX_VERSION
#define EDIMAX_VERSION "development"
#endif

// ============================================================================
// ASIX AX88179 Hardware Constants
// ============================================================================
#define AX_ACCESS_MAC           0x01
#define AX_ACCESS_PHY           0x02
#define AX88179_PHY_ID          0x03

#define AX_RX_CTL               0x0b
    #define AX_RX_CTL_DROPCRCERR 0x0100
    #define AX_RX_CTL_IPE       0x0200
    #define AX_RX_CTL_START     0x0080
    #define AX_RX_CTL_AP        0x0020
    #define AX_RX_CTL_AB        0x0008
    #define AX_RX_CTL_AMALL     0x0002

#define AX_NODE_ID              0x10

#define AX_MEDIUM_STATUS_MODE   0x22
    #define AX_MEDIUM_GIGAMODE  0x01
    #define AX_MEDIUM_FULL_DUPLEX 0x02
    #define AX_MEDIUM_EN_125MHZ 0x08
    #define AX_MEDIUM_RXFLOW_CTRLEN 0x10
    #define AX_MEDIUM_TXFLOW_CTRLEN 0x20
    #define AX_MEDIUM_RECEIVE_EN 0x100
    #define AX_MEDIUM_PS        0x200

#define AX_PHYPWR_RSTCTL        0x26
    #define AX_PHYPWR_RSTCTL_IPRL 0x0020

#define AX_RX_BULKIN_QCTRL      0x2e
#define AX_CLK_SELECT           0x33
    #define AX_CLK_SELECT_BCS   0x01
    #define AX_CLK_SELECT_ACS   0x02

#define AX_RXCOE_CTL            0x34
#define AX_TXCOE_CTL            0x35

#define AX_PAUSE_WATERLVL_HIGH  0x54
#define AX_PAUSE_WATERLVL_LOW   0x55

#define MII_BMCR                0x00
    #define BMCR_ANENABLE       0x1000
    #define BMCR_ANRESTART      0x0200

#define MII_BMSR                0x01
    #define BMSR_LSTATUS        0x0004

#define MII_ADVERTISE           0x04
#define MII_CTRL1000            0x09

#define GMII_PHY_PHYSR          0x11
    #define GMII_PHY_PHYSR_SMASK 0xc000
    #define GMII_PHY_PHYSR_GIGA 0x8000
    #define GMII_PHY_PHYSR_100  0x4000
    #define GMII_PHY_PHYSR_FULL 0x2000
    #define GMII_PHY_PHYSR_LINK 0x0400

#define PHYSICAL_LINK_STATUS    0x02
#define AX_USB_SS               0x04
#define AX_USB_HS               0x02
#define MAX_FRAME_SIZE          1518

#define USB_RX_BUF_SIZE         65536
#define BPF_BUF_SIZE            262144
#define TX_ATTEMPTS             3
#define RX_MALFORMED_LIMIT      8
#define WAKE_THRESHOLD_NS       500000000LL
#define LOG_PATH                "/private/var/log/edimax_driver.log"
#define LOG_MAX_SIZE            (1024 * 1024)

enum { RX_FORWARDED = 0, RX_MALFORMED = -1, RX_INJECT_FAILED = -2 };

static volatile sig_atomic_t g_running = 1;
static int g_wakeup_fd[2] = {-1, -1};
static atomic_bool g_session_active;
static atomic_bool g_link_ready;
static IOUSBDeviceInterface182 **g_dev;
static IOUSBInterfaceInterface550 **g_intf;
static UInt8 g_bulk_in, g_bulk_out;
static UInt16 g_max_packet;
static int g_bpf_fd = -1;
static u_int g_bpf_buf_size;
static atomic_uint_fast64_t g_rx_packets, g_rx_bytes, g_tx_packets, g_tx_bytes;
static atomic_uint_fast64_t g_rx_errors, g_tx_errors;
// Causes behind the totals above. Empty transfers and recovered timeouts are not errors.
static atomic_uint_fast64_t g_rx_crc, g_rx_dropped, g_rx_length, g_rx_inject, g_rx_malformed, g_rx_usb;
static atomic_uint_fast64_t g_rx_empty, g_tx_timeouts;

__attribute__((format(printf, 2, 3)))
static void log_message(FILE *stream, const char *format, ...) {
    char line[512];
    time_t now = time(NULL);
    struct tm local;
    size_t used = localtime_r(&now, &local) ? strftime(line, sizeof(line), "%Y-%m-%d %H:%M:%S ", &local) : 0;
    va_list arguments;
    va_start(arguments, format);
    vsnprintf(line + used, sizeof(line) - used, format, arguments);
    va_end(arguments);
    fputs(line, stream);
}

static void log_errno(const char *what) {
    log_message(stderr, "%s: %s\n", what, strerror(errno));
}

// launchd keeps the log open, so renaming it would not redirect output: copy one old generation, then truncate.
// Lines written by other threads between the copy and the truncation can be lost.
static int rotate_log(int fd, const char *expected_path, off_t max_size) {
    struct stat info;
    char path[PATH_MAX], old_path[PATH_MAX], buffer[16384];
    if (fstat(fd, &info) < 0 || !S_ISREG(info.st_mode) || info.st_size <= max_size ||
        fcntl(fd, F_GETPATH, path) < 0 || strcmp(path, expected_path) != 0) return 0;
    int flags = fcntl(fd, F_GETFL);
    if (flags < 0 || fcntl(fd, F_SETFL, flags | O_APPEND) < 0) return -1;
    if (snprintf(old_path, sizeof(old_path), "%s.1", path) >= (int)sizeof(old_path)) return -1;
    int input = open(path, O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
    int output = open(old_path, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC | O_NOFOLLOW, 0644);
    int result = input >= 0 && output >= 0 ? 0 : -1;
    while (result == 0) {
        ssize_t length = read(input, buffer, sizeof(buffer));
        if (length == 0) break;
        if (length < 0 || write(output, buffer, (size_t)length) != length) result = -1;
    }
    if (input >= 0) close(input);
    if (output >= 0) close(output);
    // Truncate even if the copy failed; an unbounded log is worse than a lost generation.
    if (ftruncate(fd, 0) < 0) result = -1;
    return result;
}

static void sig_handler(int sig) {
    (void)sig;
    g_running = 0;
    if (g_wakeup_fd[1] >= 0) {
        ssize_t unused = write(g_wakeup_fd[1], "", 1);
        (void)unused;
    }
}

static int run_ifconfig(const char *interface, const char *action, const char *value) {
    char *args[] = { "/sbin/ifconfig", (char *)interface, (char *)action, (char *)value, NULL };
    char *env[] = { "PATH=/usr/sbin:/sbin:/usr/bin:/bin", NULL };
    pid_t pid;
    int rc = posix_spawn(&pid, args[0], NULL, NULL, args, env);
    if (rc != 0) {
        log_message(stderr, "[-] ifconfig: %s\n", strerror(rc));
        return -1;
    }
    int status;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) return -1;
    }
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        log_message(stderr, "[-] ifconfig %s %s failed\n", interface, action);
        return -1;
    }
    return 0;
}

static const char *feth_names[] = { "feth0", "feth1" };

static int save_interface_state(int fd, const struct timeval *boot, const unsigned owned[2]) {
    char state[128];
    int length = snprintf(state, sizeof(state), "%d EDIMAX1 %lld %d %u %u\n", getpid(),
                          (long long)boot->tv_sec, boot->tv_usec, owned[0], owned[1]);
    if (pwrite(fd, state, (size_t)length, 0) != length || ftruncate(fd, length) < 0) {
        log_errno("[-] Save interface ownership");
        return -1;
    }
    return 0;
}

static int remove_owned_interfaces(const unsigned owned[2]) {
    for (unsigned i = 0; i < 2; i++) {
        unsigned current = if_nametoindex(feth_names[i]);
        if (owned[i] && current && current != owned[i]) {
            log_message(stderr, "[-] %s was replaced; refusing to remove another interface.\n", feth_names[i]);
            return -1;
        }
    }
    for (unsigned i = 0; i < 2; i++) {
        if (owned[i] && if_nametoindex(feth_names[i]) && run_ifconfig(feth_names[i], "destroy", NULL) != 0) return -1;
    }
    return 0;
}

static int recover_stale_interfaces(int fd, const struct timeval *boot) {
    unsigned current[] = { if_nametoindex("feth0"), if_nametoindex("feth1") };
    if (!current[0] && !current[1]) return 0;
    char state[128] = {0};
    int pid, usec;
    long long seconds;
    unsigned owned[2];
    ssize_t length = pread(fd, state, sizeof(state) - 1, 0);
    if (length <= 0 || sscanf(state, "%d EDIMAX1 %lld %d %u %u", &pid, &seconds, &usec, &owned[0], &owned[1]) != 5 ||
        pid <= 0 || seconds != boot->tv_sec || usec != boot->tv_usec ||
        (current[0] && current[0] != owned[0]) || (current[1] && current[1] != owned[1])) {
        log_message(stderr, "[-] Unverified feth0/feth1 interfaces exist; inspect their owner before removing them.\n");
        return -1;
    }
    log_message(stdout, "[*] Recovering interfaces left by the previous driver process.\n");
    return remove_owned_interfaces(owned);
}

static int ax_read_cmd(uint8_t cmd, uint16_t value, uint16_t index, uint16_t len, void *data) {
    IOUSBDevRequestTO req = {0};
    req.bmRequestType = 0xC0;
    req.bRequest = cmd;
    req.wValue = value;
    req.wIndex = index;
    req.wLength = len;
    req.pData = data;
    req.noDataTimeout = 500;
    req.completionTimeout = 1000;
    IOReturn kr = (*g_dev)->DeviceRequestTO(g_dev, &req);
    if (kr != kIOReturnSuccess || req.wLenDone != len) {
        log_message(stderr, "[-] USB read cmd=0x%02x reg=0x%04x: 0x%08x (%u/%u bytes)\n",
                cmd, value, kr, req.wLenDone, len);
        return -1;
    }
    return 0;
}

static int ax_write_cmd(uint8_t cmd, uint16_t value, uint16_t index, uint16_t len, const void *data) {
    IOUSBDevRequestTO req = {0};
    req.bmRequestType = 0x40;
    req.bRequest = cmd;
    req.wValue = value;
    req.wIndex = index;
    req.wLength = len;
    req.pData = (void *)data;
    req.noDataTimeout = 500;
    req.completionTimeout = 1000;
    IOReturn kr = (*g_dev)->DeviceRequestTO(g_dev, &req);
    if (kr != kIOReturnSuccess || req.wLenDone != len) {
        log_message(stderr, "[-] USB write cmd=0x%02x reg=0x%04x: 0x%08x (%u/%u bytes)\n",
                cmd, value, kr, req.wLenDone, len);
        return -1;
    }
    return 0;
}

static int ax_write_word(uint8_t cmd, uint16_t reg, uint16_t index, uint16_t value) {
    value = OSSwapHostToLittleInt16(value);
    return ax_write_cmd(cmd, reg, index, 2, &value);
}

static int ax_mdio_read(uint16_t reg, uint16_t *value) {
    uint16_t raw;
    if (ax_read_cmd(AX_ACCESS_PHY, AX88179_PHY_ID, reg, 2, &raw) != 0) return -1;
    *value = OSSwapLittleToHostInt16(raw);
    return 0;
}

static int open_bpf_on_interface(const char *ifname) {
    int fd = -1;
    for (int i = 0; i < 256; i++) {
        char path[32];
        snprintf(path, sizeof(path), "/dev/bpf%d", i);
        fd = open(path, O_RDWR | O_NONBLOCK | O_CLOEXEC);
        if (fd >= 0) break;
        if (errno != EBUSY) return -1;
    }
    if (fd < 0) return -1;
    g_bpf_buf_size = BPF_BUF_SIZE;
    struct ifreq ifr = {0};
    strlcpy(ifr.ifr_name, ifname, sizeof(ifr.ifr_name));
    u_int on = 1, off = 0;
    if (ioctl(fd, BIOCSBLEN, &g_bpf_buf_size) < 0 ||
        ioctl(fd, BIOCSETIF, &ifr) < 0 || ioctl(fd, BIOCGBLEN, &g_bpf_buf_size) < 0 ||
        ioctl(fd, BIOCIMMEDIATE, &on) < 0 || ioctl(fd, BIOCSHDRCMPLT, &on) < 0 ||
        ioctl(fd, BIOCSSEESENT, &off) < 0) {
        log_errno("[-] Configure BPF");
        close(fd);
        return -1;
    }
    return fd;
}

static uint32_t read_le32(const uint8_t *data) {
    uint32_t value;
    memcpy(&value, data, sizeof(value));
    return OSSwapLittleToHostInt32(value);
}

static int forward_rx_packets(const uint8_t *data, size_t length) {
    if (length == 0) return RX_FORWARDED;
    if (length < 4) return RX_MALFORMED;
    uint32_t trailer = read_le32(data + length - 4);
    size_t count = trailer & 0xffff, headers = trailer >> 16, offset = 0;
    if (!count && length == 4) { // Trailer only: the adapter had no frame to deliver.
        g_rx_empty++;
        return RX_FORWARDED;
    }
    if (!count || headers + count * 4 > length - 4) return RX_MALFORMED;
    for (size_t i = 0; i < count; i++) {
        uint32_t meta = read_le32(data + headers + i * 4);
        size_t packet_length = (meta >> 16) & 0x1fff;
        if (!packet_length) continue; // Alignment-only descriptor.
        size_t padded = (packet_length + 7) & ~(size_t)7;
        if (offset + padded > headers) return RX_MALFORMED;
        if ((meta & 0xa0000000) || packet_length < 16 || packet_length > MAX_FRAME_SIZE + 2) {
            g_rx_errors++;
            if (meta & 0x20000000) g_rx_crc++;
            else if (meta & 0x80000000) g_rx_dropped++;
            else g_rx_length++;
        } else {
            ssize_t sent;
            do {
                sent = write(g_bpf_fd, data + offset + 2, packet_length - 2);
            } while (sent < 0 && errno == EINTR);
            if (sent == (ssize_t)(packet_length - 2)) {
                g_rx_packets++;
                g_rx_bytes += sent;
            } else {
                g_rx_errors++;
                g_rx_inject++;
                if (sent < 0 && errno != EAGAIN && errno != ENOBUFS) {
                    log_errno("[-] Inject Ethernet frame");
                    return RX_INJECT_FAILED;
                }
            }
        }
        offset += padded;
    }
    return RX_FORWARDED;
}

// Each USB transfer is framed on its own, so one bad transfer can be dropped. Only a run of them means lost sync.
static bool rx_transfer_ok(const uint8_t *data, size_t length, unsigned *malformed_run) {
    int result = forward_rx_packets(data, length);
    if (result == RX_FORWARDED) {
        *malformed_run = 0;
        return true;
    }
    if (result == RX_INJECT_FAILED) return false;
    g_rx_errors++;
    g_rx_malformed++;
    if (++*malformed_run == 1) {
        log_message(stderr, "[!] Dropped malformed USB transfer: length=%zu trailer=0x%08x\n",
                    length, length >= 4 ? read_le32(data + length - 4) : 0);
    }
    return *malformed_run < RX_MALFORMED_LIMIT;
}

// A timed-out transfer may leave the pipe out of step, so resynchronize it before sending the frame again.
static IOReturn write_frame(uint8_t *data, UInt32 length) {
    IOReturn kr = kIOReturnSuccess;
    for (unsigned attempt = 1; attempt <= TX_ATTEMPTS; attempt++) {
        kr = (*g_intf)->WritePipeTO(g_intf, g_bulk_out, data, length, 100, 500);
        if (kr != kIOReturnTimeout && kr != kIOUSBTransactionTimeout) return kr;
        g_tx_timeouts++;
        if (attempt == TX_ATTEMPTS || !g_session_active || !g_link_ready) break;
        IOReturn cleared = (*g_intf)->ClearPipeStallBothEnds(g_intf, g_bulk_out);
        if (cleared != kIOReturnSuccess) return cleared;
    }
    return kr;
}

static size_t build_tx_frame(uint8_t *output, const uint8_t *frame, size_t length, uint16_t max_packet) {
    if (length < 14 || length > MAX_FRAME_SIZE || !max_packet) return 0;
    size_t padded = length < 60 ? 60 : length;
    bool usb_padding = (padded + 8) % max_packet == 0;
    uint32_t header1 = OSSwapHostToLittleInt32((uint32_t)padded);
    uint32_t header2 = OSSwapHostToLittleInt32(usb_padding ? 0x80008000 : 0);
    memcpy(output, &header1, 4);
    memcpy(output + 4, &header2, 4);
    memcpy(output + 8, frame, length);
    memset(output + 8 + length, 0, padded - length);
    // A full USB packet needs a terminating short packet, excluded from Ethernet length.
    if (usb_padding) output[padded + 8] = 0;
    return padded + 8 + usb_padding;
}

static int next_bpf_frame(const uint8_t *data, size_t length, const uint8_t **frame,
                          size_t *frame_length, size_t *consumed) {
    size_t minimum_header = offsetof(struct bpf_hdr, bh_hdrlen) + sizeof(((struct bpf_hdr *)0)->bh_hdrlen);
    if (length < minimum_header) return -1;
    struct bpf_hdr header = {0};
    memcpy(&header, data, minimum_header);
    if (header.bh_hdrlen < minimum_header || header.bh_hdrlen > length ||
        header.bh_caplen > length - header.bh_hdrlen || header.bh_caplen != header.bh_datalen) return -1;
    size_t record_length = header.bh_hdrlen + header.bh_caplen;
    *consumed = BPF_WORDALIGN(record_length);
    if (*consumed > length) *consumed = record_length;
    *frame = data + header.bh_hdrlen;
    *frame_length = header.bh_caplen;
    return 0;
}

static void *rx_worker_thread(void *arg) {
    (void)arg;
    uint8_t *buffer = malloc(USB_RX_BUF_SIZE);
    if (!buffer) {
        log_errno("[-] Allocate RX buffer");
        g_session_active = false;
        return NULL;
    }
    unsigned malformed_run = 0;
    while (g_session_active) {
        if (!g_link_ready) { usleep(50000); continue; }
        UInt32 length = USB_RX_BUF_SIZE;
        IOReturn kr = (*g_intf)->ReadPipeTO(g_intf, g_bulk_in, buffer, &length, 100, 500);
        if (kr == kIOReturnTimeout || kr == kIOUSBTransactionTimeout) continue;
        if (!g_link_ready) continue;
        if (kr != kIOReturnSuccess) {
            log_message(stderr, "[-] USB RX failed: 0x%08x; restarting session\n", kr);
            g_rx_errors++;
            g_rx_usb++;
            g_session_active = false;
        } else if (!rx_transfer_ok(buffer, length, &malformed_run)) {
            log_message(stderr, "[-] Cannot deliver received frames; restarting session\n");
            g_session_active = false;
        }
    }
    free(buffer);
    return NULL;
}

static void *tx_worker_thread(void *arg) {
    (void)arg;
    uint8_t *buffer = malloc(g_bpf_buf_size);
    uint8_t output[MAX_FRAME_SIZE + 9];
    if (!buffer) {
        log_errno("[-] Allocate TX buffer");
        g_session_active = false;
        return NULL;
    }
    while (g_session_active) {
        struct pollfd pfd = { .fd = g_bpf_fd, .events = POLLIN };
        int ready = poll(&pfd, 1, 100);
        if (ready == 0 || (ready < 0 && errno == EINTR)) continue;
        if (ready < 0) { log_errno("[-] BPF poll"); g_session_active = false; break; }
        ssize_t length = read(g_bpf_fd, buffer, g_bpf_buf_size);
        if (length < 0 && (errno == EAGAIN || errno == EINTR)) continue;
        if (length <= 0) { log_errno("[-] BPF read"); g_session_active = false; break; }
        size_t offset = 0;
        while (offset < (size_t)length && g_session_active) {
            const uint8_t *frame;
            size_t frame_length, consumed;
            if (next_bpf_frame(buffer + offset, length - offset, &frame, &frame_length, &consumed) != 0) {
                log_message(stderr, "[-] Invalid or truncated BPF record\n");
                g_tx_errors++;
                break;
            }
            offset += consumed;
            if (!g_link_ready) continue;
            size_t total = build_tx_frame(output, frame, frame_length, g_max_packet);
            if (!total) { g_tx_errors++; continue; }
            IOReturn kr = write_frame(output, (UInt32)total);
            if (kr == kIOReturnSuccess) {
                g_tx_packets++;
                g_tx_bytes += frame_length < 60 ? 60 : frame_length;
            } else if (g_session_active && g_link_ready) {
                log_message(stderr, "[-] USB TX failed: 0x%08x; restarting session\n", kr);
                g_tx_errors++;
                g_session_active = false;
            }
        }
    }
    free(buffer);
    return NULL;
}

static CFMutableDictionaryRef create_device_matching(void) {
    CFMutableDictionaryRef matching = IOServiceMatching(kIOUSBDeviceClassName);
    if (!matching) return NULL;
    SInt32 vendor = 0x0b95, product = 0x1790;
    CFNumberRef v = CFNumberCreate(NULL, kCFNumberSInt32Type, &vendor);
    CFNumberRef p = CFNumberCreate(NULL, kCFNumberSInt32Type, &product);
    if (!v || !p) {
        if (v) CFRelease(v);
        if (p) CFRelease(p);
        CFRelease(matching);
        return NULL;
    }
    CFDictionarySetValue(matching, CFSTR(kUSBVendorID), v);
    CFDictionarySetValue(matching, CFSTR(kUSBProductID), p);
    CFRelease(v);
    CFRelease(p);
    return matching;
}

static void drain_iterator(io_iterator_t iterator) {
    io_service_t service;
    while ((service = IOIteratorNext(iterator))) IOObjectRelease(service);
}

static void usb_device_added(void *refcon, io_iterator_t iterator) {
    (void)refcon;
    drain_iterator(iterator);
    if (g_wakeup_fd[1] >= 0) {
        ssize_t unused = write(g_wakeup_fd[1], "", 1);
        (void)unused;
    }
}

static void drain_wakeup(void) {
    if (g_wakeup_fd[0] < 0) return;
    char buf[32];
    while (read(g_wakeup_fd[0], buf, sizeof(buf)) > 0) {}
}

static void wait_wakeup(int timeout_ms) {
    if (g_wakeup_fd[0] < 0) {
        if (timeout_ms > 0) usleep((useconds_t)timeout_ms * 1000);
        return;
    }
    struct pollfd pfd = { .fd = g_wakeup_fd[0], .events = POLLIN };
    if (poll(&pfd, 1, timeout_ms) > 0) drain_wakeup();
}

static IOUSBDeviceInterface182 **find_and_open_device(bool *matched, IOReturn *open_error) {
    if (matched) *matched = false;
    if (open_error) *open_error = KERN_SUCCESS;
    CFMutableDictionaryRef matching = create_device_matching();
    if (!matching) return NULL;
    io_iterator_t iterator;
    if (IOServiceGetMatchingServices(kIOMainPortDefault, matching, &iterator) != KERN_SUCCESS) return NULL;
    IOUSBDeviceInterface182 **dev = NULL;
    io_service_t service;
    while ((service = IOIteratorNext(iterator))) {
        if (matched) *matched = true;
        IOCFPlugInInterface **plugin = NULL;
        SInt32 score;
        IOReturn kr = IOCreatePlugInInterfaceForService(service, kIOUSBDeviceUserClientTypeID,
                                                       kIOCFPlugInInterfaceID, &plugin, &score);
        IOObjectRelease(service);
        if (kr != KERN_SUCCESS || !plugin) { if (open_error) *open_error = kr; continue; }
        HRESULT result = (*plugin)->QueryInterface(plugin, CFUUIDGetUUIDBytes(kIOUSBDeviceInterfaceID182), (LPVOID *)&dev);
        (*plugin)->Release(plugin);
        if (result != S_OK || !dev) continue;
        kr = (*dev)->USBDeviceOpen(dev);
        if (kr == kIOReturnExclusiveAccess) kr = (*dev)->USBDeviceOpenSeize(dev);
        if (kr == KERN_SUCCESS) break;
        if (open_error) *open_error = kr;
        (*dev)->Release(dev);
        dev = NULL;
    }
    IOObjectRelease(iterator);
    return dev;
}

static IOUSBInterfaceInterface550 **claim_interface(void) {
    IOUSBFindInterfaceRequest request = { kIOUSBFindInterfaceDontCare, kIOUSBFindInterfaceDontCare,
                                        kIOUSBFindInterfaceDontCare, kIOUSBFindInterfaceDontCare };
    io_iterator_t iterator;
    if ((*g_dev)->CreateInterfaceIterator(g_dev, &request, &iterator) != KERN_SUCCESS) return NULL;
    IOUSBInterfaceInterface550 **interface = NULL;
    io_service_t service;
    while ((service = IOIteratorNext(iterator))) {
        IOCFPlugInInterface **plugin = NULL;
        SInt32 score;
        IOReturn kr = IOCreatePlugInInterfaceForService(service, kIOUSBInterfaceUserClientTypeID,
                                                       kIOCFPlugInInterfaceID, &plugin, &score);
        IOObjectRelease(service);
        if (kr != KERN_SUCCESS || !plugin) continue;
        HRESULT result = (*plugin)->QueryInterface(plugin, CFUUIDGetUUIDBytes(kIOUSBInterfaceInterfaceID550), (LPVOID *)&interface);
        (*plugin)->Release(plugin);
        if (result != S_OK || !interface) continue;
        if ((*interface)->USBInterfaceOpen(interface) == KERN_SUCCESS) {
            UInt8 endpoints = 0;
            g_bulk_in = g_bulk_out = 0;
            g_max_packet = 0;
            if ((*interface)->GetNumEndpoints(interface, &endpoints) == KERN_SUCCESS) {
                for (UInt8 pipe = 1; pipe <= endpoints; pipe++) {
                    UInt8 direction, number, type, interval;
                    UInt16 max_packet;
                    if ((*interface)->GetPipeProperties(interface, pipe, &direction, &number, &type,
                                                       &max_packet, &interval) != KERN_SUCCESS || type != kUSBBulk) continue;
                    if (direction == kUSBIn) g_bulk_in = pipe;
                    if (direction == kUSBOut) {
                        UInt8 alternate;
                        IOUSBEndpointProperties properties = { .bVersion = kUSBEndpointPropertiesVersion3,
                            .bDirection = direction, .bEndpointNumber = number };
                        if ((*interface)->GetAlternateSetting(interface, &alternate) != KERN_SUCCESS) continue;
                        properties.bAlternateSetting = alternate;
                        // Pipe properties include USB 3 bursts; AX framing needs the base packet size.
                        if ((*interface)->GetEndpointPropertiesV3(interface, &properties) != KERN_SUCCESS) continue;
                        g_bulk_out = pipe;
                        g_max_packet = properties.wMaxPacketSize;
                    }
                }
            }
            if (g_bulk_in && g_bulk_out && g_max_packet) {
                (*interface)->ClearPipeStallBothEnds(interface, g_bulk_in);
                (*interface)->ClearPipeStallBothEnds(interface, g_bulk_out);
                break;
            }
            (*interface)->USBInterfaceClose(interface);
        }
        (*interface)->Release(interface);
        interface = NULL;
    }
    IOObjectRelease(iterator);
    return interface;
}

static uint16_t medium_for_link(uint16_t physr) {
    uint16_t mode = AX_MEDIUM_RECEIVE_EN;
    if ((physr & GMII_PHY_PHYSR_SMASK) == GMII_PHY_PHYSR_GIGA) mode |= AX_MEDIUM_GIGAMODE | AX_MEDIUM_EN_125MHZ;
    else if ((physr & GMII_PHY_PHYSR_SMASK) == GMII_PHY_PHYSR_100) mode |= AX_MEDIUM_PS;
    if (physr & GMII_PHY_PHYSR_FULL) mode |= AX_MEDIUM_FULL_DUPLEX | AX_MEDIUM_TXFLOW_CTRLEN | AX_MEDIUM_RXFLOW_CTRLEN;
    return mode;
}

static bool link_is_up(uint16_t bmsr, uint16_t physr) {
    return (bmsr & BMSR_LSTATUS) && (physr & GMII_PHY_PHYSR_LINK);
}

static bool link_bounced(int previous_mode, uint16_t bmsr_latched) {
    return previous_mode > 0 && !(bmsr_latched & BMSR_LSTATUS);
}

// Total time asleep since boot: the continuous clock advances during sleep, the uptime clock does not.
static int64_t time_asleep_ns(void) {
    return (int64_t)(clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW) - clock_gettime_nsec_np(CLOCK_UPTIME_RAW));
}

static bool slept_since(int64_t asleep_before, int64_t asleep_now) {
    return asleep_now - asleep_before > WAKE_THRESHOLD_NS;
}

static int program_link(uint16_t physr) {
    static const uint8_t queues[][5] = {
        {7, 0x4f, 0, 0x12, 0xff}, {7, 0x20, 3, 0x16, 0xff},
        {7, 0xae, 7, 0x18, 0xff}, {7, 0xcc, 0x4c, 0x18, 8}
    };
    uint8_t usb_status;
    if (ax_read_cmd(AX_ACCESS_MAC, PHYSICAL_LINK_STATUS, 1, 1, &usb_status) != 0) return -1;
    unsigned queue = 3;
    if ((physr & GMII_PHY_PHYSR_SMASK) == GMII_PHY_PHYSR_GIGA) {
        if (usb_status & AX_USB_SS) queue = 0;
        else if (usb_status & AX_USB_HS) queue = 1;
    } else if ((physr & GMII_PHY_PHYSR_SMASK) == GMII_PHY_PHYSR_100 && (usb_status & (AX_USB_SS | AX_USB_HS))) queue = 2;
    if (ax_write_cmd(AX_ACCESS_MAC, AX_RX_BULKIN_QCTRL, 5, 5, queues[queue]) != 0) return -1;
    return ax_write_word(AX_ACCESS_MAC, AX_MEDIUM_STATUS_MODE, 2, medium_for_link(physr));
}

static int initialize_device(uint8_t mac[6]) {
    UInt8 configuration;
    IOUSBConfigurationDescriptorPtr descriptor;
    if ((*g_dev)->GetConfigurationDescriptorPtr(g_dev, 0, &descriptor) != KERN_SUCCESS || !descriptor ||
        (*g_dev)->GetConfiguration(g_dev, &configuration) != KERN_SUCCESS) return -1;
    if (configuration != descriptor->bConfigurationValue &&
        (*g_dev)->SetConfiguration(g_dev, descriptor->bConfigurationValue) != KERN_SUCCESS) return -1;
    if (ax_write_word(AX_ACCESS_MAC, AX_RX_CTL, 2, 0) != 0 ||
        ax_write_word(AX_ACCESS_MAC, AX_PHYPWR_RSTCTL, 2, 0) != 0 ||
        ax_write_word(AX_ACCESS_MAC, AX_PHYPWR_RSTCTL, 2, AX_PHYPWR_RSTCTL_IPRL) != 0) return -1;
    usleep(500000);
    uint8_t clock = AX_CLK_SELECT_ACS | AX_CLK_SELECT_BCS;
    if (ax_write_cmd(AX_ACCESS_MAC, AX_CLK_SELECT, 1, 1, &clock) != 0) return -1;
    usleep(200000);
    if (ax_read_cmd(AX_ACCESS_MAC, AX_NODE_ID, 6, 6, mac) != 0) return -1;
    if ((mac[0] & 1) || !(mac[0] | mac[1] | mac[2] | mac[3] | mac[4] | mac[5])) {
        log_message(stderr, "[-] Invalid factory MAC address\n");
        return -1;
    }
    uint8_t low = 0x34, high = 0x52, checksum = 0;
    if (ax_write_cmd(AX_ACCESS_MAC, AX_PAUSE_WATERLVL_LOW, 1, 1, &low) != 0 ||
        ax_write_cmd(AX_ACCESS_MAC, AX_PAUSE_WATERLVL_HIGH, 1, 1, &high) != 0 ||
        ax_write_cmd(AX_ACCESS_MAC, AX_RXCOE_CTL, 1, 1, &checksum) != 0 ||
        ax_write_cmd(AX_ACCESS_MAC, AX_TXCOE_CTL, 1, 1, &checksum) != 0 ||
        ax_write_word(AX_ACCESS_MAC, AX_MEDIUM_STATUS_MODE, 2, 0) != 0 ||
        ax_write_word(AX_ACCESS_MAC, AX_RX_CTL, 2, AX_RX_CTL_DROPCRCERR | AX_RX_CTL_IPE | AX_RX_CTL_START |
                       AX_RX_CTL_AP | AX_RX_CTL_AMALL | AX_RX_CTL_AB) != 0 ||
        ax_write_word(AX_ACCESS_PHY, AX88179_PHY_ID, MII_ADVERTISE, 0x05e1) != 0 ||
        ax_write_word(AX_ACCESS_PHY, AX88179_PHY_ID, MII_CTRL1000, 0x0200) != 0) return -1;
    uint16_t bmcr;
    if (ax_mdio_read(MII_BMCR, &bmcr) != 0) return -1;
    return ax_write_word(AX_ACCESS_PHY, AX88179_PHY_ID, MII_BMCR, bmcr | BMCR_ANENABLE | BMCR_ANRESTART);
}

static SCNetworkServiceRef copy_feth_service(SCPreferencesRef prefs, SCNetworkSetRef set) {
    CFArrayRef services = set ? SCNetworkSetCopyServices(set) : SCNetworkServiceCopyAll(prefs);
    SCNetworkServiceRef found = NULL;
    if (services) {
        for (CFIndex i = 0; i < CFArrayGetCount(services); i++) {
            SCNetworkServiceRef service = (SCNetworkServiceRef)CFArrayGetValueAtIndex(services, i);
            SCNetworkInterfaceRef interface = SCNetworkServiceGetInterface(service);
            CFStringRef name = interface ? SCNetworkInterfaceGetBSDName(interface) : NULL;
            if (name && CFEqual(name, CFSTR("feth0"))) { found = (SCNetworkServiceRef)CFRetain(service); break; }
        }
        CFRelease(services);
    }
    return found;
}

static int configure_network_service(int mode) {
    bool install = mode > 0;
    SCPreferencesRef prefs = SCPreferencesCreate(NULL, CFSTR("Edimax AX88179"), NULL);
    if (!prefs) return -1;
    if (!SCPreferencesLock(prefs, true)) {
        if (SCError() != kSCStatusStale) { CFRelease(prefs); return -1; }
        SCPreferencesSynchronize(prefs);
        if (!SCPreferencesLock(prefs, true)) { CFRelease(prefs); return -1; }
    }
    SCNetworkSetRef set = SCNetworkSetCopyCurrent(prefs);
    SCNetworkServiceRef service = set ? copy_feth_service(prefs, set) : NULL;
    if (!service) service = copy_feth_service(prefs, NULL);
    int result = -1;
    bool changed = false;
    if (!set) goto done;
    if (mode < 0) {
        if (!service || !SCNetworkServiceGetEnabled(service)) { result = 0; goto done; }
        if (SCNetworkServiceSetEnabled(service, false) && SCPreferencesCommitChanges(prefs) &&
            SCPreferencesApplyChanges(prefs)) result = 0;
        goto done;
    }
    if (!service && install) {
        // shortcut: feth has no IOKit interface object; use the public preferences schema until DriverKit migration.
        CFUUIDRef uuid = CFUUIDCreate(NULL);
        CFStringRef service_id = CFUUIDCreateString(NULL, uuid);
        CFRelease(uuid);
        CFStringRef path = CFStringCreateWithFormat(NULL, NULL, CFSTR("/NetworkServices/%@/Interface"), service_id);
        const void *keys[] = { kSCPropNetInterfaceDeviceName, kSCPropNetInterfaceHardware, kSCPropNetInterfaceType };
        const void *values[] = { CFSTR("feth0"), CFSTR("Ethernet"), kSCNetworkInterfaceTypeEthernet };
        CFDictionaryRef interface = CFDictionaryCreate(NULL, keys, values, 3,
                                                       &kCFTypeDictionaryKeyCallBacks, &kCFTypeDictionaryValueCallBacks);
        Boolean saved = SCPreferencesPathSetValue(prefs, path, interface);
        CFRelease(interface);
        CFRelease(path);
        if (saved) service = SCNetworkServiceCopy(prefs, service_id);
        CFRelease(service_id);
        if (!service || !SCNetworkServiceSetName(service, CFSTR("AX88179")) ||
            !SCNetworkServiceEstablishDefaultConfiguration(service)) goto done;
        changed = true;
    }
    if (!service) {
        log_message(stderr, "[-] No feth0 network service. Run sudo ./edimax_driver --configure-network first.\n");
        goto done;
    }
    CFArrayRef current = SCNetworkSetCopyServices(set);
    bool present = current && CFArrayContainsValue(current, CFRangeMake(0, CFArrayGetCount(current)), service);
    if (current) CFRelease(current);
    if (!present) {
        if (!install) {
            log_message(stderr, "[!] The feth0 network service is not in the active location; add or enable it in Network settings to use LAN.\n");
            result = 0;
            goto done;
        }
        if (!SCNetworkSetAddService(set, service)) goto done;
        changed = true;
    }
    if (!SCNetworkServiceGetEnabled(service)) {
        if (!install) {
            log_message(stderr, "[!] The feth0 network service is disabled. Enable it in Network settings to use LAN.\n");
            result = 0;
            goto done;
        }
        if (!SCNetworkServiceSetEnabled(service, true)) goto done;
        changed = true;
    }
    if (changed && (!SCPreferencesCommitChanges(prefs) || !SCPreferencesApplyChanges(prefs))) goto done;
    result = 0;
done:
    if (result != 0) log_message(stderr, "[-] Network service setup failed: %s\n", SCErrorString(SCError()));
    if (set) CFRelease(set);
    if (service) CFRelease(service);
    SCPreferencesUnlock(prefs);
    CFRelease(prefs);
    return result;
}

static void log_stats_if_changed(uint64_t *last_total) {
    static uint64_t last_details;
    uint64_t rx = g_rx_packets, tx = g_tx_packets, rx_err = g_rx_errors, tx_err = g_tx_errors;
    uint64_t total = rx + tx + rx_err + tx_err;
    if (total != *last_total) {
        log_message(stdout, "[STATS] RX=%llu TX=%llu RX-errors=%llu TX-errors=%llu\n",
               (unsigned long long)rx, (unsigned long long)tx,
               (unsigned long long)rx_err, (unsigned long long)tx_err);
        *last_total = total;
    }
    uint64_t empty = g_rx_empty, timeouts = g_tx_timeouts, details = rx_err + tx_err + empty + timeouts;
    if (details != last_details) {
        log_message(stdout, "[DETAIL] RX crc=%llu dropped=%llu length=%llu inject=%llu malformed=%llu usb=%llu empty=%llu; TX timeouts=%llu\n",
               (unsigned long long)g_rx_crc, (unsigned long long)g_rx_dropped, (unsigned long long)g_rx_length,
               (unsigned long long)g_rx_inject, (unsigned long long)g_rx_malformed, (unsigned long long)g_rx_usb,
               (unsigned long long)empty, (unsigned long long)timeouts);
        last_details = details;
    }
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--version") == 0) {
        printf("edimax_driver %s (experimental)\n", EDIMAX_VERSION);
        return 0;
    }
    bool cleanup_interfaces = argc == 2 && strcmp(argv[1], "--cleanup-interfaces") == 0;
    int configure = 0;
    if (argc == 2 && strcmp(argv[1], "--configure-network") == 0) configure = 1;
    if (argc == 2 && strcmp(argv[1], "--disable-network") == 0) configure = -1;
    if (argc > 1 && !configure && !cleanup_interfaces) {
        fprintf(stderr, "Usage: %s [--version | --configure-network | --disable-network | --cleanup-interfaces]\n", argv[0]);
        return 1;
    }
    if (geteuid() != 0) { fprintf(stderr, "Run with sudo.\n"); return 1; }
    if (configure) return configure_network_service(configure) == 0 ? 0 : 1;
    int lock = open("/var/run/edimax_driver.pid", O_CREAT | O_RDWR | O_CLOEXEC | O_NOFOLLOW, 0600);
    if (lock < 0 || flock(lock, LOCK_EX | LOCK_NB) < 0) {
        log_message(stderr, "[-] Cannot acquire driver lock; another instance may be running.\n");
        if (lock >= 0) close(lock);
        return 1;
    }
    struct stat lock_info;
    struct timeval boot;
    size_t boot_size = sizeof(boot);
    if (fstat(lock, &lock_info) < 0 || !S_ISREG(lock_info.st_mode) || lock_info.st_nlink != 1 || lock_info.st_uid != 0 ||
        (lock_info.st_mode & 022) || sysctlbyname("kern.boottime", &boot, &boot_size, NULL, 0) < 0) {
        log_message(stderr, "[-] Cannot validate the driver lock or boot identity.\n");
        close(lock);
        return 1;
    }
    if (pipe(g_wakeup_fd) == 0) {
        for (int i = 0; i < 2; i++) {
            fcntl(g_wakeup_fd[i], F_SETFL, O_NONBLOCK);
            fcntl(g_wakeup_fd[i], F_SETFD, FD_CLOEXEC);
        }
    }
    signal(SIGPIPE, SIG_IGN);
    struct sigaction action = { .sa_handler = sig_handler };
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGINT, &action, NULL) < 0 || sigaction(SIGTERM, &action, NULL) < 0 ||
        sigaction(SIGHUP, &action, NULL) < 0) {
        log_errno("[-] Install signal handlers");
        if (g_wakeup_fd[0] >= 0) { close(g_wakeup_fd[0]); close(g_wakeup_fd[1]); }
        close(lock);
        return 1;
    }
    setvbuf(stdout, NULL, _IOLBF, 0);
    unsigned owned[2] = {0};
    int result = 1;
    IONotificationPortRef notify_port = NULL;
    dispatch_queue_t notify_queue = NULL;
    io_iterator_t notify_iter = IO_OBJECT_NULL;
    if (recover_stale_interfaces(lock, &boot) != 0) {
        if (g_wakeup_fd[0] >= 0) { close(g_wakeup_fd[0]); close(g_wakeup_fd[1]); }
        close(lock);
        return 1;
    }
    if (save_interface_state(lock, &boot, owned) != 0) goto cleanup;
    if (cleanup_interfaces) {
        if (g_wakeup_fd[0] >= 0) { close(g_wakeup_fd[0]); close(g_wakeup_fd[1]); }
        close(lock);
        return 0;
    }
    if (configure_network_service(0) != 0) goto cleanup;
    // shortcut: a kill between create and ownership recording requires manual inspection; never guess ownership.
    if (run_ifconfig("feth0", "create", NULL) != 0) goto cleanup;
    owned[0] = if_nametoindex("feth0");
    if (save_interface_state(lock, &boot, owned) != 0) goto cleanup;
    if (run_ifconfig("feth1", "create", NULL) != 0) goto cleanup;
    owned[1] = if_nametoindex("feth1");
    if (save_interface_state(lock, &boot, owned) != 0) goto cleanup;
    if (run_ifconfig("feth0", "up", NULL) != 0 || run_ifconfig("feth1", "up", NULL) != 0) goto cleanup;
    g_bpf_fd = open_bpf_on_interface("feth1");
    if (g_bpf_fd < 0) { log_errno("[-] Open BPF"); goto cleanup; }
    bool hotplug_armed = false;
    notify_port = IONotificationPortCreate(kIOMainPortDefault);
    notify_queue = dispatch_queue_create("com.edimax.ax88179.hotplug", DISPATCH_QUEUE_SERIAL);
    if (notify_port && notify_queue && g_wakeup_fd[0] >= 0) {
        IONotificationPortSetDispatchQueue(notify_port, notify_queue);
        CFMutableDictionaryRef matching = create_device_matching();
        if (matching && IOServiceAddMatchingNotification(notify_port, kIOFirstMatchNotification, matching,
                                                         usb_device_added, NULL, &notify_iter) == KERN_SUCCESS) {
            drain_iterator(notify_iter);
            hotplug_armed = true;
        }
    }
    log_message(stdout, "[*] Experimental AX88179 userspace driver; routing and DNS are managed by macOS.\n");
    bool waiting_logged = false, init_failed_logged = false;
    IOReturn last_open_error = KERN_SUCCESS;
    uint64_t last_stats_total = 0;
    while (g_running) {
        bool matched = false;
        IOReturn open_error = KERN_SUCCESS;
        while (g_running) {
            drain_wakeup();
            g_dev = find_and_open_device(&matched, &open_error);
            if (g_dev) break;
            if (matched && open_error != KERN_SUCCESS && open_error != last_open_error) {
                log_message(stderr, "[-] Cannot open AX88179 USB device: 0x%08x; retrying.\n", open_error);
                last_open_error = open_error;
            }
            if (!waiting_logged) {
                log_message(stdout, "[*] Waiting for AX88179 USB adapter...\n");
                waiting_logged = true;
            }
            wait_wakeup(matched || !hotplug_armed ? 1000 : -1);
        }
        if (!g_running) break;
        last_open_error = KERN_SUCCESS;
        uint8_t mac[6];
        pthread_t rx_thread, tx_thread;
        bool rx_started = false, tx_started = false, peered = false;
        int64_t asleep = time_asleep_ns();
        if (initialize_device(mac) != 0 || !(g_intf = claim_interface())) {
            if (!init_failed_logged) {
                log_message(stderr, "[-] USB initialization failed; retrying.\n");
                init_failed_logged = true;
            }
            goto end_session;
        }
        waiting_logged = false;
        init_failed_logged = false;
        char address[18];
        snprintf(address, sizeof(address), "%02x:%02x:%02x:%02x:%02x:%02x",
                 mac[0], mac[1], mac[2], mac[3], mac[4], mac[5]);
        if (run_ifconfig("feth0", "ether", address) != 0) goto end_session;
        log_message(stdout, "[+] MAC %s; bulk IN=%u OUT=%u max-packet=%u\n", address, g_bulk_in, g_bulk_out, g_max_packet);
        g_session_active = true;
        int rc = pthread_create(&rx_thread, NULL, rx_worker_thread, NULL);
        if (rc) { log_message(stderr, "[-] RX thread: %s\n", strerror(rc)); goto end_session; }
        rx_started = true;
        rc = pthread_create(&tx_thread, NULL, tx_worker_thread, NULL);
        if (rc) { log_message(stderr, "[-] TX thread: %s\n", strerror(rc)); goto end_session; }
        tx_started = true;
        int previous_mode = -1;
        unsigned tick = 0;
        while (g_running && g_session_active) {
            // The adapter stays enumerated across sleep but loses its setup and never regains link without a reset.
            if (slept_since(asleep, time_asleep_ns())) {
                log_message(stdout, "[*] System woke from sleep; reinitializing the adapter.\n");
                break;
            }
            uint16_t bmsr_latched, bmsr, physr;
            if (ax_mdio_read(MII_BMSR, &bmsr_latched) != 0 || ax_mdio_read(MII_BMSR, &bmsr) != 0 ||
                ax_mdio_read(GMII_PHY_PHYSR, &physr) != 0) break;
            bool link = link_is_up(bmsr, physr);
            int mode = link ? medium_for_link(physr) : 0;
            bool bounced = link_bounced(previous_mode, bmsr_latched);
            if (mode != previous_mode || bounced) {
                g_link_ready = false;
                if (peered) {
                    if (run_ifconfig("feth0", "-peer", NULL) != 0) break;
                    peered = false;
                    if (bounced && link) usleep(100000);
                }
                if (link) {
                    if (program_link(physr) != 0 || ioctl(g_bpf_fd, BIOCFLUSH, NULL) < 0) break;
                    g_link_ready = true;
                    if (run_ifconfig("feth0", "peer", "feth1") != 0) { g_link_ready = false; break; }
                    peered = true;
                    log_message(stdout, "[LINK] %s Mbps %s-duplex%s\n",
                           (mode & AX_MEDIUM_GIGAMODE) ? "1000" : (mode & AX_MEDIUM_PS) ? "100" : "10",
                           (mode & AX_MEDIUM_FULL_DUPLEX) ? "full" : "half",
                           bounced ? " (reconnected)" : "");
                } else {
                    if (ax_write_word(AX_ACCESS_MAC, AX_MEDIUM_STATUS_MODE, 2, 0) != 0) break;
                    log_message(stdout, "[LINK] No carrier; virtual Ethernet disconnected.\n");
                }
                previous_mode = mode;
            }
            if (++tick % 60 == 0) {
                log_stats_if_changed(&last_stats_total);
                if (rotate_log(STDOUT_FILENO, LOG_PATH, LOG_MAX_SIZE) != 0) log_errno("[!] Rotate log");
            }
            wait_wakeup(1000);
        }
end_session:
        g_link_ready = false;
        g_session_active = false;
        int disconnected = peered ? run_ifconfig("feth0", "-peer", NULL) : 0;
        if (g_intf) {
            (*g_intf)->AbortPipe(g_intf, g_bulk_in);
            (*g_intf)->AbortPipe(g_intf, g_bulk_out);
        }
        if (rx_started) pthread_join(rx_thread, NULL);
        if (tx_started) pthread_join(tx_thread, NULL);
        if (rx_started) log_stats_if_changed(&last_stats_total);
        if (!g_running && g_intf) {
            (void)ax_write_word(AX_ACCESS_MAC, AX_RX_CTL, 2, 0);
            (void)ax_write_word(AX_ACCESS_MAC, AX_MEDIUM_STATUS_MODE, 2, 0);
        }
        if (g_intf) {
            (*g_intf)->USBInterfaceClose(g_intf);
            (*g_intf)->Release(g_intf);
            g_intf = NULL;
        }
        (*g_dev)->USBDeviceClose(g_dev);
        (*g_dev)->Release(g_dev);
        g_dev = NULL;
        if (disconnected != 0) goto cleanup;
        if (g_running) wait_wakeup(1000);
    }
    result = 0;
cleanup:
    if (notify_iter) IOObjectRelease(notify_iter);
    if (notify_port) {
        IONotificationPortSetDispatchQueue(notify_port, NULL);
        IONotificationPortDestroy(notify_port);
    }
    if (notify_queue) dispatch_release(notify_queue);
    if (g_wakeup_fd[0] >= 0) {
        close(g_wakeup_fd[0]);
        close(g_wakeup_fd[1]);
        g_wakeup_fd[0] = g_wakeup_fd[1] = -1;
    }
    if (g_dev) {
        (*g_dev)->USBDeviceClose(g_dev);
        (*g_dev)->Release(g_dev);
    }
    if (g_bpf_fd >= 0) close(g_bpf_fd);
    if (remove_owned_interfaces(owned) != 0) result = 1;
    else {
        const unsigned empty[2] = {0};
        if (save_interface_state(lock, &boot, empty) != 0) result = 1;
    }
    close(lock);
    if (result == 0) log_message(stdout, "[*] Driver stopped; virtual interfaces removed.\n");
    return result;
}
