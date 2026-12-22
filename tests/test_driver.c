#define main driver_main
#include "../edimax_driver.c"
#undef main
#include <assert.h>

static void put_le32(uint8_t *data, uint32_t value) {
    value = OSSwapHostToLittleInt32(value);
    memcpy(data, &value, 4);
}

static void test_link(void) {
    assert(!link_is_up(0, GMII_PHY_PHYSR_GIGA));
    assert(!link_is_up(BMSR_LSTATUS, GMII_PHY_PHYSR_100));
    assert(!link_is_up(0, GMII_PHY_PHYSR_LINK | GMII_PHY_PHYSR_GIGA));
    assert(link_is_up(BMSR_LSTATUS, GMII_PHY_PHYSR_LINK | GMII_PHY_PHYSR_100));
    uint16_t flow = AX_MEDIUM_FULL_DUPLEX | AX_MEDIUM_TXFLOW_CTRLEN | AX_MEDIUM_RXFLOW_CTRLEN;
    assert(medium_for_link(0) == AX_MEDIUM_RECEIVE_EN);
    assert(medium_for_link(GMII_PHY_PHYSR_100) == (AX_MEDIUM_RECEIVE_EN | AX_MEDIUM_PS));
    assert(medium_for_link(GMII_PHY_PHYSR_100 | GMII_PHY_PHYSR_FULL) ==
           (AX_MEDIUM_RECEIVE_EN | AX_MEDIUM_PS | flow));
    assert(medium_for_link(GMII_PHY_PHYSR_GIGA | GMII_PHY_PHYSR_FULL) ==
           (AX_MEDIUM_RECEIVE_EN | AX_MEDIUM_GIGAMODE | AX_MEDIUM_EN_125MHZ | flow));
    assert(!link_bounced(-1, 0) && !link_bounced(0, 0));
    assert(!link_bounced(AX_MEDIUM_RECEIVE_EN, BMSR_LSTATUS));
    assert(link_bounced(AX_MEDIUM_RECEIVE_EN, 0));
}

static void test_wake(void) {
    int64_t before = time_asleep_ns();
    usleep(20000);
    assert(before > -WAKE_THRESHOLD_NS && !slept_since(before, time_asleep_ns())); // Waiting awake is not sleep.
    assert(!slept_since(1000, 1000 + WAKE_THRESHOLD_NS)); // Clock sampling jitter.
    assert(slept_since(1000, 1001 + WAKE_THRESHOLD_NS));
}

static void test_tx(void) {
    uint8_t frame[MAX_FRAME_SIZE + 1], output[MAX_FRAME_SIZE + 9];
    memset(frame, 0x5a, sizeof(frame));
    assert(build_tx_frame(output, frame, 42, 1024) == 68);
    assert(read_le32(output) == 60); // Length only: no undocumented bit 31.
    assert(read_le32(output + 4) == 0);
    assert(!memcmp(output + 8, frame, 42));
    for (size_t i = 50; i < 68; i++) assert(output[i] == 0);
    assert(build_tx_frame(output, frame, 504, 512) == 513);
    assert(read_le32(output + 4) == 0x80008000);
    assert(read_le32(output) == 504 && output[512] == 0);
    assert(build_tx_frame(output, frame, 504, 1024) == 512);
    assert(read_le32(output + 4) == 0);
    assert(build_tx_frame(output, frame, 1016, 1024) == 1025);
    assert(read_le32(output + 4) == 0x80008000);
    assert(read_le32(output) == 1016 && output[1024] == 0);
    assert(build_tx_frame(output, frame, MAX_FRAME_SIZE, 1024) == MAX_FRAME_SIZE + 8);
    assert(!build_tx_frame(output, frame, MAX_FRAME_SIZE + 1, 1024));
    assert(!build_tx_frame(output, frame, 13, 1024));
    assert(!build_tx_frame(output, frame, 60, 0));
}

static void test_rx(void) {
    int sockets[2];
    assert(socketpair(AF_UNIX, SOCK_DGRAM, 0, sockets) == 0);
    assert(fcntl(sockets[1], F_SETFL, O_NONBLOCK) == 0);
    g_bpf_fd = sockets[0];
    uint8_t data[68] = {0}, frame[64];
    memset(data + 2, 0x11, 16);
    memset(data + 26, 0x22, 20);
    put_le32(data + 48, 18 << 16);
    put_le32(data + 52, 0x80000000); // Firmware alignment-only descriptor.
    put_le32(data + 56, 22 << 16);
    put_le32(data + 60, 0x80000000);
    put_le32(data + 64, (48 << 16) | 4);
    assert(forward_rx_packets(data, sizeof(data)) == 0);
    assert(read(sockets[1], frame, sizeof(frame)) == 16 && frame[0] == 0x11);
    assert(read(sockets[1], frame, sizeof(frame)) == 20 && frame[0] == 0x22);
    assert(g_rx_packets == 2 && g_rx_bytes == 36);
    put_le32(data + 48, (18 << 16) | 0x20000000);
    put_le32(data + 56, (22 << 16) | 0x80000000);
    assert(forward_rx_packets(data, sizeof(data)) == 0);
    assert(read(sockets[1], frame, sizeof(frame)) < 0 && errno == EAGAIN);
    assert(g_rx_packets == 2 && g_rx_errors == 2);
    put_le32(data + 48, 60 << 16); // Packet overlaps its metadata table.
    assert(forward_rx_packets(data, sizeof(data)) == -1);
    assert(forward_rx_packets(data, 0) == 0 && g_rx_packets == 2 && g_rx_errors == 2); // USB ZLP.
    assert(forward_rx_packets(data, 3) == -1);
    put_le32(data + 64, (64 << 16) | 4); // Metadata exceeds input.
    assert(forward_rx_packets(data, sizeof(data)) == -1);
    put_le32(data + 48, 18 << 16);
    put_le32(data + 64, (48 << 16) | 4);
    int saved_stderr = dup(STDERR_FILENO);
    int null = open("/dev/null", O_WRONLY);
    assert(saved_stderr >= 0 && null >= 0);
    assert(dup2(null, STDERR_FILENO) >= 0);
    close(sockets[0]);
    g_bpf_fd = -1;
    assert(forward_rx_packets(data, sizeof(data)) == RX_INJECT_FAILED);
    unsigned run = 0;
    assert(!rx_transfer_ok(data, sizeof(data), &run) && run == 0); // Injection failures are never tolerated.
    assert(g_rx_packets == 2); // Failed injection must not count as delivered.
    assert(dup2(saved_stderr, STDERR_FILENO) >= 0);
    close(saved_stderr);
    close(null);
    close(sockets[1]);
}

static int mute_stderr(void) {
    int saved = dup(STDERR_FILENO), null = open("/dev/null", O_WRONLY);
    assert(saved >= 0 && null >= 0 && dup2(null, STDERR_FILENO) >= 0);
    close(null);
    return saved;
}

static void restore_stderr(int saved) {
    assert(dup2(saved, STDERR_FILENO) >= 0);
    close(saved);
}

static void test_rx_tolerance(void) {
    uint8_t empty[4] = {0}, good[24] = {0}, bad[8] = {0};
    int sockets[2];
    assert(socketpair(AF_UNIX, SOCK_DGRAM, 0, sockets) == 0);
    g_bpf_fd = sockets[0];
    put_le32(good + 16, 16 << 16);
    put_le32(good + 20, (16 << 16) | 1);
    g_rx_errors = g_rx_malformed = g_rx_empty = 0;
    unsigned run = 0;
    // Seen around sleep: a successful 4-byte transfer without frames must not restart the session, however often.
    for (unsigned i = 0; i < 100; i++) assert(rx_transfer_ok(empty, sizeof(empty), &run));
    assert(run == 0 && g_rx_empty == 100 && g_rx_errors == 0);
    int saved = mute_stderr();
    for (unsigned i = 1; i < RX_MALFORMED_LIMIT; i++) assert(rx_transfer_ok(bad, sizeof(bad), &run));
    assert(rx_transfer_ok(good, sizeof(good), &run) && run == 0); // A valid transfer ends the run.
    for (unsigned i = 1; i < RX_MALFORMED_LIMIT; i++) assert(rx_transfer_ok(bad, sizeof(bad), &run));
    assert(!rx_transfer_ok(bad, sizeof(bad), &run)); // Lost synchronization still restarts.
    restore_stderr(saved);
    assert(g_rx_malformed == 2 * RX_MALFORMED_LIMIT - 1 && g_rx_errors == g_rx_malformed);
    close(sockets[0]);
    close(sockets[1]);
    g_bpf_fd = -1;
}

static IOReturn write_results[TX_ATTEMPTS + 1], clear_result;
static unsigned writes, clears;
static bool stop_after_write;
static IOReturn mock_write(void *self, UInt8 pipe, void *data, UInt32 length, UInt32 no_data, UInt32 completion) {
    (void)self; (void)data; (void)no_data; (void)completion;
    assert(pipe == 3 && length == 68 && writes <= TX_ATTEMPTS);
    if (stop_after_write) g_session_active = false;
    return write_results[writes++];
}
static IOReturn mock_clear(void *self, UInt8 pipe) {
    (void)self;
    assert(pipe == 3);
    clears++;
    return clear_result;
}

static void set_writes(IOReturn first, IOReturn second, IOReturn third) {
    write_results[0] = first; write_results[1] = second; write_results[2] = third;
    writes = clears = 0;
    clear_result = kIOReturnSuccess;
    g_tx_timeouts = 0;
    g_session_active = g_link_ready = true;
}

static void test_tx_retry(void) {
    IOUSBInterfaceInterface550 table = { .WritePipeTO = mock_write, .ClearPipeStallBothEnds = mock_clear };
    IOUSBInterfaceInterface550 *interface = &table;
    uint8_t frame[68] = {0};
    g_intf = &interface;
    g_bulk_out = 3;
    set_writes(kIOReturnSuccess, 0, 0);
    assert(write_frame(frame, 68) == kIOReturnSuccess && writes == 1 && clears == 0 && g_tx_timeouts == 0);
    set_writes(kIOUSBTransactionTimeout, kIOReturnTimeout, kIOReturnSuccess);
    assert(write_frame(frame, 68) == kIOReturnSuccess && writes == 3 && clears == 2 && g_tx_timeouts == 2);
    set_writes(kIOUSBTransactionTimeout, kIOUSBTransactionTimeout, kIOUSBTransactionTimeout);
    assert(write_frame(frame, 68) == kIOUSBTransactionTimeout && writes == TX_ATTEMPTS && clears == TX_ATTEMPTS - 1);
    set_writes(kIOReturnNoDevice, 0, 0); // Only timeouts are retried.
    assert(write_frame(frame, 68) == kIOReturnNoDevice && writes == 1 && clears == 0);
    set_writes(kIOUSBTransactionTimeout, 0, 0);
    clear_result = kIOReturnNotResponding;
    assert(write_frame(frame, 68) == kIOReturnNotResponding && writes == 1);
    set_writes(kIOUSBTransactionTimeout, 0, 0);
    stop_after_write = true; // Shutdown must not wait for further attempts.
    assert(write_frame(frame, 68) == kIOUSBTransactionTimeout && writes == 1 && clears == 0);
    stop_after_write = g_session_active = g_link_ready = false;
    g_intf = NULL;
}

static void test_log(void) {
    char path[] = "/private/tmp/edimax-log.XXXXXX", old_path[64], text[64] = {0};
    int fd = mkstemp(path);
    assert(fd >= 0);
    snprintf(old_path, sizeof(old_path), "%s.1", path);
    FILE *stream = fdopen(dup(fd), "w");
    assert(stream);
    log_message(stream, "[TEST] %d\n", 7);
    assert(fclose(stream) == 0);
    int year, month, day, hour, minute, second, value;
    assert(pread(fd, text, sizeof(text) - 1, 0) == 29);
    assert(sscanf(text, "%4d-%2d-%2d %2d:%2d:%2d [TEST] %d\n", &year, &month, &day, &hour, &minute, &second, &value) == 7);
    assert(year >= 2026 && value == 7);
    struct stat info;
    assert(rotate_log(fd, path, 29) == 0 && fstat(fd, &info) == 0 && info.st_size == 29); // Within the limit.
    assert(rotate_log(fd, "/private/tmp/other", 1) == 0 && fstat(fd, &info) == 0 && info.st_size == 29); // Not our log.
    assert(rotate_log(fd, path, 28) == 0 && fstat(fd, &info) == 0 && info.st_size == 0);
    assert(stat(old_path, &info) == 0 && info.st_size == 29);
    assert(write(fd, "next\n", 5) == 5 && fstat(fd, &info) == 0 && info.st_size == 5); // Appends from the start.
    assert(unlink(old_path) == 0 && symlink("/private/tmp/edimax-log-target", old_path) == 0);
    assert(rotate_log(fd, path, 1) == -1 && access("/private/tmp/edimax-log-target", F_OK) != 0); // Never follow links.
    assert(fstat(fd, &info) == 0 && info.st_size == 0);
    unlink(old_path);
    unlink(path);
    close(fd);
    int pipes[2];
    assert(pipe(pipes) == 0 && rotate_log(pipes[1], path, 0) == 0); // Terminal or pipe output is left alone.
    close(pipes[0]);
    close(pipes[1]);
}

static void test_bpf(void) {
    uint8_t data[128] = {0};
    struct bpf_hdr header = {0};
    size_t minimum = offsetof(struct bpf_hdr, bh_hdrlen) + sizeof(header.bh_hdrlen);
    header.bh_hdrlen = (u_short)minimum;
    header.bh_caplen = header.bh_datalen = 42;
    memcpy(data, &header, minimum);
    memset(data + minimum, 0xab, 42);
    const uint8_t *frame;
    size_t length, consumed;
    assert(next_bpf_frame(data, minimum + 42, &frame, &length, &consumed) == 0);
    assert(frame == data + minimum && length == 42 && frame[0] == 0xab);
    assert(consumed == minimum + 42); // Final record need not have tail padding.
    assert(next_bpf_frame(data, minimum - 1, &frame, &length, &consumed) == -1);
    assert(next_bpf_frame(data, minimum + 41, &frame, &length, &consumed) == -1);
    header.bh_caplen = 41;
    memcpy(data, &header, minimum);
    assert(next_bpf_frame(data, sizeof(data), &frame, &length, &consumed) == -1);
    header.bh_caplen = header.bh_datalen = UINT32_MAX;
    memcpy(data, &header, minimum);
    assert(next_bpf_frame(data, sizeof(data), &frame, &length, &consumed) == -1);
    header.bh_hdrlen = 0;
    memcpy(data, &header, minimum);
    assert(next_bpf_frame(data, sizeof(data), &frame, &length, &consumed) == -1);
}

int main(void) {
    test_link();
    test_wake();
    test_tx();
    test_rx();
    test_rx_tolerance();
    test_tx_retry();
    test_log();
    test_bpf();
    puts("Link modes, wake detection, USB framing, RX accounting and tolerance, TX retries, log rotation, and BPF bounds passed.");
    return 0;
}
