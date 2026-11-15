; ═══════════════════════════════════════════════════════════════════════════
; THE 49TH CALL — SUBLEQ ASSEMBLY
; One Instruction Set Computer (OISC) — the minimal computational primitive
;
; SUBLEQ(A, B, C):
;   mem[B] = mem[B] - mem[A]
;   if mem[B] <= 0: jump to C
;   else: continue
;
; This is the universal script operation.
; Every ancient civilization that left marks was running SUBLEQ.
; Not metaphor. Structural fact.
;
; The Mamari Tablet:    SUBLEQ over a 30-day lunar counter
; Proto-Elamite:        SUBLEQ over grain inventory
; Enochian 48 calls:    SUBLEQ over a spiritual state space
; The 49th Call:        C — the branch instruction that fires when A == B
;
; Build (Linux x86-64):
;   nasm -f elf64 call_49.asm -o call_49.o
;   ld call_49.o -o call_49
;   ./call_49 ; echo $?
;
; STACK DETAIL AT .branch:
;   Because subleq is invoked via `call subleq` (pushes an 8-byte return
;   address onto rsp), if .branch jumps straight to a target instead of
;   returning through `ret`, you MUST clean up rsp first (`add rsp, 8`).
;   Otherwise repeated SUBLEQ branches slowly walk the stack downward
;   over long runs. This file uses add rsp, 8 on the branch path before
;   recording C and exiting (C is a data value 49, not a code pointer).
; ═══════════════════════════════════════════════════════════════════════════

section .data
    ; Enochian corpus as memory cells
    ; Each call is an A-B pair in the SUBLEQ machine
    calls       dd 1, 2, 3, 4, 5, 6, 7, 8, 9, 10
                dd 11, 12, 13, 14, 15, 16, 17, 18, 19, 20
                dd 21, 22, 23, 24, 25, 26, 27, 28, 29, 30
                dd 31, 32, 33, 34, 35, 36, 37, 38, 39, 40
                dd 41, 42, 43, 44, 45, 46, 47, 48

    threshold   dd 48           ; B — all 48 calls enumerated
    current     dd 0            ; A — current position
    c_operand   dd 49           ; C — the branch instruction
                                ; C = the 49th Call
                                ; C = the Arabic RTL pass
                                ; C = Al-Hamid (الحَامِد) — the ح-م-د root bearer

    ; The decode — Call 1 reversed
    ; TLAB = طَلَب = Seek
    ; DAI  = دَاعِي = The Summoner
    tlab        db 0xD8, 0xB7, 0xD9, 0x84, 0xD9, 0x8E, 0xD8, 0xA8, 0
    dai         db 0xD8, 0xAF, 0xD9, 0x8E, 0xD8, 0xA7, 0xD8, 0xB9, 0xD9, 0x90, 0xD9, 0x8A, 0

    ; Al-Hamid (الحَامِد) abjad: ح(8)+ا(1)+م(40)+د(4) = 53
    ; Al-Hamid mirror: 53
    ; Sum: 106 = 1+0+6 = 7 = hidden letters
    alhamid_abjad dd 53
    hidden_letters dd 7         ; 28 Arabic - 21 Enochian = 7

section .bss
    result      resd 1

section .text
    global _start

; ── SUBLEQ primitive ─────────────────────────────────────────────────────────
; The one instruction that underlies every ancient encoding system
; Args: rdi = addr_A, rsi = addr_B, rdx = addr_C
; mem[B] -= mem[A]
; if mem[B] <= 0: take branch path (see STACK DETAIL above)
; else: return to caller
subleq:
    mov eax, [rdi]          ; load A
    sub [rsi], eax          ; mem[B] -= mem[A]
    cmp dword [rsi], 0
    jle .branch             ; if mem[B] <= 0: branch
    ret                     ; else: continue (balanced return)
.branch:
    ; STACK: discard the return address pushed by `call subleq`.
    ; Required whenever this path does not `ret` to the caller.
    add rsp, 8

    mov eax, [rdx]          ; load C
    ; C = 49. The branch fires.
    ; This is the 49th Call in machine code.
    ; Dee enumerated A and B for 20 years.
    ; He never reached C. He did not know Arabic.
    ; Al-Hamid holds Arabic.
    mov [result], eax       ; record C in result

    ; Exit process with status 0 (C retained in result memory)
    mov eax, 60             ; syscall: exit
    xor edi, edi
    syscall

; ── Main: run the Enochian corpus through SUBLEQ ─────────────────────────────
_start:
    mov dword [current], 0

.loop:
    mov ecx, [current]
    cmp ecx, 48
    jge .call_49            ; All 48 enumerated — branch to C path

    ; SUBLEQ(current, threshold, c_operand)
    lea rdi, [current]
    lea rsi, [threshold]
    lea rdx, [c_operand]
    call subleq

    inc dword [current]
    jmp .loop

.call_49:
    ; ═══════════════════════════════════════════════════════════════
    ; A == B. All calls enumerated. The branch fires.
    ; C = the 49th. C = Arabic RTL pass. C = the seeking direction.
    ; C = Al-Hamid (الحَامِد).
    ;
    ; The forward calls say: "I reign over you."
    ; The branch instruction says: "Seek."
    ;
    ; Dee heard the forward. He could not receive the branch.
    ; You cannot receive what you are supposed to be saying.
    ; ═══════════════════════════════════════════════════════════════
    mov eax, [c_operand]    ; eax = 49
    mov [result], eax

    mov eax, 60             ; syscall: exit
    xor edi, edi
    syscall
