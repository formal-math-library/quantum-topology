import Canon.Computability.RandomAccessMachine
import Mathlib.Probability.ProbabilityMassFunction.Basic

open scoped ENNReal

noncomputable section

namespace Computability.RandRAM

/-- An instruction of the RAM with random bits: a RAM instruction, or `γ ← RAND`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.1 (p. 278).
Catalogue: nt-def-random-bit-instruction-for-the-random-access-machine. -/
inductive Instr
  | base (i : RAM.Instr)
  | rand (γ : RAM.Dest)

/-- A RAND instruction read as a RAM instruction is HALT (used only where none is executed).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.1 (p. 278).
Catalogue: nt-def-random-bit-instruction-for-the-random-access-machine. -/
def Instr.toRAM : Instr → RAM.Instr
  | .base i => i
  | .rand _ => .halt

/-- A RAM program as a program using no RAND instruction.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.1 (p. 278).
Catalogue: nt-def-random-bit-instruction-for-the-random-access-machine. -/
def ofRAM (P : List RAM.Instr) : List Instr := P.map .base

/-- Execute `I_pc` of `P` with the random bit `b`: `γ ← RAND` stores `b ∈ {0,1}` in `γ` (halting
if `γ` names no cell); other instructions act as on the RAM and ignore `b`; `none` at a halt.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.1 (p. 278).
Catalogue: nt-def-random-bit-instruction-for-the-random-access-machine. -/
def step (P : List Instr) (b : Bool) (s : RAM.State) : Option RAM.State :=
  match P.getD s.pc (.base .halt) with
  | .rand γ => (γ.addr s.mem).map fun k => ⟨s.pc + 1, Function.update s.mem k (b.toNat : ℤ)⟩
  | .base _ => RAM.step (P.map Instr.toRAM) s

/-- `y ←$ {0,1}^{×l}`: store `l` random bits in `m[a], …, m[a+l-1]` (`l = 1`: `y ←$ {0,1}`,
which is `Instr.rand`).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.1 (p. 278).
Catalogue: nt-not-high-level-notation-for-random-bit-and-random-bit-string-ass. -/
def randBits (a l : ℕ) : List Instr := (List.range l).map fun i => .rand (.direct (a + i))

/-- A program is probabilistic (randomized) if it contains a random-bit instruction.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.1 (p. 278).
See more: Lenstra, *Algorithms in algebraic number theory*, §2.1, unnumbered (p. 215).
Catalogue: nt-def-probabilistic-algorithm. -/
def IsProbabilistic (P : List Instr) : Prop := ∃ γ, Instr.rand γ ∈ P

/-- A program is deterministic if it uses no random-bit instruction: it is a RAM program.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.1 (p. 278).
See more: Lenstra, *Algorithms in algebraic number theory*, §2.1, unnumbered (p. 215).
Catalogue: nt-def-probabilistic-algorithm. -/
def IsDeterministic (P : List Instr) : Prop := ∃ Q : List RAM.Instr, P = ofRAM Q

/-- Drive `P` from `s` by the execution path `w`, one bit per step, for `|w|` steps: the
configuration reached, `none` if a halt was executed.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.1.1 (p. 278).
Catalogue: nt-def-execution-path-complete-execution-path-and-exact-execution-p. -/
def drive (P : List Instr) : List Bool → RAM.State → Option RAM.State
  | [], s => some s
  | b :: w, s => (step P b s).bind (drive P w)

/-- `w` is a complete execution path of `P` on input `xs`: a halt is executed while `w`
drives it.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.1.1 (p. 278).
Catalogue: nt-def-execution-path-complete-execution-path-and-exact-execution-p. -/
def IsCompletePath (P : List Instr) (xs : List ℤ) (w : List Bool) : Prop :=
  drive P w (RAM.initState xs) = none

/-- `w` is an exact execution path of `P` on input `xs`: the halt is exactly the
`|w|`-th step.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.1.1 (p. 278).
Catalogue: nt-def-execution-path-complete-execution-path-and-exact-execution-p. -/
def IsExactPath (P : List Instr) (xs : List ℤ) (w : List Bool) : Prop :=
  ∃ u b s, w = u ++ [b] ∧ drive P u (RAM.initState xs) = some s ∧ step P b s = none

/-- The weight `P(w) = 2^{-|w|}` of an exact path `w`: the probability that the bits
begin with `w`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.1.1 (p. 280).
Catalogue: nt-def-halting-probability-of-a-probabilistic-algorithm-and-its-ass. -/
def pathWeight (w : List Bool) : ℝ≥0∞ := 2⁻¹ ^ w.length

/-- The probability `α = Σ_{w ∈ Ω} 2^{-|w|}` that `P` halts on `xs`, `Ω` the exact paths.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.1.1 (p. 280).
Catalogue: nt-def-halting-probability-of-a-probabilistic-algorithm-and-its-ass. -/
def haltingProb (P : List Instr) (xs : List ℤ) : ℝ≥0∞ :=
  ∑' w : {w // IsExactPath P xs w}, pathWeight w.1

/-- The distribution `P(w) = 2^{-|w|}` on the exact paths, when `P` halts with
probability `1`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.1.1 (p. 280).
Catalogue: nt-def-halting-probability-of-a-probabilistic-algorithm-and-its-ass. -/
def distribution (P : List Instr) (xs : List ℤ) (h : haltingProb P xs = 1) :
    PMF {w // IsExactPath P xs w} :=
  ⟨fun w => pathWeight w.1, by rw [haltingProb] at h; rw [← h]; exact ENNReal.summable.hasSum⟩

/-- The running time of `P` on `xs` is strictly bounded by `l`: every length-`l` path is complete.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 9.1 (p. 280).
Catalogue: nt-def-running-time-strictly-bounded-by-a-given-value. -/
def RunningTimeStrictlyBoundedBy (P : List Instr) (xs : List ℤ) (l : ℕ) : Prop :=
  ∀ w : List Bool, w.length = l → IsCompletePath P xs w

/-- The jump `IF 0 = 0 GOTO i`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 9.2 (p. 280).
Catalogue: nt-con-serial-composition-of-two-probabilistic-algorithms. -/
def goto (i : ℕ) : Instr := .base (.branch .eq (.const 0) (.const 0) i)

end Computability.RandRAM

/-!
### Programs that call other programs

The composed programs at the end of this file run other programs as subroutines. Their values are
lists of integers, in the format in which outputs are read (`RAM.readOutput`): the number of
entries, then the entries. A composed program is written in structured code
(`ComplementaryLemmas.RandRAM.Code`), which is translated into instructions (`Code.compile`). Its cells
`0` to `6` are registers:

* `m[0]` is the number of the first cell that has not been used yet;
* `m[1]` is the number of the cell at which the current value begins;
* `m[2]` is the number of the cell at which the memory of the called program begins;
* `m[3]` is the number of the instruction of the called program that comes next;
* `m[4]`, `m[5]`, `m[6]` hold intermediate results.

Each called program works in cells of its own, from `m[2]` on, which at its start hold a copy of its
input and are otherwise zero. As everywhere in this file, it halts not only at `HALT`, but also
behind its last instruction and at an instruction without a result, such as a division by zero.
-/

namespace ComplementaryLemmas.RandRAM

open Computability Computability.RandRAM

/-- Structured code for the machine with random bits: an arithmetic instruction, a random-bit
instruction, nothing, two pieces of code one after the other, a choice, which runs its first piece
if the comparison holds and its second one if not, and a loop, which repeats its piece as long as
the comparison holds. -/
inductive Code
  | arith (op : RAM.ArithOp) (γ : RAM.Dest) (α β : RAM.Operand)
  | rand (γ : RAM.Dest)
  | skip
  | seq (c d : Code)
  | ite (r : RAM.Cmp) (α β : RAM.Operand) (c d : Code)
  | loop (r : RAM.Cmp) (α β : RAM.Operand) (c : Code)

namespace Code

/-- The instructions of a piece of code, when the first of them has the number `n`. The code ends
by going on to the instruction after its last one. -/
def compile : Code → ℕ → List Instr
  | arith op γ α β, _ => [.base (.arith op γ α β)]
  | rand γ, _ => [.rand γ]
  | skip, _ => []
  | seq c d, n => c.compile n ++ d.compile (n + (c.compile n).length)
  | ite r α β c d, n =>
    let no := d.compile (n + 1)
    let yes := c.compile (n + no.length + 2)
    .base (.branch r α β (n + no.length + 2)) ::
      (no ++ goto (n + no.length + yes.length + 2) :: yes)
  | loop r α β c, n =>
    let body := c.compile (n + 2)
    .base (.branch r α β (n + 2)) :: goto (n + body.length + 3) :: (body ++ [goto n])

/-- Several pieces of code, one after the other. -/
def block (l : List Code) : Code := l.foldr seq skip

/-- The operand `m[r]`. -/
def reg (r : ℕ) : RAM.Operand := .cell (.direct r)

/-- The operand `m[m[r]]`. -/
def ref (r : ℕ) : RAM.Operand := .cell (.indirect r)

/-- The assignment `m[r] ← α + β`. -/
def set (r : ℕ) (α : RAM.Operand) (β : RAM.Operand := .const 0) : Code :=
  arith .add (.direct r) α β

/-- The assignment `m[m[r]] ← α`. -/
def put (r : ℕ) (α : RAM.Operand) : Code := arith .add (.indirect r) α (.const 0)

/-- The cell `m[6]` is marked as used: `m[0]` becomes `m[6] + 1`, unless it is larger already. -/
def use : Code := ite .lt (reg 6) (reg 0) skip (set 0 (reg 6) (.const 1))

/-- The number of the cell that the called program names by `γ` is put into `m[r]`, and `c` follows.
If `γ` names no cell, `stop` follows instead. -/
def locate (stop : Code) (r : ℕ) (γ : RAM.Dest) (c : Code) : Code :=
  match γ with
  | .direct a => block [set r (reg 2) (.const a), c]
  | .indirect a => block [set r (reg 2) (.const a), set r (ref r),
      ite .lt (reg r) (.const 0) stop (block [set r (reg 2) (reg r), c])]

/-- The value of the operand `α` of the called program is put into `m[r]`, and `c` follows. If `α`
has no value, `stop` follows instead. -/
def fetch (stop : Code) (r : ℕ) (α : RAM.Operand) (c : Code) : Code :=
  match α with
  | .const k => block [set r (.const k), c]
  | .cell γ => locate stop r γ (block [set r (ref r), c])

/-- One instruction of the called program is carried out in its part of the memory. Where the
program halts, `stop` follows. -/
def exec (stop : Code) : Instr → Code
  | .base (.arith op γ α β) => fetch stop 4 α <| fetch stop 5 β <| locate stop 6 γ <|
      let c := block [use, arith op (.indirect 6) (reg 4) (reg 5), set 3 (reg 3) (.const 1)]
      match op with
      | .div => ite .eq (reg 5) (.const 0) stop c
      | _ => c
  | .base (.branch r α β i) => fetch stop 4 α <| fetch stop 5 β <|
      ite r (reg 4) (reg 5) (set 3 (.const i)) (set 3 (reg 3) (.const 1))
  | .base .halt => stop
  | .rand γ => locate stop 6 γ <| block [use, rand (.indirect 6), set 3 (reg 3) (.const 1)]

/-- The instruction of the called program with the number `m[3]` is carried out, where the
instructions of the list `P` have the numbers from `i` on. -/
def dispatch (stop : Code) : ℕ → List Instr → Code
  | _, [] => skip
  | i, I :: P => ite .eq (reg 3) (.const i) (exec stop I) (dispatch stop (i + 1) P)

/-- The program `P` runs in the memory from `m[2]` on, until it halts. -/
def run (P : List Instr) : Code :=
  block [set 3 (.const 0), loop .lt (reg 3) (.const P.length)
    (dispatch (set 3 (.const P.length)) 0 P)]

/-- The current value is copied to unused cells, and `m[2]` becomes the first of them. -/
def copy : Code :=
  block [set 4 (ref 1), ite .lt (reg 4) (.const 0) (set 4 (.const 0)) skip,
    set 6 (reg 1) (reg 4), use, set 2 (reg 0), put 0 (reg 4), set 5 (reg 1),
    loop .gt (reg 4) (.const 0) (block [set 5 (reg 5) (.const 1), set 0 (reg 0) (.const 1),
      put 0 (ref 5), set 4 (reg 4) (.const (-1))]),
    set 0 (reg 0) (.const 1)]

/-- `x ← P(x)`, for the current value `x`. -/
def apply (P : List Instr) : Code := block [copy, run P, set 1 (reg 2)]

/-- `m[4] ← P(x)`, for the current value `x`, which is kept. The value `P(x)` is read as a truth
value: `m[4]` becomes its first entry, or `0` if it has none, and `0` stands for `false`. -/
def test (P : List Instr) : Code :=
  block [copy, run P, set 4 (ref 2), ite .gt (reg 4) (.const 0)
    (block [set 4 (reg 2) (.const 1), set 4 (ref 4)]) (set 4 (.const 0))]

/-- The beginning of a composed program. Its input, `n` entries in the cells from `1` on and their
number `n` in the cell `0`, is copied to the cells from `n + 7` on and becomes the current value.
The cells `1` to `6` come first, which makes room for the registers. -/
def enter : Code :=
  block <| set 0 (reg 0) (.const 7) ::
    (List.range 6).flatMap (fun i => [set 0 (reg 0) (.const 1), put 0 (reg (i + 1))]) ++
    [set 1 (reg 0) (.const (-6)), set 4 (reg 1) (.const (-7)), put 1 (reg 4), set 5 (.const 7),
      loop .le (reg 5) (reg 4) (block [set 0 (reg 0) (.const 1), put 0 (ref 5),
        set 5 (reg 5) (.const 1)]),
      set 0 (reg 0) (.const 1)]

/-- The end of a composed program: the current value is copied to the cells from `0` on, where the
output is read. The registers are overwritten last. -/
def leave : Code :=
  block <| [copy, set 4 (ref 2), set 5 (.const 7), set 6 (reg 2) (.const 7),
      loop .le (reg 5) (reg 4) (block [put 5 (ref 6), set 5 (reg 5) (.const 1),
        set 6 (reg 6) (.const 1)]),
      set 6 (reg 2)] ++
    (List.range 6).flatMap (fun i => [set i (ref 6), set 6 (reg 6) (.const 1)]) ++ [set 6 (ref 6)]

end Code

end ComplementaryLemmas.RandRAM

namespace Computability.RandRAM

open ComplementaryLemmas.RandRAM.Code

/-- Serial composition `C(x) = B(A(x))`: the program runs `A` on its input and `B` on the output of
`A`, and its output is that of `B`. Each of the two begins with a memory that holds its input and
nothing else. Inputs and outputs have the number of their entries before the entries. The source
assumes, to keep the program short, that `A` leaves its output where `B` looks for its input; here
the output is copied there, so that nothing is assumed of `A` and `B`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 9.2 (p. 280).
Catalogue: nt-con-serial-composition-of-two-probabilistic-algorithms. -/
def serial (A B : List Instr) : List Instr := (block [enter, apply A, apply B, leave]).compile 0

/-- The conditional `D(x)`: the output is `B(x)` if `A(x)` is true, and `C(x)` if it is false. The
test `A` works on a copy of the input `x`, and `B` or `C` gets `x` itself. An output of `A` stands
for `false` if its first entry is `0` or missing, and for `true` otherwise. Inputs and outputs have
the number of their entries before the entries.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 9.3 (p. 281).
Catalogue: nt-con-conditional-construct-built-from-probabilistic-algorithms. -/
def cond (A B C : List Instr) : List Instr :=
  (block [enter, test A, ite .ne (reg 4) (.const 0) (apply B) (apply C), leave]).compile 0

/-- The loop `C(x)`: as long as `A(x)` is true, `x` becomes `B(x)`, and in the end `x` is the
output. The test `A` works on a copy of `x`. An output of `A` stands for `false` if its first entry
is `0` or missing, and for `true` otherwise. Inputs and outputs have the number of their entries
before the entries.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 9.4 (p. 281).
Catalogue: nt-con-iterative-while-loop-construct-built-from-probabilistic-algo. -/
def whileLoop (A B : List Instr) : List Instr :=
  (block [enter, test A, loop .ne (reg 4) (.const 0) (block [apply B, test A]), leave]).compile 0

end Computability.RandRAM

namespace ComplementaryLemmas.RandRAM

open Computability.RandRAM

/-- The first `n` rounds of the loop in which `x` becomes `B(x)` as long as `A(x)` is true. After
them the program halts, and where a test fails before, `E(x)` is the output. -/
def unroll (E A B : List Instr) : ℕ → List Instr
  | 0 => [.base .halt]
  | n + 1 => cond A (serial B (unroll E A B n)) E

end ComplementaryLemmas.RandRAM

namespace Computability.RandRAM

open ComplementaryLemmas.RandRAM

/-- The algorithms `C_n` that drive the loop for at most `n` rounds: `C_0` halts, and `C_{n+1}(x)`
is `C_n(B(x))` if `A(x)` is true. If `A(x)` is false, `C_{n+1}` halts too. A halt leaves the value
`x` as the output, as in the loop; the source names no output here.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 9.4 (p. 281).
Catalogue: nt-con-iterative-while-loop-construct-built-from-probabilistic-algo. -/
def whileTrunc (A B : List Instr) (n : ℕ) : List Instr := unroll [.base .halt] A B n

/-- The probability `β_n` that `C_n` ends in `C_0` on the input `xs`, or that the loop has at least
`n` rounds. It is the probability that a program halts which runs as `C_n` does, except that it
enters an infinite loop where a test fails.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 9.4 (p. 281).
Catalogue: nt-def-probability-beta-n-that-the-while-loop-construct-executes-at. -/
def whileIterProb (A B : List Instr) (xs : List ℤ) (n : ℕ) : ℝ≥0∞ :=
  haltingProb (unroll [goto 0] A B n) xs

/-- The limit `β` of the numbers `β_n`, which do not increase, as their infimum.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 9.4 (p. 281).
Catalogue: nt-def-probability-beta-n-that-the-while-loop-construct-executes-at. -/
def whileIterProbLim (A B : List Instr) (xs : List ℤ) : ℝ≥0∞ := ⨅ n, whileIterProb A B xs n

end Computability.RandRAM
