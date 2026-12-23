import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Computability.StateTransition
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Nat.Size

noncomputable section

namespace Computability

namespace RAM

inductive Dest
  | direct (a : ℕ)
  | indirect (a : ℕ)

inductive Operand
  | const (c : ℤ)
  | cell (d : Dest)

/-- The operations of an arithmetic instruction: sum, difference, product and integer quotient.

See more: shoup-computational-intro p.71
See more: shoup-computational-intro p.72 -/
inductive ArithOp
  | add | sub | mul | div

/-- The value of an operation on two integers. The quotient is rounded down and has no value at
the divisor zero. -/
def ArithOp.apply : ArithOp → ℤ → ℤ → Option ℤ
  | .add, x, y => some (x + y)
  | .sub, x, y => some (x - y)
  | .mul, x, y => some (x * y)
  | .div, x, y => if y = 0 then none else some (x.fdiv y)

inductive Cmp
  | eq | ne | lt | gt | le | ge

inductive Instr
  | arith (op : ArithOp) (γ : Dest) (α β : Operand)
  | branch (r : Cmp) (α β : Operand) (i : ℕ)
  | halt

structure State where
  pc : ℕ
  mem : ℕ → ℤ

def Dest.addr (m : ℕ → ℤ) : Dest → Option ℕ
  | .direct a => some a
  | .indirect a => if 0 ≤ m a then some (m a).toNat else none

def Operand.eval (m : ℕ → ℤ) : Operand → Option ℤ
  | .const c => some c
  | .cell d => (d.addr m).map m

/-- The instruction at the counter, if the counter is at one. -/
@[simp] def State.instr? (P : List Instr) (s : State) : Option Instr := P[s.pc]?

/-- The next state. There is none when the instruction at the counter is `halt`, when the
counter is outside the program, when a reference names no cell, or when a divisor is zero. -/
def step (P : List Instr) (s : State) : Option State :=
  (s.instr? P).bind fun
  | .arith op γ α β => do
      let x ← α.eval s.mem; let y ← β.eval s.mem; let k ← γ.addr s.mem
      let v ← op.apply x y
      pure ⟨s.pc + 1, Function.update s.mem k v⟩
  | .branch r α β i => do
      let x ← α.eval s.mem; let y ← β.eval s.mem
      let b := match r with
        | .eq => decide (x = y) | .ne => decide (x ≠ y) | .lt => decide (x < y)
        | .gt => decide (y < x) | .le => decide (x ≤ y) | .ge => decide (y ≤ x)
      pure ⟨if b then i else s.pc + 1, s.mem⟩
  | .halt => none

/-- The state reached from `s` after exactly `t` executed instructions. It is `none` if the
execution stopped earlier, either at a `halt` instruction or abnormally; which of the two it was
is seen from the instruction at the counter of the last state reached.

See more: shoup-computational-intro p.71
See more: shoup-computational-intro p.72
Convention: an instruction without a result (zero divisor, negative indirect index, counter outside the program) stops the execution with no further state, and it is not a `halt`; the empty list is allowed as a program, whose counter is outside it at once. -/
def exec (P : List Instr) : ℕ → State → Option State
  | 0, s => some s
  | t + 1, s => (step P s).bind (exec P t)

/-- The state in which a program begins on the input `xs`: the counter at the instruction `0`,
the list in the first cells of the memory.

See more: shoup-computational-intro p.71
See more: shoup-computational-intro p.72
See more: shoup-computational-intro p.72
See more: shoup-computational-intro p.71
Convention: the prescribed locations of the input are the cells `0, 1, …, xs.length - 1`, and every other cell holds `0`; the length is not stored, so a format that needs it writes it among the cells. -/
def initState (xs : List ℤ) : State := ⟨0, fun i => xs.getD i 0⟩

/-- The list read off the final memory: the number in the cell `0` says how many of the following
cells it has. -/
def readOutput (m : ℕ → ℤ) : List ℤ := (List.range (m 0).toNat).map fun i => m (i + 1)

end RAM

/-- The cells that hand a list of natural numbers to a program: its length, then its terms. -/
def encodeNats (ns : List ℕ) : List ℤ := (ns.length : ℤ) :: ns.map (↑)

/-- A program for the random access machine that accomplishes a task: from every admissible
input its execution reaches a `halt` after finitely many steps, and the state reached there stands
to the input in the relation that the task is.

Convention: this is the special case of algorithms written for this machine; an input is the list in its first cells, the task is a relation of the state at the halt to the input, and a run that breaks off at an instruction without a result has not halted. -/
structure RAM.Algorithm where
  program : List RAM.Instr
  valid : Set (List ℤ)
  task : List ℤ → RAM.State → Prop
  halts : ∀ xs ∈ valid, (StateTransition.eval (RAM.step program) (RAM.initState xs)).Dom
  ends_at_halt : ∀ xs, ∀ h : xs ∈ valid, (Part.get _ (halts xs h)).instr? program = some .halt
  accomplishes : ∀ xs, ∀ h : xs ∈ valid, task xs (Part.get _ (halts xs h))

namespace RAM.Algorithm

/-- The restriction on the numbers in memory: for some constants `a`, `b`, `c`, on every admissible
input of `n` cells each cell holds, after `t` executed instructions, a number of absolute value at
most `a (n + t) ^ b + c`. At `t = 0` this bounds the numbers of the input by its number of cells, so
an algorithm that takes arbitrary integers in single cells does not meet it, as the source intends:
there a large integer is handed over as the list of its digits.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §3.2 (p. 55). -/
def MagnitudeBounded (A : RAM.Algorithm) : Prop :=
  ∃ a b c : ℕ, ∀ xs ∈ A.valid, ∀ t s, RAM.exec A.program t (RAM.initState xs) = some s →
    ∀ i, |s.mem i| ≤ ((a * (xs.length + t) ^ b + c : ℕ) : ℤ)

end RAM.Algorithm

def logLength (ns : List ℕ) : ℝ := (ns.map fun n : ℕ => Real.log ((n : ℝ) + 2)).sum

def PrefixFree {α : Type*} (S : Set (List α)) : Prop := ∀ w ∈ S, ∀ w' ∈ S, w <+: w' → w = w'

end Computability

namespace Int

def bitLength (a : ℤ) : ℕ := if a = 0 then 1 else a.natAbs.size

@[simp]
theorem bitLength_of_ne_zero {a : ℤ} (h : a ≠ 0) : a.bitLength = a.natAbs.size := if_neg h

end Int
