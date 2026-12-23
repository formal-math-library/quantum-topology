import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Notation

/-!
# Random access machines

The idealised computer of Shoup's book, used there to give running times a precise meaning: an
unbounded row of memory cells `m[0], m[1], …`, each holding an integer, and a program, a finite
list of instructions, executed from the first one until a halt instruction is reached. Every
executed instruction costs one unit of time.

## Main definitions

* `RAM.Instruction f`: the instructions (arithmetic, conditional jump, halt), each listed with
  its effect `f` on the state of the machine.
* `RAM.exec P m k`: the state of the machine after `k` instructions of the program `P`, started
  on the memory `m`.
* `RAM.HaltsIn P m t m'`: the program `P`, started on the memory `m`, halts after exactly `t`
  instructions with the memory `m'`.

A memory is a function `ℕ → ℤ`, and a state of the machine is a pair `(pc, m)` of the number of
the instruction to be executed next and a memory. A reference to a cell is a pair `(a, ind)`:
with `ind = false` it names the cell `a`, with `ind = true` the cell whose number is the content
of the cell `a`. An operand is an integer constant, `Sum.inl c`, or a reference to a cell,
`Sum.inr r`. A program is a list of instructions, each paired with its effect:
`List (Σ f, RAM.Instruction f)`.
-/

namespace RAM

/-- The number of the cell that the reference `r` names in the memory `m`: for `r = (a, false)`
the number `a`; for `r = (a, true)` the content of the cell `a`, provided that this content is
not negative. A negative content names no cell. -/
def address (m : ℕ → ℤ) (r : ℕ × Bool) : Option ℕ :=
  if r.2 = true then (if 0 ≤ m r.1 then some (m r.1).toNat else none) else some r.1

/-- The value of an operand in the memory `m`: the constant itself, or the content of the cell
that the reference names. -/
def value (m : ℕ → ℤ) (x : ℤ ⊕ ℕ × Bool) : Option ℤ :=
  Sum.elim some (fun r => (address m r).map m) x

/-- The memory `m` after the integer `v` has been stored in the cell number `a`. -/
def write (m : ℕ → ℤ) (a : ℕ) (v : ℤ) : ℕ → ℤ :=
  fun b => if b = a then v else m b

/-- The effect of an arithmetic instruction on the state `s = (pc, m)`: the result `f x y` of
the operation `f` on the values `x` of `α` and `y` of `β` is stored in the cell that `γ` names,
and the machine goes on to the instruction `pc + 1`. There is no next state when `defined x y`
fails or when a reference names no cell. -/
def arith (f : ℤ → ℤ → ℤ) (defined : ℤ → ℤ → Bool) (γ : ℕ × Bool) (α β : ℤ ⊕ ℕ × Bool)
    (s : ℕ × (ℕ → ℤ)) : Option (ℕ × (ℕ → ℤ)) :=
  (value s.2 α).bind fun x => (value s.2 β).bind fun y => (address s.2 γ).bind fun a =>
    if defined x y = true then some (s.1 + 1, write s.2 a (f x y)) else none

/-- The effect of a branching instruction on the state `s = (pc, m)`: the machine goes on to
the instruction `i` if the test `p` holds of the values of `α` and `β`, and to the instruction
`pc + 1` otherwise; the memory is unchanged. There is no next state when a reference names no
cell. -/
def branch (p : ℤ → ℤ → Bool) (α β : ℤ ⊕ ℕ × Bool) (i : ℕ) (s : ℕ × (ℕ → ℤ)) :
    Option (ℕ × (ℕ → ℤ)) :=
  (value s.2 α).bind fun x => (value s.2 β).bind fun y =>
    some (if p x y = true then i else s.1 + 1, s.2)

/-- The instructions of a random access machine, each with its effect on the state: a term of
`Instruction f` is an instruction that sends a state `s` to the state `f s`, or has no next
state where `f s = none`.

An arithmetic instruction `add γ α β`, `sub γ α β`, `mul γ α β` or `div γ α β` stores in the
cell `γ` the sum, difference, product or floor quotient of the operands `α` and `β` and goes on
to the next instruction. A branching instruction `ifEq α β i`, `ifNe α β i`, `ifLt α β i`,
`ifGt α β i`, `ifLe α β i` or `ifGe α β i` continues with the instruction number `i` if `α = β`,
`α ≠ β`, `α < β`, `α > β`, `α ≤ β` or `α ≥ β`, and with the next instruction otherwise. The
instruction `halt` stops the machine.

An operand `Sum.inl c` is the integer constant `c`; an operand `Sum.inr (a, false)` is the
content of the cell `a`, and `Sum.inr (a, true)` is the content of the cell whose number is the
content of the cell `a`. The target `γ = (a, false)` is the cell `a`, and `γ = (a, true)` is the
cell whose number is the content of the cell `a`.

See more: shoup-computational-intro p.72
Convention: a division by zero and an indirect reference through a negative number have no next state. -/
inductive Instruction : (ℕ × (ℕ → ℤ) → Option (ℕ × (ℕ → ℤ))) → Type
  | add (γ : ℕ × Bool) (α β : ℤ ⊕ ℕ × Bool) :
      Instruction (arith (fun x y => x + y) (fun _ _ => true) γ α β)
  | sub (γ : ℕ × Bool) (α β : ℤ ⊕ ℕ × Bool) :
      Instruction (arith (fun x y => x - y) (fun _ _ => true) γ α β)
  | mul (γ : ℕ × Bool) (α β : ℤ ⊕ ℕ × Bool) :
      Instruction (arith (fun x y => x * y) (fun _ _ => true) γ α β)
  | div (γ : ℕ × Bool) (α β : ℤ ⊕ ℕ × Bool) :
      Instruction (arith (fun x y => Int.fdiv x y) (fun _ y => decide (y ≠ 0)) γ α β)
  | ifEq (α β : ℤ ⊕ ℕ × Bool) (i : ℕ) : Instruction (branch (fun x y => decide (x = y)) α β i)
  | ifNe (α β : ℤ ⊕ ℕ × Bool) (i : ℕ) : Instruction (branch (fun x y => decide (x ≠ y)) α β i)
  | ifLt (α β : ℤ ⊕ ℕ × Bool) (i : ℕ) : Instruction (branch (fun x y => decide (x < y)) α β i)
  | ifGt (α β : ℤ ⊕ ℕ × Bool) (i : ℕ) : Instruction (branch (fun x y => decide (y < x)) α β i)
  | ifLe (α β : ℤ ⊕ ℕ × Bool) (i : ℕ) : Instruction (branch (fun x y => decide (x ≤ y)) α β i)
  | ifGe (α β : ℤ ⊕ ℕ × Bool) (i : ℕ) : Instruction (branch (fun x y => decide (y ≤ x)) α β i)
  | halt : Instruction fun _ => none

/-- One step of the program `P`: from the state `s = (pc, m)`, the instruction number `pc` of
`P` (the first instruction has number 0) is executed, which gives the next state. There is no
next state when that instruction is `halt` or has no next state at `s`, or when `pc` is not the
number of an instruction of `P`. -/
def step (P : List (Σ f, Instruction f)) (s : ℕ × (ℕ → ℤ)) : Option (ℕ × (ℕ → ℤ)) :=
  P[s.1]?.bind fun I => I.1 s

/-- The state of the machine after `k` instructions of the program `P` have been executed,
when it is started on the memory `m`: the pair of the number of the instruction to be executed
next and the memory. The machine begins with the instruction number 0 and goes on from each
instruction to the one that it leads to: the following one, or the one that a branching
instruction names when its test holds. The value is `none` when the machine does not get that
far: it has reached a halt instruction before, or it is stuck.

See more: shoup-computational-intro p.72
Convention: a division by zero, an indirect reference through a negative number and a position outside the program leave the machine stuck: there is no later state. -/
def exec (P : List (Σ f, Instruction f)) (m : ℕ → ℤ) : ℕ → Option (ℕ × (ℕ → ℤ))
  | 0 => some (0, m)
  | k + 1 => (exec P m k).bind (step P)

/-- The program `P`, started at its first instruction on the memory `m`, halts after exactly
`t` executed instructions, the last of which is `halt`, and leaves the memory `m'`. The memory
`m` holds the input and the memory `m'` the output. Each executed instruction, the final
`halt` included, counts for one unit of time, so that `t` is the running time.

See more: shoup-computational-intro p.72
Convention: the final `halt` is an executed instruction and is charged, so the program that is `halt` alone runs in time 1; a division by zero, an indirect reference through a negative number and a jump outside the program do not halt: the machine is stuck and `HaltsIn` fails. -/
def HaltsIn (P : List (Σ f, Instruction f)) (m : ℕ → ℤ) (t : ℕ) (m' : ℕ → ℤ) : Prop :=
  ∃ k pc : ℕ, t = k + 1 ∧ exec P m k = some (pc, m') ∧ P[pc]? = some ⟨_, Instruction.halt⟩

end RAM
