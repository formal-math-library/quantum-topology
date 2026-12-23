import Mathlib.Computability.Partrec
import Mathlib.Computability.StateTransition

/-!
# Algorithms

An algorithm, in the informal sense of Stein's book, is given by finitely many instructions,
written in a list, such that whoever carries them out has accomplished the task after finitely
many of them, whatever admissible input he started from. No language of instructions is
prescribed there. Here the instructions may be of any kind that can be followed effectively: the
effect of a single instruction on a state is computable, and the list is followed one instruction
at a time, from the first one, each instruction naming the one to be followed next.

## Main definitions

* `Computability.IsAlgorithm exec P valid task`: the list `P` of instructions, each carried out
  by `exec`, is an algorithm for the task `task` on the inputs in `valid`.
-/

namespace Computability

variable {ι σ : Type*}

/-- One move in following the list `P`: when the instruction to be followed has number `n`, the
state and the number of the next instruction are those that this instruction gives. There is no
move when `P` has no instruction with this number. -/
def followStep (exec : ι → σ × ℕ → σ × ℕ) (P : List ι) (x : σ × ℕ) : Option (σ × ℕ) :=
  P[x.2]?.map fun a => exec a x

/-- The finite list `P` of instructions of a kind `ι` is an algorithm for the task `task` on the
inputs in `valid`, the instructions acting on states of a kind `σ`.

The meaning of the instructions is given by `exec`: followed in the state `x = (s, n)`, where `n`
is its number in the list, an instruction `a` leads to the pair `exec a x` of a new state and the
number of the next instruction. Instructions can be followed: `exec` is computable, the
instructions and the states being given by finite data. An input is a state. From an input in
`valid` the list is followed from its first instruction, number `0`, and it halts when the next
number is that of no instruction. `P` is an algorithm when this happens after finitely many steps
for every input in `valid` (`StateTransition.eval`) and the last state stands to the input in the
relation `task`. Nothing is asked about other inputs.

See more: stein-ent p.11
See more: stein-ent p.11
Convention: instructions may be of any kind with a computable effect on finitely describable states; the list is followed from number 0, each instruction naming the next, and halting is to leave the list; the task is a relation of the last state to the input. -/
def IsAlgorithm [Primcodable ι] [Primcodable σ] (exec : ι → σ × ℕ → σ × ℕ) (P : List ι)
    (valid : Set σ) (task : σ → σ → Prop) : Prop :=
  Computable₂ exec ∧
    ∀ s ∈ valid, ∃ x ∈ StateTransition.eval (followStep exec P) (s, 0), task s x.1

end Computability
