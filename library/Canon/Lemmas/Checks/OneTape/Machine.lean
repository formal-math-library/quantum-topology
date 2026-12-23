/-
Turing machines with one tape that compute words from words.
-/
import Canon.Lemmas.TM2.Run
import Mathlib.Computability.TuringMachine.PostTuringMachine

/-!
# Turing machines with one tape

A deterministic Turing machine with one tape, finitely many letters and finitely many states is
given an input word by writing it on the tape, the head on its first letter.  When the machine
stops, the output is the word that stands on the tape.  The machines are Mathlib's `Turing.TM0`; the
letters of the input and of the output are given by injective maps to the letters of the machine
that avoid the blank.

## Main definitions

* `Checks.OneTape.Machine Γ₀ Γ₁`: a machine with one tape for words over `Γ₀` and `Γ₁`.
* `Checks.OneTape.Machine.OutputsWithin`: the machine answers a word with a word in some time.
-/

namespace Checks.OneTape

open Turing StateTransition

/-- A deterministic Turing machine with one tape, finitely many letters and finitely many states,
which reads words over `Γ₀` and writes words over `Γ₁`. -/
structure Machine (Γ₀ Γ₁ : Type) where
  /-- The letters on the tape. -/
  Letter : Type
  /-- The blank. -/
  [inhabitedLetter : Inhabited Letter]
  /-- There are finitely many letters. -/
  [finiteLetter : Finite Letter]
  /-- The states. -/
  State : Type
  /-- The first state. -/
  [inhabitedState : Inhabited State]
  /-- There are finitely many states. -/
  [finiteState : Finite State]
  /-- The program. -/
  program : TM0.Machine Letter State
  /-- The letters of the input. -/
  input : Γ₀ → Letter
  /-- The letters of the input are distinct. -/
  input_injective : Function.Injective input
  /-- No letter of the input is blank. -/
  input_ne (a : Γ₀) : input a ≠ default
  /-- The letters of the output. -/
  output : Γ₁ → Letter
  /-- The letters of the output are distinct. -/
  output_injective : Function.Injective output
  /-- No letter of the output is blank. -/
  output_ne (b : Γ₁) : output b ≠ default

section Instances

variable {Γ₀ Γ₁ : Type} (M : Machine Γ₀ Γ₁)

instance : Inhabited M.Letter := M.inhabitedLetter

instance : Finite M.Letter := M.finiteLetter

instance : Inhabited M.State := M.inhabitedState

instance : Finite M.State := M.finiteState

end Instances

/-- The word `w` stands on the tape `T`, and nothing else does; the head may stand anywhere. -/
def Shows {Γ : Type} [Inhabited Γ] (T : Tape Γ) (w : List Γ) : Prop :=
  ∃ i : ℤ, ∀ j, T.nth (i + j) = (Tape.mk₁ w).nth j

/-- The machine `M`, started on the word `w`, stops after at most `t` steps with the word `v` on
its tape. -/
def Machine.OutputsWithin {Γ₀ Γ₁ : Type} (M : Machine Γ₀ Γ₁) (w : List Γ₀) (v : List Γ₁) (t : ℕ) :
    Prop :=
  ∃ n ≤ t, ∃ c, StepsTo (TM0.step M.program) n (TM0.init (w.map M.input)) c ∧
    TM0.step M.program c = none ∧ Shows c.Tape (v.map M.output)

end Checks.OneTape
