import Mathlib.Computability.TuringMachine.Computable

/-!
# Polynomial-time computation on Mathlib's stack machines

The machines are Mathlib's bundled multi-stack Turing machines `Turing.FinTM2`, with the input and
output alphabets identified with given alphabets as in `Turing.TM2ComputableAux`. Time is the
number of steps of `Turing.FinTM2.step`.

* `Complexity.OutputsWithin M w v t`: the machine `M`, started on the word `w`, halts with output
  `v` after at most `t` steps.
* `Complexity.InFP enc out f`: the function `f`, on instances coded by `enc` and with values
  written by `out`, both injective, is computable in time polynomial in the length of the code
  of the instance.
-/

namespace Complexity

/-- The machine `M`, started on the word `w` (first letter on top of the input stack, all other
stacks empty), halts after at most `t` steps with the word `v` on its output stack (first letter
on top), all other stacks empty and its internal state back at the initial one: Mathlib's halting
configuration `Turing.haltList`. -/
def OutputsWithin {Γ₀ Γ₁ : Type} (M : Turing.TM2ComputableAux Γ₀ Γ₁) (w : List Γ₀) (v : List Γ₁)
    (t : ℕ) : Prop :=
  Nonempty (Turing.TM2OutputsInTime M.tm (w.map M.inputAlphabet.invFun)
    (some (v.map M.outputAlphabet.invFun)) t)

/-- The function problem `f` lies in FP: the code `enc` of the instances and the code `out` of
the values are injective, and one deterministic multi-stack Turing machine and one polynomial `p`
are such that, on the code `enc a` of every instance `a`, the machine halts with the code
`out (f a)` of the value after at most `p n` steps, where `n` is the length of `enc a`, the size
of the instance. As `out` is injective, the word left on the output stack determines the answer.

See more: edixhoven-couveignes-computational p.109
Convention: instances and answers are written by injective codes, and for codes that are not injective the notion is false; the size of an instance is the length of its code; words that code no instance carry no requirement; the machine halts as in Mathlib's `Turing.haltList`. -/
def InFP {α β Γ₀ Γ₁ : Type} (enc : α → List Γ₀) (out : β → List Γ₁) (f : α → β) : Prop :=
  Function.Injective enc ∧ Function.Injective out ∧
    ∃ (M : Turing.TM2ComputableAux Γ₀ Γ₁) (p : Polynomial ℕ),
      ∀ a, OutputsWithin M (enc a) (out (f a)) (p.eval (enc a).length)

end Complexity
