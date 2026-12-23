import Canon.Complexity.ClassFP
import Canon.Complexity.Basic.Sanity

/-!
# Tests for the class FP

`Complexity.classFP enc out` is the set of the functions with the property `Complexity.InFP`.
Members: the identity, the constant functions, the mirror image of a word, the successor of a
number written in binary, and the product of two numbers written in binary. The answers of a
member are polynomially long, the class is closed under composition, and a member has one machine
whose output word determines the answer. Non-members: a function with exponentially long
answers, the unary form of a number given in binary, and every function as soon as one of the two
codes is not injective.
-/

namespace Complexity

open Turing

variable {α β Γ₀ Γ₁ : Type}

/-- Link with `Complexity.InFP`: the class is the set of the functions with that property. -/
theorem mem_classFP_iff_inFP (enc : α → List Γ₀) (out : β → List Γ₁) (f : α → β) :
    f ∈ classFP enc out ↔ InFP enc out f :=
  Iff.rfl

/-- Membership written out with one machine and one polynomial. -/
theorem mem_classFP_iff_exists_outputsWithin (enc : α → List Γ₀) (out : β → List Γ₁)
    (f : α → β) :
    f ∈ classFP enc out ↔ Function.Injective enc ∧ Function.Injective out ∧
      ∃ (M : TM2ComputableAux Γ₀ Γ₁) (p : Polynomial ℕ),
        ∀ a, OutputsWithin M (enc a) (out (f a)) (p.eval (enc a).length) :=
  mem_classFP_iff_inFP enc out f

/-- Example: the identity is in the class, for every injective code over a finite alphabet. -/
theorem id_mem_classFP [Fintype Γ₀] (enc : α → List Γ₀) (henc : Function.Injective enc) :
    id ∈ classFP enc enc :=
  (mem_classFP_iff_inFP enc enc id).2 (inFP_id enc henc)

/-- Example: every constant function is in the class, for injective codes. -/
theorem const_mem_classFP [Fintype Γ₀] (enc : α → List Γ₀) (out : β → List Γ₁)
    (henc : Function.Injective enc) (hout : Function.Injective out) (b : β) :
    (fun _ => b) ∈ classFP enc out :=
  (mem_classFP_iff_inFP enc out _).2 (inFP_const enc out henc hout b)

/-- Example: the mirror image of a binary word is in the class. -/
theorem reverse_mem_classFP :
    List.reverse ∈ classFP (fun w : List Bool => w) (fun w : List Bool => w) :=
  (mem_classFP_iff_inFP _ _ _).2 inFP_reverse

/-- Example on binary words: the successor of a natural number, written by its binary numeral
(Mathlib's `Computability.encodeNat`, least significant bit first), is in the class. -/
theorem succ_mem_classFP :
    (fun n : ℕ => n + 1) ∈ classFP Computability.encodeNat Computability.encodeNat :=
  (mem_classFP_iff_inFP _ _ _).2 inFP_succ

/-- Example: the multiplication of two natural numbers written in binary (Mathlib's pair code of
two binary numerals, the digits of the two factors told apart by a mark) is in the class. -/
theorem mul_mem_classFP :
    (fun p : ℕ × ℕ => p.1 * p.2) ∈
      classFP (Computability.encodingProd Computability.encodingNatBool
        Computability.encodingNatBool).encode Computability.encodeNat :=
  (mem_classFP_iff_inFP _ _ _).2 inFP_mul

/-- Property: the two codes of a problem in the class are injective. -/
theorem injective_of_mem_classFP {enc : α → List Γ₀} {out : β → List Γ₁} {f : α → β}
    (h : f ∈ classFP enc out) : Function.Injective enc ∧ Function.Injective out :=
  ⟨h.1, h.2.1⟩

/-- Property: the answers of a problem in the class are polynomially long. -/
theorem exists_length_out_le_of_mem_classFP {enc : α → List Γ₀} {out : β → List Γ₁} {f : α → β}
    (h : f ∈ classFP enc out) :
    ∃ q : Polynomial ℕ, ∀ a, (out (f a)).length ≤ q.eval (enc a).length :=
  ((mem_classFP_iff_inFP enc out f).1 h).exists_length_out_le

/-- Property: for a problem in the class the output word determines the answer: some machine and
some polynomial are such that the machine outputs, on the code of `a` and within the time bound,
the code of no other answer than `f a`. -/
theorem exists_outputsWithin_iff_of_mem_classFP {enc : α → List Γ₀} {out : β → List Γ₁}
    {f : α → β} (h : f ∈ classFP enc out) :
    ∃ (M : TM2ComputableAux Γ₀ Γ₁) (p : Polynomial ℕ),
      ∀ a b, OutputsWithin M (enc a) (out b) (p.eval (enc a).length) ↔ b = f a :=
  ((mem_classFP_iff_inFP enc out f).1 h).exists_outputsWithin_iff

/-- Property: the class is closed under composition. -/
theorem comp_mem_classFP {γ Γ₂ : Type} {enc : α → List Γ₀} {mid : β → List Γ₁}
    {out : γ → List Γ₂} {f : α → β} {g : β → γ} (hf : f ∈ classFP enc mid)
    (hg : g ∈ classFP mid out) : g ∘ f ∈ classFP enc out :=
  (mem_classFP_iff_inFP enc out _).2
    (((mem_classFP_iff_inFP enc mid f).1 hf).comp ((mem_classFP_iff_inFP mid out g).1 hg))

/-- Non-example: writing `2 ^ n` letters on an input of `n` letters is not in the class. -/
theorem replicate_two_pow_notMem_classFP :
    (fun w : List Bool => List.replicate (2 ^ w.length) true) ∉
      classFP (id : List Bool → List Bool) (id : List Bool → List Bool) := fun h =>
  not_inFP_replicate_two_pow ((mem_classFP_iff_inFP _ _ _).1 h)

/-- Non-example: the size of a number is the length of its numeral. Writing in unary a number
that is given in binary is not in the class. -/
theorem unary_of_binary_notMem_classFP :
    (id : ℕ → ℕ) ∉ classFP Computability.encodeNat (fun n : ℕ => List.replicate n true) :=
  fun h => not_inFP_unary_of_binary ((mem_classFP_iff_inFP _ _ _).1 h)

/-- Non-example: with an answer code that writes every answer by the same word, no function is
in the class. -/
theorem notMem_classFP_of_const_out (f : List Bool → Bool) :
    f ∉ classFP (id : List Bool → List Bool) (fun _ : Bool => ([] : List Bool)) := fun h =>
  not_inFP_of_const_out f ((mem_classFP_iff_inFP _ _ _).1 h)

/-- Non-example: with a code that writes every question by the same word, not even a constant
function is in the class. -/
theorem const_notMem_classFP_of_forgetful_code :
    (fun _ : Bool => true) ∉ classFP (fun _ : Bool => ([] : List Bool)) (fun b : Bool => [b]) :=
  fun h => not_inFP_const_of_forgetful_code ((mem_classFP_iff_inFP _ _ _).1 h)

end Complexity
