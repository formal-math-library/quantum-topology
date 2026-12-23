import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Contractions of sums of decomposed tensors

A contraction of tensors, each a sum of products of vectors at its slots, in which every slot
has two owners, one of either side, with dual families of vectors, is the sum over the colours
of the slots of the products of the coefficients.  This is the change of basis of a contraction.

Everything here is a helper for the comparison of the Turaev–Viro theory with an orbifold.

## Main results

* `DefectTQFT.Diagonal.prod_sum_eq_sum_colours`: a product of decomposed tensors as one.
* `DefectTQFT.Diagonal.sum_prod_mul_eq`: dual families at all slots cancel.
-/

open Finset

namespace DefectTQFT.Diagonal

variable {R : Type*} [CommRing R] {O F : Type*} [Fintype O] [Fintype F]
  [DecidableEq O] [DecidableEq F] {J : O → Type*} [∀ o, Fintype (J o)] {ι Γ : F → Type*}
  [∀ f, Fintype (ι f)]
  [∀ f, Fintype (Γ f)] [∀ f, DecidableEq (Γ f)]

/-- The coefficient of the colouring `γ` in the product of the tensors with the coefficients `w`
and the colours `c` at the slots that `o` gives them. -/
def coefficient (o : F → O) (w : ∀ x, J x → R) (c : ∀ x, J x → ∀ f, Γ f) (γ : ∀ f, Γ f) : R :=
  ∏ x, ∑ j, if ∀ f, o f = x → γ f = c x j f then w x j else 0

/-- A product of decomposed tensors is decomposed by the colourings of all slots. -/
theorem prod_sum_eq_sum_colours (o : F → O) (w : ∀ x, J x → R) (c : ∀ x, J x → ∀ f, Γ f)
    (P : ∀ f, Γ f → R) :
    ∏ x, ∑ j, w x j * ∏ f with o f = x, P f (c x j f) =
      ∑ γ : ∀ f, Γ f, coefficient o w c γ * ∏ f, P f (γ f) := by
  have e : ∀ γ : ∀ f, Γ f, coefficient o w c γ * ∏ f, P f (γ f) =
      ∑ K : ∀ x, J x, (∏ x, w x (K x)) *
        ∏ f, if γ f = c (o f) (K (o f)) f then P f (γ f) else 0 := by
    intro γ
    rw [coefficient, Fintype.prod_sum, sum_mul]
    refine sum_congr rfl fun K _ => ?_
    by_cases h : ∀ f, γ f = c (o f) (K (o f)) f
    · congr 1
      · exact prod_congr rfl fun x _ => if_pos fun f hf => by subst hf; exact h f
      · exact prod_congr rfl fun f _ => (if_pos (h f)).symm
    · obtain ⟨f, hf⟩ := not_forall.1 h
      rw [prod_eq_zero (i := o f) (mem_univ _) (if_neg fun h' => hf (h' f rfl)), zero_mul,
        prod_eq_zero (i := f) (mem_univ _) (if_neg hf), mul_zero]
  simp only [e]
  rw [sum_comm, Fintype.prod_sum]
  refine sum_congr rfl fun K _ => ?_
  rw [← mul_sum, ← Fintype.prod_sum fun f g => if g = c (o f) (K (o f)) f then P f g else 0]
  simp only [sum_ite_eq', mem_univ, if_true, prod_mul_distrib]
  rw [← prod_fiberwise univ o fun f => P f (c (o f) (K (o f)) f)]
  congr 1
  refine prod_congr rfl fun x _ => prod_congr rfl fun f hf => ?_
  obtain rfl := (mem_filter.1 hf).2
  rfl

/-- Against a product of vectors of dual families the colours are evaluated. -/
theorem sum_prod_mul_eq (P Q : ∀ f, ι f → Γ f → R)
    (h : ∀ f g g', ∑ i, P f i g * Q f i g' = if g = g' then 1 else 0) (γ₀ : ∀ f, Γ f)
    (B : (∀ f, Γ f) → R) :
    ∑ a : ∀ f, ι f, (∏ f, P f (a f) (γ₀ f)) * ∑ γ, B γ * ∏ f, Q f (a f) (γ f) = B γ₀ := by
  simp only [mul_sum, mul_left_comm _ (B _), ← prod_mul_distrib]
  rw [sum_comm]
  have e : ∀ γ : ∀ f, Γ f, ∑ a : ∀ f, ι f, B γ * ∏ f, P f (a f) (γ₀ f) * Q f (a f) (γ f) =
      B γ * ∏ f, if γ₀ f = γ f then 1 else 0 := fun γ => by
    rw [← mul_sum, ← Fintype.prod_sum fun f i => P f i (γ₀ f) * Q f i (γ f)]
    simp only [h]
  rw [sum_congr rfl fun γ _ => e γ, sum_eq_single γ₀ (fun γ _ hγ => ?_) (by simp)]
  · simp
  · obtain ⟨f, hf⟩ := Function.ne_iff.1 hγ
    rw [prod_eq_zero (i := f) (mem_univ _) (if_neg (Ne.symm hf)), mul_zero]

end DefectTQFT.Diagonal
