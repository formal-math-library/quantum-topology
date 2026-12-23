/-
Polynomials whose roots decay exponentially.
-/
import Canon.Lemmas.EmbeddedContact.Ends.HasDecay
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Polynomials with decaying roots

The lower coefficients of the monic polynomials whose roots are functions that decay exponentially
decay exponentially as well.

## Main results

* `EmbeddedContact.Ends.exists_hasDecay_coeff`: these coefficients.
* `EmbeddedContact.Ends.eval_derivative_prod_ne_zero`: the derivative at a simple root.
-/

open Polynomial

noncomputable section

namespace EmbeddedContact.Ends

variable {κ : Type*} {r : κ → ℝ × ℝ → ℂ} {S : Finset κ}

/-- The coefficients of the polynomial tend to those of the power. -/
private theorem exists_hasDecay_coeff_sub (hr : ∀ a ∈ S, ∃ δ > 0, HasDecay δ (r a)) (k m : ℕ) :
    ∃ δ > 0, HasDecay δ fun x => (X ^ k * ∏ a ∈ S, (X - C (r a x))).coeff m -
      (X ^ (k + S.card) : ℂ[X]).coeff m := by
  classical
  induction S using Finset.induction_on generalizing m with
  | empty =>
    refine ⟨1, one_pos, ?_⟩
    have h1 := (hasDecay_exp (-1)).clm (0 : ℝ →L[ℝ] ℂ)
    rw [neg_neg] at h1
    simpa using h1
  | insert a S ha ih =>
    have ih := ih fun b hb => hr b (Finset.mem_insert_of_mem hb)
    obtain ⟨δ, hδ, h1⟩ := hr a (Finset.mem_insert_self a S)
    have h2 (m : ℕ) : HasDecay δ fun x => (X ^ k * ∏ a ∈ S, (X - C (r a x))).coeff m * r a x := by
      obtain ⟨δ', hδ', h2⟩ := ih m
      have h3 := (h2.mono hδ'.le).add (hasDecay_const ((X ^ (k + S.card) : ℂ[X]).coeff m))
      simpa using h3.bilin h1 (.mul ℝ ℂ)
    have h3 (x : ℝ × ℝ) : X ^ k * ∏ b ∈ insert a S, (X - C (r b x)) =
        X ^ k * (∏ b ∈ S, (X - C (r b x))) * (X - C (r a x)) := by
      rw [Finset.prod_insert ha]
      ring
    simp only [h3, Finset.card_insert_of_notMem ha]
    cases m with
    | zero =>
      refine ⟨δ, hδ, ((h2 0).neg).congr (.of_forall fun x => ?_)⟩
      simp [← add_assoc, mul_coeff_zero]
    | succ m =>
      obtain ⟨δ', hδ', h4⟩ := ih m
      refine ⟨min δ' δ, lt_min hδ' hδ, ((h4.mono (min_le_left _ _)).sub
        ((h2 (m + 1)).mono (min_le_right _ _))).congr (.of_forall fun x => ?_)⟩
      beta_reduce
      rw [coeff_mul_X_sub_C, ← add_assoc, pow_succ, coeff_mul_X]
      ring

/-- **The lower coefficients** of a monic polynomial with decaying roots decay. -/
theorem exists_hasDecay_coeff (hr : ∀ a ∈ S, ∃ δ > 0, HasDecay δ (r a)) {k m : ℕ}
    (hm : m < k + S.card) :
    ∃ δ > 0, HasDecay δ fun x => (X ^ k * ∏ a ∈ S, (X - C (r a x))).coeff m := by
  simpa [coeff_X_pow, hm.ne] using exists_hasDecay_coeff_sub hr k m

/-- **The derivative at a simple root**. -/
theorem eval_derivative_prod_ne_zero {r : κ → ℂ} {k : ℕ} {a : κ} (ha : a ∈ S)
    (h : ∀ b ∈ S, r b = r a → b = a) (hk : k ≠ 0 → r a ≠ 0) :
    (derivative (X ^ k * ∏ a ∈ S, (X - C (r a)))).eval (r a) ≠ 0 := by
  classical
  rw [← Finset.mul_prod_erase _ _ ha, mul_left_comm, derivative_mul]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul,
    eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_pow, eval_prod]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun b hb => sub_ne_zero.2 fun hab => ?_)
  · by_cases h0 : k = 0
    · simp [h0]
    · exact pow_ne_zero _ (hk h0)
  · exact Finset.ne_of_mem_erase hb (h b (Finset.mem_of_mem_erase hb) hab.symm)

end EmbeddedContact.Ends
