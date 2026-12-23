/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Products of functions of one variable each, with two tied variables

The integral of a product of functions of one real variable each is the product of their
integrals.  If one variable is tied to another one, by a relation that leaves it little room, the
integral over the tied sequences is small.

## Main results

* `TiedVariables.setIntegral_prod_le`: the bound.
-/

open MeasureTheory Set

namespace TiedVariables

/-- **Two tied variables.**  Let `f k` be nonnegative integrable functions of one real variable
each.  If the variable number `i` is tied to the variable number `j` by a measurable relation such
that the integral of `f i` over the values that are tied to any one value of the variable `j` is at
most `A`, then the integral of the product over the tied sequences is at most `A` times the product
of the integrals of the functions of the other variables. -/
theorem setIntegral_prod_le {m : ℕ} {f : Fin m → ℝ → ℝ} (hf : ∀ k, Integrable (f k))
    (h0 : ∀ k t, 0 ≤ f k t) {i j : Fin m} (hij : j ≠ i) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {A : ℝ} (hA : ∀ t, f j t ≠ 0 → ∫ s in {s | (s, t) ∈ S}, f i s ≤ A) :
    ∫ τ in {τ : Fin m → ℝ | (τ i, τ j) ∈ S}, ∏ k, f k (τ k) ≤ A * ∏ k ∈ {i}ᶜ, ∫ t, f k t := by
  obtain _ | n := m
  · exact i.elim0
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij
  have hmeas : MeasurableSet {τ : Fin (n + 1) → ℝ | (τ i, τ (i.succAbove j')) ∈ S} :=
    hS.preimage ((measurable_pi_apply i).prodMk (measurable_pi_apply _))
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have hint := (Integrable.fintype_prod (f := f) (μ := fun _ => volume) hf).indicator hmeas
  rw [← volume_pi, ← he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)] at hint
  have hval : ∀ z : ℝ × (Fin n → ℝ),
      {τ : Fin (n + 1) → ℝ | (τ i, τ (i.succAbove j')) ∈ S}.indicator (fun τ => ∏ k, f k (τ k))
        ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm z) =
      {s | (s, z.2 j') ∈ S}.indicator (f i) z.1 * ∏ k, f (i.succAbove k) (z.2 k) := by
    rintro ⟨s, x⟩
    by_cases h : (s, x j') ∈ S
    · rw [indicator_of_mem (by simpa using h), indicator_of_mem (by simpa using h),
        Fin.prod_univ_succAbove _ i]
      simp
    · rw [indicator_of_notMem (by simpa using h), indicator_of_notMem (by simpa using h), zero_mul]
  have hprod : Integrable fun x : Fin n → ℝ => ∏ k, f (i.succAbove k) (x k) :=
    Integrable.fintype_prod (f := fun k => f (i.succAbove k)) fun k => hf _
  rw [← integral_indicator hmeas, ← he.integral_comp', integral_congr_ae (ae_of_all _ hval),
    Measure.volume_eq_prod, integral_prod_symm _ (hint.congr (ae_of_all _ hval))]
  calc ∫ x : Fin n → ℝ, ∫ s, {s | (s, x j') ∈ S}.indicator (f i) s * ∏ k, f (i.succAbove k) (x k)
      ≤ ∫ x : Fin n → ℝ, A * ∏ k, f (i.succAbove k) (x k) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => integral_nonneg fun s => mul_nonneg
          (indicator_nonneg (fun t _ => h0 i t) s) (Finset.prod_nonneg fun k _ => h0 _ _))
          (hprod.const_mul A) (ae_of_all _ fun x => ?_)
        have hP : 0 ≤ ∏ k, f (i.succAbove k) (x k) := Finset.prod_nonneg fun k _ => h0 _ _
        dsimp only
        rw [integral_mul_const, integral_indicator (show MeasurableSet {s | (s, x j') ∈ S} from
          measurable_prodMk_right hS)]
        by_cases h : f (i.succAbove j') (x j') = 0
        · have h' : ∏ k, f (i.succAbove k) (x k) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j') h
          simp only [h', mul_zero, le_refl]
        · exact mul_le_mul_of_nonneg_right (hA _ h) hP
    _ = A * ∏ k ∈ {i}ᶜ, ∫ t, f k t := by
        rw [integral_const_mul, integral_fintype_prod_volume_eq_prod, ← Fin.image_succAbove_univ,
          Finset.prod_image fun _ _ _ _ h => Fin.succAbove_right_injective h]

/-- The integral of a nonnegative integrable function over a set that finitely many sets cover is at
most the sum of the integrals over these sets. -/
theorem setIntegral_le_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι]
    {f : α → ℝ} (hf : Integrable f μ) (h0 : ∀ x, 0 ≤ f x) {S : Set α} {T : ι → Set α}
    (hST : S ⊆ ⋃ i, T i) : ∫ x in S, f x ∂μ ≤ ∑ i, ∫ x in T i, f x ∂μ := by
  have hle : μ.restrict S ≤ ∑ i, μ.restrict (T i) :=
    (Measure.restrict_mono hST le_rfl).trans
      (Measure.restrict_iUnion_le.trans_eq (Measure.sum_fintype _))
  rw [← integral_finsetSum_measure fun i _ => hf.integrableOn]
  exact integral_mono_measure hle (ae_of_all _ h0)
    (integrable_finsetSum_measure.2 fun i _ => hf.integrableOn)

end TiedVariables
