/-
The largest of finitely many functions of one variable.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The largest of finitely many functions

If any two of finitely many functions of one variable have the same derivative wherever both are
nearly largest, the same functions are largest at all times, and their differences do not change.

## Main results

* `sub_eq_sub_of_hasDerivWithinAt`: the differences do not change.
-/

open Set

noncomputable section

variable {ι : Type*} [Finite ι] {u u' : ι → ℝ → ℝ} {δ : ℝ}

/-- Let any two of finitely many functions of one variable have the same derivative wherever both
are nearly largest. Then the same functions are nearly largest at all times. -/
theorem nearlyLargest_iff_of_hasDerivWithinAt (hδ : 0 < δ)
    (hu : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (u i) (u' i t) (Icc 0 1) t)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, (∀ k, u k t < u i t + δ) → (∀ k, u k t < u j t + δ) →
      u' i t = u' j t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : ι) :
    (∀ k, u k t < u i t + δ) ↔ ∀ k, u k 0 < u i 0 + δ := by
  have := Fintype.ofFinite ι
  classical
  let ρ : ℝ → ℝ := fun s => Real.smoothTransition (s / δ + 1)
  have hρ0 : ∀ s, ρ s = 0 ↔ s ≤ -δ := fun s => by
    rw [Real.smoothTransition.zero_iff_nonpos, ← le_neg_iff_add_nonpos_right, div_le_iff₀ hδ,
      neg_one_mul]
  have hρ : Differentiable ℝ ρ :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).comp
      ((differentiable_id.div_const δ).add_const 1)
  have hρ' : ∀ s, s ≤ -δ ∨ 0 ≤ s → deriv ρ s = 0 := fun s hs => by
    rcases hs with hs | hs
    · exact IsLocalMin.deriv_eq_zero (.of_forall fun r => by
        rw [(hρ0 s).2 hs]; exact Real.smoothTransition.nonneg _)
    · refine IsLocalMax.deriv_eq_zero (.of_forall fun r => ?_)
      rw [show ρ s = 1 from Real.smoothTransition.one_of_one_le (by
        have := div_nonneg hs hδ.le; linarith)]
      exact Real.smoothTransition.le_one _
  have hw : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => ∏ k, ρ (u i s - u k s)) 0 (Icc 0 1) t := fun t ht => by
    refine (HasDerivWithinAt.fun_finsetProd fun k _ =>
      (hρ _).hasDerivAt.comp_hasDerivWithinAt t ((hu i t ht).sub (hu k t ht))).congr_deriv
        (Finset.sum_eq_zero fun k _ => ?_)
    by_cases h1 : ∃ l ≠ k, u i t - u l t ≤ -δ
    · obtain ⟨l, hl, h1⟩ := h1
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩) ((hρ0 _).2 h1),
        zero_smul]
    · by_cases h2 : u i t - u k t ≤ -δ ∨ 0 ≤ u i t - u k t
      · simp only [Pi.sub_apply, hρ' _ h2, zero_mul, smul_zero]
      · push Not at h1 h2
        have h3 : ∀ l, u l t < u i t + δ := fun l => by
          rcases eq_or_ne l k with rfl | hl
          · linarith [h2.1]
          · linarith [h1 l hl]
        rw [h t ht i k h3 fun l => by linarith [h3 l, h2.2], sub_self, mul_zero, smul_zero]
  have h0 : ∀ t, (∏ k, ρ (u i t - u k t)) ≠ 0 ↔ ∀ k, u k t < u i t + δ := fun t => by
    simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies, Ne, hρ0, not_le]
    exact forall_congr' fun k => ⟨fun h => by linarith, fun h => by linarith⟩
  rw [← h0, ← h0, constant_of_derivWithin_zero (fun t ht => (hw t ht).differentiableWithinAt)
    (fun t ht => (hw t (Ico_subset_Icc_self ht)).derivWithin
      (uniqueDiffOn_Icc_zero_one t (Ico_subset_Icc_self ht))) t ht]

/-- Let any two of finitely many functions of one variable have the same derivative wherever both
are nearly largest. Then the differences of the functions which are nearly largest at the time zero
do not change, and the same functions are largest at all times. -/
theorem sub_eq_sub_of_hasDerivWithinAt (hδ : 0 < δ)
    (hu : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (u i) (u' i t) (Icc 0 1) t)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, (∀ k, u k t < u i t + δ) → (∀ k, u k t < u j t + δ) →
      u' i t = u' j t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∀ i j, (∀ k, u k 0 < u i 0 + δ) → (∀ k, u k 0 < u j 0 + δ) →
      u i t - u j t = u i 0 - u j 0) ∧
    ∀ i, (∀ k, u k t ≤ u i t) ↔ ∀ k, u k 0 ≤ u i 0 := by
  have h1 : ∀ i j, (∀ k, u k 0 < u i 0 + δ) → (∀ k, u k 0 < u j 0 + δ) →
      u i t - u j t = u i 0 - u j 0 := fun i j hi hj => by
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (u i - u j) 0 (Icc 0 1) t := fun t ht =>
      ((hu i t ht).sub (hu j t ht)).congr_deriv (sub_eq_zero.2 (h t ht i j
        ((nearlyLargest_iff_of_hasDerivWithinAt hδ hu h ht i).2 hi)
        ((nearlyLargest_iff_of_hasDerivWithinAt hδ hu h ht j).2 hj)))
    exact constant_of_derivWithin_zero (fun t ht => (hd t ht).differentiableWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).derivWithin
        (uniqueDiffOn_Icc_zero_one t (Ico_subset_Icc_self ht))) t ht
  have h2 : ∀ {a b : ℝ}, (∀ i, (∀ k, u k a < u i a + δ) ↔ ∀ k, u k b < u i b + δ) →
      (∀ i j, (∀ k, u k a < u i a + δ) → (∀ k, u k a < u j a + δ) →
        u i a - u j a = u i b - u j b) → ∀ i, (∀ k, u k a ≤ u i a) → ∀ k, u k b ≤ u i b := by
    intro a b hab hs i hi k
    have hi' : ∀ k, u k a < u i a + δ := fun k => by linarith [hi k]
    by_cases hk : ∀ l, u l b < u k b + δ
    · linarith [hs i k hi' ((hab k).2 hk), hi k]
    · push Not at hk
      obtain ⟨l, hl⟩ := hk
      linarith [(hab i).1 hi' l]
  have h3 := nearlyLargest_iff_of_hasDerivWithinAt hδ hu h ht
  exact ⟨h1, fun i => ⟨h2 h3 (fun i j hi hj => h1 i j ((h3 i).1 hi) ((h3 j).1 hj)) i,
    h2 (fun i => (h3 i).symm) (fun i j hi hj => (h1 i j hi hj).symm) i⟩⟩
