/-
The primitive of `β α'` of two piecewise continuously differentiable functions.
-/
import Canon.Analysis.PiecewiseContDiff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The integral `∫ β α'` of piecewise `C¹` functions

For real functions `α`, `β`, piecewise `C¹` on `[a, b]`, the function `J t = ∫ₐᵗ β α'` is
continuous and satisfies `J t - J s = β s (α t - α s) + O((t - s)²)` on the interval.

## Main results

* `IsPiecewiseContDiffOn.continuousOn`, `IsPiecewiseContDiffOn.exists_abs_sub_le`: piecewise `C¹`
  functions are continuous and Lipschitz.
* `IsPiecewiseContDiffOn.exists_intervalIntegral_estimate`: the estimate.
-/

open Set MeasureTheory
open scoped NNReal

namespace IsPiecewiseContDiffOn

variable {α β : ℝ → ℝ} {a b : ℝ}

/-- A piecewise `C¹` function is continuous on its interval. -/
theorem continuousOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (h : IsPiecewiseContDiffOn f a b) : ContinuousOn f (Icc a b) := by
  obtain ⟨m, τ, hτ, rfl, rfl, hf⟩ := h
  suffices ∀ k : Fin (m + 1), ContinuousOn f (Icc (τ 0) (τ k)) from this _
  intro k
  induction k using Fin.induction with
  | zero => simp [continuousOn_singleton]
  | succ i ih =>
    rw [← Icc_union_Icc_eq_Icc (hτ (Fin.zero_le i.castSucc)) (hτ i.castSucc_le_succ)]
    exact ih.union_of_isClosed (hf i).continuousOn isClosed_Icc isClosed_Icc

/-- A piecewise `C¹` function is Lipschitz on its interval. -/
theorem exists_abs_sub_le (h : IsPiecewiseContDiffOn α a b) :
    ∃ L, 0 ≤ L ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |α t - α s| ≤ L * |t - s| := by
  obtain ⟨m, τ, hτ, rfl, rfl, hf⟩ := h
  suffices ∀ k : Fin (m + 1), ∃ L, 0 ≤ L ∧ ∀ s ∈ Icc (τ 0) (τ k), ∀ t ∈ Icc (τ 0) (τ k),
      |α t - α s| ≤ L * |t - s| from this _
  intro k
  induction k using Fin.induction with
  | zero =>
    refine ⟨0, le_rfl, fun s hs t ht => ?_⟩
    rw [Icc_self, mem_singleton_iff] at hs ht
    simp [hs, ht]
  | succ i ih =>
    obtain ⟨L, hL, hle⟩ := ih
    obtain ⟨K, hK⟩ := (hf i).exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
    have hK' : ∀ s ∈ Icc (τ i.castSucc) (τ i.succ), ∀ t ∈ Icc (τ i.castSucc) (τ i.succ),
        |α t - α s| ≤ K * |t - s| := fun s hs t ht => hK.norm_sub_le ht hs
    refine ⟨L + K, by positivity, fun s hs t ht => ?_⟩
    wlog hst : s ≤ t generalizing s t with H
    · rw [abs_sub_comm, abs_sub_comm t s]
      exact H t ht s hs (le_of_not_ge hst)
    have hmono : ∀ {x : ℝ} {C : ℝ}, x ≤ C * |t - s| → C ≤ L + K → x ≤ (L + K) * |t - s| :=
      fun hx hC => hx.trans (mul_le_mul_of_nonneg_right hC (abs_nonneg _))
    rcases le_total t (τ i.castSucc) with h1 | h1
    · exact hmono (hle s ⟨hs.1, hst.trans h1⟩ t ⟨ht.1, h1⟩) (le_add_of_nonneg_right K.coe_nonneg)
    rcases le_total (τ i.castSucc) s with h2 | h2
    · exact hmono (hK' s ⟨h2, hs.2⟩ t ⟨h1, ht.2⟩) (le_add_of_nonneg_left hL)
    refine (abs_sub_le _ (α (τ i.castSucc)) _).trans ?_
    have e1 := hle s ⟨hs.1, h2⟩ _ ⟨hτ (Fin.zero_le _), le_rfl⟩
    have e2 := hK' _ ⟨le_rfl, hτ i.castSucc_le_succ⟩ t ⟨h1, ht.2⟩
    rw [abs_of_nonneg (sub_nonneg.2 h1)] at e2
    rw [abs_of_nonneg (sub_nonneg.2 h2)] at e1
    rw [abs_of_nonneg (sub_nonneg.2 hst)]
    nlinarith [mul_nonneg hL (sub_nonneg.2 h1), mul_nonneg K.coe_nonneg (sub_nonneg.2 h2)]

/-- The derivative of a function that is `C¹` on a closed interval is integrable there, times a
continuous function. -/
private theorem intervalIntegrable_mul_deriv {u v : ℝ} (huv : u ≤ v)
    (hα : ContDiffOn ℝ 1 α (Icc u v)) (hβ : ContinuousOn β (Icc u v)) :
    IntervalIntegrable (fun t => β t * deriv α t) volume u v := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  have h : ContinuousOn (fun t => β t * derivWithin α (Icc u v) t) (uIcc u v) := by
    rw [uIcc_of_le huv]
    exact hβ.mul (hα.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl)
  refine h.intervalIntegrable.congr_uIoo fun t ht => ?_
  rw [uIoo_of_le huv] at ht
  simp only [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- `β α'` is integrable. -/
private theorem intervalIntegrable_mul_deriv_piecewise (hα : IsPiecewiseContDiffOn α a b)
    (hβ : ContinuousOn β (Icc a b)) :
    IntervalIntegrable (fun t => β t * deriv α t) volume a b := by
  obtain ⟨m, τ, hτ, rfl, rfl, hf⟩ := hα
  suffices ∀ k : Fin (m + 1), IntervalIntegrable (fun t => β t * deriv α t) volume (τ 0) (τ k) from
    this _
  intro k
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    exact ih.trans (intervalIntegrable_mul_deriv (hτ i.castSucc_le_succ) (hf i)
      (hβ.mono (Icc_subset_Icc (hτ (Fin.zero_le _)) (hτ (Fin.le_last _)))))

/-- A piecewise `C¹` function is differentiable outside finitely many points. -/
private theorem exists_finite_hasDerivAt (hα : IsPiecewiseContDiffOn α a b) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ t ∈ Icc a b, t ∉ S → HasDerivAt α (deriv α t) t := by
  obtain ⟨m, τ, hτ, rfl, rfl, hf⟩ := hα
  refine ⟨range τ, finite_range τ, ?_⟩
  suffices ∀ k : Fin (m + 1), ∀ t ∈ Icc (τ 0) (τ k), t ∉ range τ →
      HasDerivAt α (deriv α t) t from this _
  intro k
  induction k using Fin.induction with
  | zero => exact fun t ht hne => absurd ⟨0, le_antisymm ht.1 ht.2⟩ hne
  | succ i ih =>
    intro t ht hne
    rcases le_or_gt t (τ i.castSucc) with h | h
    · exact ih t ⟨ht.1, h⟩ hne
    · exact (((hf i).differentiableOn one_ne_zero t ⟨h.le, ht.2⟩).differentiableAt
        (Icc_mem_nhds h (lt_of_le_of_ne ht.2 fun h' => hne ⟨_, h'.symm⟩))).hasDerivAt

/-- **The primitive of `β α'`.**  It is continuous, and its increments are `β s (α t - α s)` up to
a square. -/
theorem exists_intervalIntegral_estimate (hab : a ≤ b) (hα : IsPiecewiseContDiffOn α a b)
    (hβ : IsPiecewiseContDiffOn β a b) :
    ContinuousOn (fun t => ∫ r in a..t, β r * deriv α r) (Icc a b) ∧
    ∃ C : ℝ, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |α t - α s| ≤ C * |t - s| ∧
      |(∫ r in a..t, β r * deriv α r) - (∫ r in a..s, β r * deriv α r) - β s * (α t - α s)| ≤
        C * (t - s) ^ 2 := by
  have hint := intervalIntegrable_mul_deriv_piecewise hα hβ.continuousOn
  have hd : IntervalIntegrable (deriv α) volume a b := by
    simpa using intervalIntegrable_mul_deriv_piecewise (β := fun _ => (1 : ℝ)) hα continuousOn_const
  have hcont : ContinuousOn (fun t => ∫ r in a..t, β r * deriv α r) (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rwa [uIcc_of_le hab] at h
  obtain ⟨L, hL, hLα⟩ := hα.exists_abs_sub_le
  obtain ⟨K, hK, hKβ⟩ := hβ.exists_abs_sub_le
  obtain ⟨S, hS, hderiv⟩ := exists_finite_hasDerivAt hα
  refine ⟨hcont, L + K * L, fun s hs t ht => ⟨(hLα s hs t ht).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)), ?_⟩⟩
  have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
  have hsub' : uIcc s t ⊆ uIcc a b := hsub.trans_eq (uIcc_of_le hab).symm
  have hI : ∀ {x}, x ∈ Icc a b →
      IntervalIntegrable (fun r => β r * deriv α r) volume a x := fun hx =>
    hint.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)
  have hftc : ∫ r in s..t, deriv α r = α t - α s :=
    MeasureTheory.integral_eq_of_hasDerivAt_off_countable α (deriv α) hS.countable
      (hα.continuousOn.mono hsub) (fun r hr => hderiv r (hsub (Ioo_subset_Icc_self hr.1)) hr.2)
      (hd.mono_set hsub')
  rw [intervalIntegral.integral_interval_sub_left (hI ht) (hI hs), ← hftc,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hint.mono_set hsub')
      ((hd.mono_set hsub').const_mul _), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (C := K * |t - s| * L) ?_).trans ?_
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (max s t))] with r hne hr
    have hne' : r ≠ max s t := hne
    have hr' : r ∈ Ioo (min s t) (max s t) := ⟨hr.1, lt_of_le_of_ne hr.2 hne'⟩
    have hrI : r ∈ Icc a b := hsub (Ioo_subset_Icc_self hr')
    rw [← sub_mul, norm_mul]
    refine mul_le_mul ((hKβ s hs r hrI).trans (mul_le_mul_of_nonneg_left ?_ hK)) ?_
      (norm_nonneg _) (by positivity)
    · exact Set.abs_sub_left_of_mem_uIcc (Ioo_subset_Icc_self hr')
    · exact norm_deriv_le_of_lip' hL (Filter.eventually_of_mem
        (Icc_mem_nhds ((le_min hs.1 ht.1).trans_lt hr'.1) (hr'.2.trans_le (max_le hs.2 ht.2)))
        fun y hy => hLα r hrI y hy)
  · rw [show K * |t - s| * L * |t - s| = K * L * (|t - s| * |t - s|) by ring,
      abs_mul_abs_self, ← sq]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL) (sq_nonneg _)

end IsPiecewiseContDiffOn
