/-
Bounds for solutions of a linear equation by Duhamel's formula.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Reversal
import Canon.Lemmas.Analysis.SemilinearFlow.Rotation

/-!
# Duhamel's formula

Let `v' + D v = f` for a diagonal operator `D`.  The coordinates of `v` with positive eigenvalues
are determined by the past and those with negative eigenvalues by the future, and both forget at the
rate of the eigenvalues.

## Main results

* `SemilinearFlow.norm_le_window`: the bound over a window.
* `SemilinearFlow.norm_le_integral_of_isSolution`: the bound by means.
-/

open Set MeasureTheory
open FarTopology.InstantonClosed.Cylinder (IsSolution cut cut_apply norm_le_of_sum_sq_le)
open scoped RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ}

/-- The length of a finite combination of the basis. -/
theorem norm_sq_sum_smul (F : Finset ι) (c : ι → ℝ) :
    ‖∑ k ∈ F, c k • b k‖ ^ 2 = ∑ k ∈ F, c k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
  simp [sq]

/-- **Duhamel's bound from the past**, for coordinates whose eigenvalues are at least `μ`. -/
theorem norm_cut_le_past {f v : ℝ → H} (hf : Continuous f) (h : IsSolution b lam f v)
    {F : Finset ι} {μ : ℝ} (hF : ∀ k ∈ F, μ ≤ lam k) {s t : ℝ} (hst : s ≤ t) :
    ‖cut b F (v t)‖ ≤
      Real.exp (-μ * (t - s)) * ‖v s‖ + ∫ r in s..t, Real.exp (-μ * (t - r)) * ‖f r‖ := by
  set x := cut b F (v t) with hx
  let y : ℝ → H := fun r => ∑ k ∈ F, (⟪b k, v t⟫ * Real.exp (-lam k * (t - r))) • b k
  have hy : Continuous y := by fun_prop
  have hy1 (r : ℝ) (hr : r ≤ t) : ‖y r‖ ≤ Real.exp (-μ * (t - r)) * ‖x‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [norm_sq_sum_smul, mul_pow, hx, cut_apply, norm_sq_sum_smul, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [mul_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_nonneg _) ?_ 2) (sq_nonneg _)
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (hF k hk)) (sub_nonneg.2 hr))
  have hy2 (r : ℝ) (w : H) : ⟪y r, w⟫ =
      ∑ k ∈ F, ⟪b k, v t⟫ * Real.exp (-lam k * (t - r)) * ⟪b k, w⟫ := by
    simp only [y, sum_inner, real_inner_smul_left]
  have hd (r : ℝ) : HasDerivAt (fun r => ⟪y r, v r⟫) ⟪y r, f r⟫ r := by
    simp only [hy2]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h1 : HasDerivAt (fun r => Real.exp (-lam k * (t - r)))
        (Real.exp (-lam k * (t - r)) * lam k) r :=
      (((hasDerivAt_id r).const_sub t).const_mul (-lam k)).exp.congr_deriv (by simp)
    exact ((h1.const_mul _).mul (h k r)).congr_deriv (by ring)
  have h1 : ‖x‖ * ‖x‖ = ⟪y s, v s⟫ + ∫ r in s..t, ⟪y r, f r⟫ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      (Continuous.intervalIntegrable (by fun_prop) _ _), add_sub_cancel, hy2, ← sq, hx, cut_apply,
      norm_sq_sum_smul]
    simp [sq]
  have h2 : ∫ r in s..t, ⟪y r, f r⟫ ≤
      ‖x‖ * ∫ r in s..t, Real.exp (-μ * (t - r)) * ‖f r‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hst (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun r hr => ?_
    refine (real_inner_le_norm _ _).trans ?_
    linarith [mul_le_mul_of_nonneg_right (hy1 r hr.2) (norm_nonneg (f r))]
  have h3 : ⟪y s, v s⟫ ≤ ‖x‖ * (Real.exp (-μ * (t - s)) * ‖v s‖) := by
    refine (real_inner_le_norm _ _).trans ?_
    linarith [mul_le_mul_of_nonneg_right (hy1 s hst) (norm_nonneg (v s))]
  obtain h0 | h0 := (norm_nonneg x).eq_or_lt
  · rw [← h0]
    exact add_nonneg (by positivity) (intervalIntegral.integral_nonneg hst fun r _ => by positivity)
  · exact le_of_mul_le_mul_left (by linarith) h0

/-- **Duhamel's bound from the future**, for coordinates whose eigenvalues are at most `-μ`. -/
theorem norm_cut_le_future {f v : ℝ → H} (hf : Continuous f) (h : IsSolution b lam f v)
    {F : Finset ι} {μ : ℝ} (hF : ∀ k ∈ F, lam k ≤ -μ) {s t : ℝ} (hst : t ≤ s) :
    ‖cut b F (v t)‖ ≤
      Real.exp (-μ * (s - t)) * ‖v s‖ + ∫ r in t..s, Real.exp (-μ * (r - t)) * ‖f r‖ := by
  have h1 := norm_cut_le_past (by fun_prop) (isSolution_reverse h) (F := F) (μ := μ)
    (fun k hk => le_neg.2 (hF k hk)) (neg_le_neg hst)
  have h2 := intervalIntegral.integral_comp_neg (a := -s) (b := -t)
    fun r => Real.exp (-μ * (r - t)) * ‖f r‖
  rw [neg_neg, neg_neg] at h2
  simp only [neg_neg, norm_neg] at h1
  rw [← h2]
  refine h1.trans_eq ?_
  simp only [sub_eq_add_neg, neg_neg, add_comm]

/-- A vector is bounded by its parts with large, small, and opposite eigenvalues. -/
theorem norm_le_of_cut_le {x : H} {μ A B C : ℝ}
    (hA : ∀ F : Finset ι, (∀ k ∈ F, μ ≤ lam k) → ‖cut b F x‖ ≤ A)
    (hB : ∀ F : Finset ι, (∀ k ∈ F, lam k ≤ -μ) → ‖cut b F x‖ ≤ B)
    (hC : ∀ F : Finset ι, (∀ k ∈ F, |lam k| < μ) → ‖cut b F x‖ ≤ C) : ‖x‖ ≤ A + B + C := by
  classical
  have hA0 := (norm_nonneg _).trans (hA ∅ (by simp))
  have hB0 := (norm_nonneg _).trans (hB ∅ (by simp))
  have hC0 := (norm_nonneg _).trans (hC ∅ (by simp))
  refine norm_le_of_sum_sq_le (b := b) (by positivity) fun F => ?_
  have h1 (F : Finset ι) {D : ℝ} (h : ‖cut b F x‖ ≤ D) : ∑ k ∈ F, ⟪b k, x⟫ ^ 2 ≤ D ^ 2 := by
    rw [← norm_sq_sum_smul (b := b), ← cut_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [← Finset.sum_filter_add_sum_filter_not F fun k => μ ≤ lam k,
    ← Finset.sum_filter_add_sum_filter_not (F.filter fun k => ¬μ ≤ lam k) fun k => lam k ≤ -μ]
  have h2 := h1 _ (hA (F.filter fun k => μ ≤ lam k) fun k hk => (Finset.mem_filter.1 hk).2)
  have h3 := h1 _ (hB ((F.filter fun k => ¬μ ≤ lam k).filter fun k => lam k ≤ -μ)
    fun k hk => (Finset.mem_filter.1 hk).2)
  have h4 := h1 _ (hC ((F.filter fun k => ¬μ ≤ lam k).filter fun k => ¬lam k ≤ -μ) fun k hk => by
    simp only [Finset.mem_filter, not_le] at hk
    exact abs_lt.2 ⟨hk.2, hk.1.2⟩)
  nlinarith [mul_nonneg hA0 hB0, mul_nonneg hA0 hC0, mul_nonneg hB0 hC0]

/-- **The bound over a window**: the ends of the window and the right side count less with their
distance, for coordinates whose eigenvalues are not small. -/
theorem norm_le_window {f v : ℝ → H} (hf : Continuous f) (h : IsSolution b lam f v) {μ r t C : ℝ}
    (hr : 0 ≤ r) (hC : ∀ F : Finset ι, (∀ k ∈ F, |lam k| < μ) → ‖cut b F (v t)‖ ≤ C) :
    ‖v t‖ ≤ Real.exp (-μ * r) * (‖v (t - r)‖ + ‖v (t + r)‖) +
      (∫ s in (t - r)..(t + r), Real.exp (-μ * |s - t|) * ‖f s‖) + C := by
  have h1 := norm_le_of_cut_le (fun F hF => norm_cut_le_past hf h hF (s := t - r) (t := t)
    (by linarith)) (fun F hF => norm_cut_le_future hf h hF (s := t + r) (t := t) (by linarith)) hC
  have hi (a c : ℝ) : IntervalIntegrable (fun s => Real.exp (-μ * |s - t|) * ‖f s‖) volume a c :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h2 : ∫ s in (t - r)..t, Real.exp (-μ * (t - s)) * ‖f s‖ =
      ∫ s in (t - r)..t, Real.exp (-μ * |s - t|) * ‖f s‖ :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le (by linarith)] at hs
      rw [abs_of_nonpos (by linarith [hs.2]), neg_sub]
  have h3 : ∫ s in t..(t + r), Real.exp (-μ * (s - t)) * ‖f s‖ =
      ∫ s in t..(t + r), Real.exp (-μ * |s - t|) * ‖f s‖ :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le (by linarith)] at hs
      rw [abs_of_nonneg (by linarith [hs.1])]
  rw [h2, h3, sub_sub_cancel, add_sub_cancel_left] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ t) (hi _ _)]
  linarith

/-- The integral of the weight over a window. -/
theorem integral_exp_neg_mul_abs_le {μ r : ℝ} (hμ : 0 < μ) (hr : 0 ≤ r) (t : ℝ) :
    ∫ s in (t - r)..(t + r), Real.exp (-μ * |s - t|) ≤ 2 / μ := by
  have h0 : ∫ s in 0..r, Real.exp (-μ * s) ≤ 1 / μ := by
    have h1 (s : ℝ) : HasDerivAt (fun s => -(Real.exp (-μ * s) / μ)) (Real.exp (-μ * s)) s :=
      (((((hasDerivAt_id s).const_mul (-μ)).exp).div_const μ).neg).congr_deriv (by
        field_simp
        simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s)
      (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero, Real.exp_zero]
    linarith [div_nonneg (Real.exp_nonneg (-μ * r)) hμ.le]
  have hi (a c : ℝ) : IntervalIntegrable (fun s => Real.exp (-μ * |s|)) volume a c :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h1 : ∫ s in 0..r, Real.exp (-μ * |s|) ≤ 1 / μ := by
    refine le_of_eq_of_le (intervalIntegral.integral_congr fun s hs => ?_) h0
    rw [uIcc_of_le hr] at hs
    rw [abs_of_nonneg hs.1]
  have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := r) fun s => Real.exp (-μ * |s|)
  simp only [abs_neg, neg_zero] at h2
  have h3 := intervalIntegral.integral_comp_sub_right (a := t - r) (b := t + r)
    (fun s => Real.exp (-μ * |s|)) t
  rw [h3, sub_sub_cancel_left, add_sub_cancel_left,
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi _ _), ← h2]
  exact (add_le_add h1 h1).trans_eq (by ring)

/-- The bound by means, for coordinates with positive eigenvalues. -/
private theorem norm_cut_le_integral {f v : ℝ → H} (hf : Continuous f) (hv : Continuous v)
    (h : IsSolution b lam f v) (t : ℝ) {d : ℝ} (hd : 0 < d) (F : Finset ι)
    (hF : ∀ k ∈ F, 0 ≤ lam k) :
    ‖cut b F (v t)‖ ≤ ∫ s in (t - d)..t, (d⁻¹ * ‖v s‖ + ‖f s‖) := by
  have hw (s : ℝ) : HasDerivAt (fun s => d⁻¹ * (s - (t - d))) d⁻¹ s :=
    (((hasDerivAt_id s).sub_const _).const_mul _).congr_deriv (mul_one _)
  have h1 := norm_cut_le_past (by fun_prop) (isSolution_smul h hw) hF (s := t - d) (t := t)
    (by linarith)
  simp only [sub_sub_cancel, inv_mul_cancel₀ hd.ne', one_smul, sub_self, mul_zero, zero_smul,
    norm_zero, zero_add, neg_zero, zero_mul, Real.exp_zero, one_mul] at h1
  refine h1.trans (intervalIntegral.integral_mono_on (by linarith)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, add_comm, Real.norm_of_nonneg (inv_nonneg.2 hd.le)]
  refine add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) ?_) _
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hd.le) (by linarith [hs.1])),
    inv_mul_le_one₀ hd]
  linarith [hs.2]

/-- **The bound by means**: a solution is bounded by its mean and the mean of the right side. -/
theorem norm_le_integral_of_isSolution {f v : ℝ → H} (hf : Continuous f) (hv : Continuous v)
    (h : IsSolution b lam f v) (t : ℝ) {d : ℝ} (hd : 0 < d) :
    ‖v t‖ ≤ ∫ s in (t - d)..(t + d), (d⁻¹ * ‖v s‖ + ‖f s‖) := by
  have hi (a c : ℝ) : IntervalIntegrable (fun s => d⁻¹ * ‖v s‖ + ‖f s‖) volume a c :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h1 (F : Finset ι) (hF : ∀ k ∈ F, lam k ≤ -0) :
      ‖cut b F (v t)‖ ≤ ∫ s in t..(t + d), (d⁻¹ * ‖v s‖ + ‖f s‖) := by
    have h1 := norm_cut_le_integral (by fun_prop) (by fun_prop) (isSolution_reverse h) (-t) hd F
      fun k hk => le_neg.2 (hF k hk)
    have h2 := intervalIntegral.integral_comp_neg (a := -t - d) (b := -t)
      fun s => d⁻¹ * ‖v s‖ + ‖f s‖
    simp only [neg_neg, norm_neg] at h1
    rwa [h2, neg_neg, neg_sub_left, neg_neg, add_comm d] at h1
  have h2 := norm_le_of_cut_le (norm_cut_le_integral hf hv h t hd) h1 (C := 0) fun F hF => by
    obtain rfl : F = ∅ := Finset.eq_empty_of_forall_notMem fun k hk =>
      (abs_nonneg _).not_gt (hF k hk)
    simp [cut_apply]
  rwa [add_zero, intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)] at h2

end SemilinearFlow
