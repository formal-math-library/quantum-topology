/-
Changes of the parameter of an arc with given slow starts at its two ends.
-/
import Canon.Bridge.Proofs.Skein.Marked.CurveReparam
import Canon.Lemmas.Analysis.SmoothReparam

/-!
# Slow starts at both ends

Two functions with positive speed at zero, read at a small multiple of the time, start a change of
the parameter of an arc from its two ends, each for a quarter of the time.

## Main results

* `Skein.MarkedBridge.exists_endParameter`
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Skein.MarkedBridge

/-- The cut-off of one end: one for times between `-1/16` and `1/4`, zero outside `(-1/4, 3/8)`. -/
def endWeight (t : ℝ) : ℝ :=
  SmoothReparam.step (-1 / 4) (-1 / 16) t * (1 - SmoothReparam.step (1 / 4) (3 / 8) t)

theorem contDiff_endWeight : ContDiff ℝ ∞ endWeight :=
  (SmoothReparam.contDiff_step _ _).mul (contDiff_const.sub (SmoothReparam.contDiff_step _ _))

theorem endWeight_mem (t : ℝ) : endWeight t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (SmoothReparam.step_nonneg _ _ _) (sub_nonneg.2 (SmoothReparam.step_le_one _ _ _)),
    mul_le_one₀ (SmoothReparam.step_le_one _ _ _) (sub_nonneg.2 (SmoothReparam.step_le_one _ _ _))
      (sub_le_self 1 (SmoothReparam.step_nonneg _ _ _))⟩

theorem endWeight_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 4)) : endWeight t = 1 := by
  rw [endWeight, SmoothReparam.step_of_ge (by norm_num) (by linarith [ht.1]),
    SmoothReparam.step_of_le (by norm_num) ht.2]
  ring

theorem endWeight_of_le {t : ℝ} (ht : t ≤ -1 / 4) : endWeight t = 0 := by
  rw [endWeight, SmoothReparam.step_of_le (by norm_num) ht, zero_mul]

theorem endWeight_of_ge {t : ℝ} (ht : 3 / 8 ≤ t) : endWeight t = 0 := by
  rw [endWeight, SmoothReparam.step_of_ge (a := 1 / 4) (by norm_num) ht, sub_self, mul_zero]

theorem hasDerivAt_endWeight (t : ℝ) : HasDerivAt endWeight (deriv endWeight t) t :=
  ((contDiff_endWeight.differentiable (by simp)) t).hasDerivAt

/-- The cut-off rises before `-1/16` and falls after `1/4`. -/
theorem deriv_endWeight_sign (t : ℝ) :
    (t ≤ -1 / 16 → 0 ≤ deriv endWeight t) ∧ (1 / 4 ≤ t → deriv endWeight t ≤ 0) ∧
      (t ∈ Icc (-1 / 16 : ℝ) (1 / 4) → deriv endWeight t = 0) := by
  have h1 := SmoothReparam.hasDerivAt_step (-1 / 4) (-1 / 16) t
  have h2 := SmoothReparam.hasDerivAt_step (1 / 4) (3 / 8) t
  have h : HasDerivAt endWeight
      (deriv (SmoothReparam.step (-1 / 4) (-1 / 16)) t *
          (1 - SmoothReparam.step (1 / 4) (3 / 8) t) +
        SmoothReparam.step (-1 / 4) (-1 / 16) t *
          -deriv (SmoothReparam.step (1 / 4) (3 / 8)) t) t :=
    h1.mul (h2.const_sub 1)
  rw [h.deriv]
  have hp := SmoothReparam.deriv_step_nonneg (a := (-1 / 4 : ℝ)) (b := -1 / 16) (by norm_num) t
  have hq := SmoothReparam.deriv_step_nonneg (a := (1 / 4 : ℝ)) (b := 3 / 8) (by norm_num) t
  refine ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_⟩
  · rw [SmoothReparam.deriv_step_of_le (a := 1 / 4) (by norm_num) (by linarith)]
    simp only [neg_zero, mul_zero, add_zero]
    exact mul_nonneg hp (sub_nonneg.2 (SmoothReparam.step_le_one _ _ _))
  · rw [SmoothReparam.deriv_step_of_ge (b := -1 / 16) (by norm_num) (by linarith)]
    simp only [zero_mul, zero_add, mul_neg, neg_nonpos]
    exact mul_nonneg (SmoothReparam.step_nonneg _ _ _) hq
  · rw [SmoothReparam.deriv_step_of_ge (b := -1 / 16) (by norm_num) ht.1,
      SmoothReparam.deriv_step_of_le (a := 1 / 4) (by norm_num) ht.2]
    ring

/-- A slow start replaces the identity under the cut-off with speed above minus one. -/
theorem exists_slowStart {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (h0 : l 0 = 0) (hd : 0 < deriv l 0) :
    ∃ K > 0, ∀ k ∈ Ioo 0 K, ∀ t, -1 < deriv (fun t => endWeight t * (l (k * t) - t)) t := by
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < deriv l r ∧ |l r| < 1 / 16 :=
    ((((hl.continuous_deriv (by simp)).tendsto 0).eventually_const_lt hd)).and
      ((hl.continuous.abs.tendsto 0).eventually_lt_const (by rw [h0, abs_zero]; norm_num))
  obtain ⟨K, hK, hKl⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨K, hK, fun k hk t => ?_⟩
  have hder : HasDerivAt (fun t => endWeight t * (l (k * t) - t))
      (deriv endWeight t * (l (k * t) - t) + endWeight t * (deriv l (k * t) * k - 1)) t := by
    have h1 : HasDerivAt (fun t => l (k * t)) (deriv l (k * t) * k) t :=
      (hl.differentiable (by simp) (k * t)).hasDerivAt.comp t
        (by simpa using (hasDerivAt_id t).const_mul k)
    exact (hasDerivAt_endWeight t).mul (h1.sub (hasDerivAt_id t))
  rw [hder.deriv]
  obtain ⟨hlo, hhi, hmid⟩ := deriv_endWeight_sign t
  by_cases ht : t ∈ Icc (-1 / 4 : ℝ) (3 / 8)
  · obtain ⟨hl', hls⟩ := hKl (y := k * t) (by
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hk.1]
      calc k * |t| ≤ k * 1 := mul_le_mul_of_nonneg_left
            (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) hk.1.le
        _ < K := by linarith [hk.2])
    obtain ⟨ha, hb⟩ := abs_lt.1 hls
    have h1 : 0 ≤ deriv endWeight t * (l (k * t) - t) := by
      rcases le_total t (-1 / 16) with h | h
      · exact mul_nonneg (hlo h) (by linarith)
      rcases le_total t (1 / 4) with h' | h'
      · rw [hmid ⟨h, h'⟩, zero_mul]
      · exact mul_nonneg_of_nonpos_of_nonpos (hhi h') (by linarith)
    obtain ⟨hw0, hw1⟩ := endWeight_mem t
    rcases hw0.eq_or_lt with hw | hw
    · rw [← hw, zero_mul, add_zero]; linarith
    · nlinarith [mul_pos hw (mul_pos hl' hk.1)]
  · have hz : endWeight =ᶠ[𝓝 t] fun _ => 0 := by
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with ht | ht
      · filter_upwards [eventually_lt_nhds ht] with u hu using endWeight_of_le hu.le
      · filter_upwards [eventually_gt_nhds ht] with u hu using endWeight_of_ge hu.le
    rw [hz.deriv_eq, deriv_const, hz.self_of_nhds]
    norm_num

/-- **Slow starts at both ends.** -/
theorem exists_endParameter {l₀ l₁ : ℝ → ℝ} (hl₀ : ContDiff ℝ ∞ l₀) (hl₁ : ContDiff ℝ ∞ l₁)
    (h₀ : l₀ 0 = 0) (h₁ : l₁ 0 = 0) (hd₀ : 0 < deriv l₀ 0) (hd₁ : 0 < deriv l₁ 0) :
    ∃ K > 0, ∀ k ∈ Ioo 0 K, ∃ θ, IsArcParameter θ ∧
      ∀ τ ∈ Icc (0 : ℝ) (1 / 4), θ τ = l₀ (k * τ) ∧ 1 - θ (1 - τ) = l₁ (k * τ) := by
  obtain ⟨K₀, hK₀, hs₀⟩ := exists_slowStart hl₀ h₀ hd₀
  obtain ⟨K₁, hK₁, hs₁⟩ := exists_slowStart hl₁ h₁ hd₁
  refine ⟨min K₀ K₁, lt_min hK₀ hK₁, fun k hk => ?_⟩
  let g₀ : ℝ → ℝ := fun t => endWeight t * (l₀ (k * t) - t)
  let g₁ : ℝ → ℝ := fun t => endWeight t * (l₁ (k * t) - t)
  have hg : ∀ l : ℝ → ℝ, ContDiff ℝ ∞ l →
      ContDiff ℝ ∞ fun t => endWeight t * (l (k * t) - t) := fun l hl =>
    contDiff_endWeight.mul ((hl.comp (contDiff_const.mul contDiff_id)).sub contDiff_id)
  have hoff : ∀ l : ℝ → ℝ, ∀ t, 3 / 8 ≤ t → endWeight t * (l (k * t) - t) = 0 := fun l t ht => by
    rw [endWeight_of_ge ht, zero_mul]
  refine ⟨fun t => t + g₀ t - g₁ (1 - t), ⟨(contDiff_id.add (hg _ hl₀)).sub
    ((hg _ hl₁).comp (contDiff_const.sub contDiff_id)), fun t => ?_, ?_, ?_⟩, fun τ hτ => ?_⟩
  · have hd0 := ((hg _ hl₀).differentiable (by simp) t).hasDerivAt
    have hd1 := ((hg _ hl₁).differentiable (by simp) (1 - t)).hasDerivAt.comp t
      ((hasDerivAt_id t).const_sub 1)
    have hd : HasDerivAt (fun t => t + g₀ t - g₁ (1 - t))
        (1 + deriv g₀ t - deriv g₁ (1 - t) * -1) t := ((hasDerivAt_id t).add hd0).sub hd1
    rw [hd.deriv]
    have h0 := hs₀ k ⟨hk.1, hk.2.trans_le (min_le_left _ _)⟩ t
    have h1 := hs₁ k ⟨hk.1, hk.2.trans_le (min_le_right _ _)⟩ (1 - t)
    have hz : ∀ l : ℝ → ℝ, ∀ u, 3 / 8 < u →
        deriv (fun t => endWeight t * (l (k * t) - t)) u = 0 := fun l u hu => by
      have e : (fun t => endWeight t * (l (k * t) - t)) =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [eventually_gt_nhds hu] with z hz using hoff l z hz.le
      rw [e.deriv_eq, deriv_const]
    by_cases hu : 3 / 8 < t
    · have : deriv g₀ t = 0 := hz l₀ t hu
      change -1 < deriv g₁ (1 - t) at h1
      linarith
    · have : deriv g₁ (1 - t) = 0 := hz l₁ (1 - t) (by linarith)
      change -1 < deriv g₀ t at h0
      linarith
  · have := hoff l₁ 1 (by norm_num)
    simp [g₀, g₁, h₀, this]
  · have := hoff l₀ 1 (by norm_num)
    simp [g₀, g₁, h₁, this]
  · have e0 := hoff l₁ (1 - τ) (by linarith [hτ.2])
    have e1 := hoff l₀ (1 - τ) (by linarith [hτ.2])
    simp only [g₀, g₁, sub_sub_cancel, e0, e1, endWeight_of_mem hτ]
    constructor <;> ring

end Skein.MarkedBridge
