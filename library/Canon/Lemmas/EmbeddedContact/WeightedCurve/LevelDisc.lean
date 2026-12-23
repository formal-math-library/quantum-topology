/-
Integrals over the superlevel sets of functions on the plane.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.EmbeddedContact.ManyValued.Transfer
import Canon.Lemmas.Manifold.NormalisedField
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Superlevel sets as discs

Let `h` be a smooth function on the plane that tends to minus infinity, without critical points
where `h ≤ c`. Then the set where `h > c` is an open disc up to small sets: the plane is pushed to
the closure of this set along a gradient field. So if a density has whole integrals over all smooth
discs with boundary in the level `c`, then its integral over this set is an integer.

## Main result

* `EmbeddedContact.exists_int_eq_setIntegral`
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

/-- The profile of a push. -/
private theorem exists_profile : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ s ≤ 0, φ s = -s) ∧
    (∀ s, 1 ≤ s → φ s = 0) ∧ (∀ s, 0 ≤ s → -s ≤ φ s ∧ φ s ≤ 0) ∧ ∃ C, ∀ s, |deriv φ s| ≤ C := by
  let φ (s : ℝ) : ℝ := s * (Real.smoothTransition s - 1)
  have hφ : ContDiff ℝ ∞ φ := contDiff_id.mul (Real.smoothTransition.contDiff.sub contDiff_const)
  have h0 (s : ℝ) (hs : s ≤ 0) : φ s = -s := by
    simp [φ, Real.smoothTransition.zero_of_nonpos hs]
  have h1 (s : ℝ) (hs : 1 ≤ s) : φ s = 0 := by
    simp [φ, Real.smoothTransition.one_of_one_le hs]
  refine ⟨φ, hφ, h0, h1, fun s hs => ⟨?_, ?_⟩, ?_⟩
  · have := Real.smoothTransition.nonneg s
    simp only [φ]
    nlinarith
  · have := Real.smoothTransition.le_one s
    simp only [φ]
    nlinarith
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hφ.continuous_deriv (by simp)).continuousOn
    refine ⟨max C 1, fun s => ?_⟩
    rcases lt_or_ge s 0 with hs | hs
    · have h2 : φ =ᶠ[𝓝 s] fun s => -s := by
        filter_upwards [Iio_mem_nhds hs] with t ht using h0 t (le_of_lt ht)
      rw [h2.deriv_eq]
      simp
    · rcases le_or_gt s 1 with hs1 | hs1
      · exact (hC s ⟨hs, hs1⟩).trans (le_max_left _ _)
      · have h2 : φ =ᶠ[𝓝 s] fun _ => 0 := by
          filter_upwards [Ioi_mem_nhds hs1] with t ht using h1 t (le_of_lt ht)
        rw [h2.deriv_eq]
        simp

/-- **The integral over a superlevel set** without critical points outside is an integer, if this
holds for the integrals over all discs with the same boundary. -/
theorem exists_int_eq_setIntegral {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hinf : Tendsto h (cocompact ℂ) atBot) {c : ℝ} (hc : ∀ w, h w ≤ c → fderiv ℝ h w ≠ 0)
    {f : ℂ → ℝ} (hf : Continuous f)
    (H : ∀ A : ℂ → ℂ, ContDiff ℝ ∞ A → (∀ z, ‖z‖ = 1 → h (A z) = c) →
      ∃ m : ℤ, ∫ z in ball 0 1, (fderiv ℝ A z).det * f (A z) = m) :
    ∃ m : ℤ, ∫ w in {w | c < h w}, f w = m := by
  have hcomp (a : ℝ) : IsCompact {w | a ≤ h w} := by
    obtain ⟨t, ht, hta⟩ := mem_cocompact.1 (hinf.eventually (eventually_lt_atBot a))
    exact ht.of_isClosed_subset (isClosed_le continuous_const hh.continuous) fun w hw => by
      by_contra h1
      exact (show h w < a from hta h1).not_ge (show a ≤ h w from hw)
  have hd : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by simp)
  -- the points near the boundary are not critical
  obtain ⟨ε₀, hε₀, hreg⟩ : ∃ ε₀ > 0, ∀ w, h w < c + 2 * ε₀ → fderiv ℝ h w ≠ 0 := by
    have h1 : IsCompact ({w | c ≤ h w} ∩ {w | fderiv ℝ h w = 0}) :=
      (hcomp c).inter_right (isClosed_eq hd continuous_const)
    rcases ({w | c ≤ h w} ∩ {w | fderiv ℝ h w = 0}).eq_empty_or_nonempty with h2 | h2
    · refine ⟨1, one_pos, fun w _ hw => ?_⟩
      rcases le_total c (h w) with h3 | h3
      · exact (h2 ▸ ⟨h3, hw⟩ : w ∈ (∅ : Set ℂ))
      · exact hc w h3 hw
    · obtain ⟨w₀, hw₀, hmin⟩ := h1.exists_isMinOn h2 hh.continuous.continuousOn
      have h3 : c < h w₀ := lt_of_not_ge fun h3 => hc w₀ h3 hw₀.2
      refine ⟨(h w₀ - c) / 2, half_pos (sub_pos.2 h3), fun w hw hw0 => ?_⟩
      rcases le_total c (h w) with h4 | h4
      · have h5 : h w₀ ≤ h w := hmin ⟨h4, hw0⟩
        linarith
      · exact hc w h4 hw0
  obtain ⟨R, hR, hcR⟩ : ∃ R > 0, ∀ w, c ≤ h w → ‖w‖ < R := by
    obtain ⟨R, hR⟩ := (hcomp c).isBounded.subset_ball 0
    exact ⟨max R 1, by positivity, fun w hw =>
      (mem_ball_zero_iff.1 (hR hw)).trans_le (le_max_left _ _)⟩
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, ∀ w ∈ closedBall (0 : ℂ) R, m₀ ≤ h w := by
    obtain ⟨m₀, h1⟩ := (isCompact_closedBall (0 : ℂ) R).bddBelow_image hh.continuous.continuousOn
    exact ⟨m₀, fun w hw => h1 (mem_image_of_mem h hw)⟩
  -- a field that moves the levels
  let χ (s : ℝ) : ℝ :=
    Real.smoothTransition (2 - 2 * (s - c) / ε₀) * Real.smoothTransition (s - m₀ + 1)
  have hχ : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hχ0 (s : ℝ) : 0 ≤ χ s :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hχ1 (s : ℝ) : χ s ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  have hχI (s : ℝ) (hs : s ∈ Icc m₀ (c + ε₀ / 2)) : χ s = 1 := by
    simp only [χ]
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
    · linarith [hs.1]
    · have : 2 * (s - c) / ε₀ ≤ 1 := (div_le_one hε₀).2 (by linarith [hs.2])
      linarith
  have hχc (s : ℝ) (hs : c + ε₀ ≤ s) : χ s = 0 := by
    have : 2 ≤ 2 * (s - c) / ε₀ := (le_div_iff₀ hε₀).2 (by linarith)
    simp only [χ]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  have hχm (s : ℝ) (hs : s ≤ m₀ - 1) : χ s = 0 := by
    simp only [χ]
    rw [Real.smoothTransition.zero_of_nonpos (x := s - m₀ + 1) (by linarith), mul_zero]
  let g (w : ℂ) : ℂ := fderiv ℝ h w 1 + fderiv ℝ h w I * I
  let N (w : ℂ) : ℝ := fderiv ℝ h w 1 ^ 2 + fderiv ℝ h w I ^ 2
  let Y (w : ℂ) : ℂ := (χ (h w) / N w) • g w
  have hgN (w : ℂ) : fderiv ℝ h w (g w) = N w := by
    have h1 : g w = fderiv ℝ h w 1 • (1 : ℂ) + fderiv ℝ h w I • I := by
      simp [g]
    rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [N]
    ring
  have hN (w : ℂ) (hw : h w < c + 2 * ε₀) : N w ≠ 0 := fun h1 => by
    have h2 : fderiv ℝ h w 1 = 0 ∧ fderiv ℝ h w I = 0 := by
      constructor <;> nlinarith [sq_nonneg (fderiv ℝ h w 1), sq_nonneg (fderiv ℝ h w I)]
    refine hreg w hw (ContinuousLinearMap.ext fun v => ?_)
    have h3 : v = v.re • (1 : ℂ) + v.im • I := by simp
    rw [h3, map_add, map_smul, map_smul, h2.1, h2.2]
    simp
  have hd' : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (by simp)
  have hY : ContDiff ℝ ∞ Y := by
    refine contDiff_iff_contDiffAt.2 fun w => ?_
    have h2 (v : ℂ) : ContDiffAt ℝ ∞ (fun w => fderiv ℝ h w v) w :=
      hd'.contDiffAt.clm_apply contDiffAt_const
    rcases lt_or_ge (h w) (c + 2 * ε₀) with h1 | h1
    · exact (((hχ.comp hh).contDiffAt).div (((h2 1).pow 2).add ((h2 I).pow 2)) (hN w h1)).smul
        ((ofRealCLM.contDiff.contDiffAt.comp w (h2 1)).add
          ((ofRealCLM.contDiff.contDiffAt.comp w (h2 I)).mul contDiffAt_const))
    · refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hh.continuous.continuousAt.eventually (lt_mem_nhds
        (show c + ε₀ < h w by linarith))] with w hw
      simp [Y, hχc _ hw.le]
  have hYc : HasCompactSupport Y := by
    refine HasCompactSupport.intro (hcomp (m₀ - 1)) fun w hw => ?_
    have h1 : h w ≤ m₀ - 1 := (not_le.1 hw).le
    simp [Y, hχm _ h1]
  obtain ⟨Θ, hΘ, hΘ0, hΘd, -, -⟩ := SmoothFlow.exists_contDiff_flow hY hYc
  have hlevel (w : ℂ) (t : ℝ) (hw : h w ∈ Icc m₀ (c + ε₀ / 2))
      (ht : h w + t ∈ Icc m₀ (c + ε₀ / 2)) : h (Θ t w) = h w + t := by
    have h1 (t : ℝ) : HasDerivAt (fun t => h (Θ t w)) (χ (h (Θ t w))) t := by
      have h2 := ((hh.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (hΘd t w)
      refine h2.congr_deriv ?_
      simp only [Y]
      rw [map_smul, hgN, smul_eq_mul]
      rcases lt_or_ge (h (Θ t w)) (c + 2 * ε₀) with h3 | h3
      · rw [div_mul_cancel₀ _ (hN _ h3)]
      · rw [hχc _ (by linarith)]
        simp
    have h2 := Manifold.eq_add_of_hasDerivAt_comp (r := t) h1 hχ0 hχ1 hχI (by simpa [hΘ0] using hw)
      (by simpa [hΘ0] using ht)
    simpa [hΘ0] using h2
  obtain ⟨φ, hφ, hφ0, hφ1, hφs, Cφ, hCφ⟩ := exists_profile
  -- the discs
  let t (ε : ℝ) (w : ℂ) : ℝ := ε * φ ((h w - c) / ε)
  let A (ε : ℝ) (z : ℂ) : ℂ := Θ (t ε (R * z)) (R * z)
  have ht (ε : ℝ) : ContDiff ℝ ∞ (t ε) :=
    contDiff_const.mul (hφ.comp ((hh.sub contDiff_const).div_const _))
  have hRz : ContDiff ℝ ∞ fun z : ℂ => (R * z : ℂ) := contDiff_const.mul contDiff_id
  have hA (ε : ℝ) : ContDiff ℝ ∞ (A ε) := hΘ.comp (((ht ε).comp hRz).prodMk hRz)
  have ht0 (ε : ℝ) (hε : 0 < ε) (w : ℂ) (hw : h w ≤ c) : h w + t ε w = c := by
    simp only [t]
    rw [hφ0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)]
    field_simp
    ring
  have ht1 (ε : ℝ) (hε : 0 < ε) (w : ℂ) (hw : c ≤ h w) : h w + t ε w ∈ Icc c (h w) := by
    have h1 := hφs ((h w - c) / ε) (div_nonneg (by linarith) hε.le)
    simp only [t]
    constructor
    · have h2 := mul_le_mul_of_nonneg_left h1.1 hε.le
      rw [mul_neg, mul_div_cancel₀ _ hε.ne'] at h2
      linarith
    · linarith [mul_nonpos_of_nonneg_of_nonpos hε.le h1.2]
  have ht2 (ε : ℝ) (hε : 0 < ε) (w : ℂ) (hw : c + ε ≤ h w) : t ε w = 0 := by
    simp only [t]
    rw [hφ1 _ ((le_div_iff₀ hε).2 (by linarith)), mul_zero]
  have hmc : m₀ < c := by
    have h1 : ‖(R : ℂ)‖ = R := by simp [hR.le]
    exact (hm₀ R (mem_closedBall_zero_iff.2 h1.le)).trans_lt
      (lt_of_not_ge fun h2 => (hcR _ h2).ne h1)
  have hlA (ε : ℝ) (hε : 0 < ε) (w : ℂ) (hw : w ∈ closedBall 0 R) (hwc : h w ≤ c + ε₀ / 2) :
      h (Θ (t ε w) w) = h w + t ε w := by
    refine hlevel w _ ⟨hm₀ w hw, hwc⟩ ?_
    rcases le_total (h w) c with h1 | h1
    · rw [ht0 ε hε w h1]
      exact ⟨hmc.le, by linarith⟩
    · have h2 := ht1 ε hε w h1
      exact ⟨hmc.le.trans h2.1, h2.2.trans hwc⟩
  have hAz (ε : ℝ) (hε : 0 < ε) :
      ∃ m : ℤ, ∫ z in ball 0 1, (fderiv ℝ (A ε) z).det * f (A ε z) = m := by
    refine H _ (hA ε) fun z hz => ?_
    have h1 : ‖(R * z : ℂ)‖ = R := by simp [hz, hR.le]
    have h2 : h (R * z) < c := lt_of_not_ge fun h2 => (hcR _ h2).ne h1
    exact (hlA ε hε _ (mem_closedBall_zero_iff.2 h1.le) (by linarith)).trans (ht0 ε hε _ h2.le)
  -- the derivatives are bounded
  obtain ⟨M, hM⟩ : ∃ M, ∀ w ∈ closedBall (0 : ℂ) R, h w ≤ M := by
    obtain ⟨M, h1⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hh.continuous.continuousOn
    exact ⟨M, fun w hw => h1 (mem_image_of_mem h hw)⟩
  have hK : IsCompact (Icc (c - M) (c - m₀) ×ˢ closedBall (0 : ℂ) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have htK (ε : ℝ) (hε : 0 < ε) (w : ℂ) (hw : w ∈ closedBall 0 R) :
      (t ε w, w) ∈ Icc (c - M) (c - m₀) ×ˢ closedBall (0 : ℂ) R := by
    have h1 := hM w hw
    have h2 := hm₀ w hw
    refine ⟨?_, hw⟩
    rcases le_total (h w) c with h3 | h3
    · have h4 := ht0 ε hε w h3
      exact ⟨by linarith, by linarith⟩
    · have h4 := ht1 ε hε w h3
      exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  let Θ' (p : ℝ × ℂ) : ℂ := Θ p.1 p.2
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn
    (f := fun p => fderiv ℝ Θ' p) (hΘ.continuous_fderiv (by simp)).continuousOn
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn
    (f := fun p => f (Θ' p)) (hf.comp hΘ.continuous).continuousOn
  obtain ⟨C₃, hC₃⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hd.continuousOn
  have hdA (ε : ℝ) (hε : 0 < ε) (z : ℂ) : HasFDerivAt (A ε) ((fderiv ℝ Θ' (t ε (R * z), R * z)).comp
      ((deriv φ ((h (R * z) - c) / ε) • (fderiv ℝ h (R * z)).comp (R • .id ℝ ℂ)).prod
        (R • .id ℝ ℂ))) z := by
    have h1 : HasFDerivAt (fun z : ℂ => (R * z : ℂ)) (R • .id ℝ ℂ) z :=
      ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul R).congr_of_eventuallyEq (.of_forall fun z => by simp)
    have h2 : HasFDerivAt (t ε) (deriv φ ((h (R * z) - c) / ε) • fderiv ℝ h (R * z)) (R * z) := by
      have h3 := ((hh.differentiable (by simp) (R * z)).hasFDerivAt.sub_const c).const_smul ε⁻¹
      have h4 : HasFDerivAt (fun w => φ (ε⁻¹ • (h w - c)))
        (deriv φ (ε⁻¹ • (h (R * z) - c)) • ε⁻¹ • fderiv ℝ h (R * z)) (R * z) :=
        (hφ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt (R * z : ℂ) h3
      refine ((h4.const_smul ε).congr_of_eventuallyEq (.of_forall fun w => ?_)).congr_fderiv ?_
      · simp [t, div_eq_inv_mul]
      · rw [smul_comm (deriv φ _), smul_smul, mul_inv_cancel₀ hε.ne', one_smul, smul_eq_mul,
          div_eq_inv_mul]
    exact (hΘ.differentiable (by simp) _).hasFDerivAt.comp z ((h2.comp z h1).prodMk h1)
  have hRb (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : (R * z : ℂ) ∈ closedBall (0 : ℂ) R := by
    rw [mem_ball_zero_iff] at hz
    rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hR.le]
    nlinarith
  have hbound (ε : ℝ) (hε : 0 < ε) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      ‖(fderiv ℝ (A ε) z).det * f (A ε z)‖ ≤ 2 * (C₁ * (Cφ * C₃ * R + R)) ^ 2 * C₂ := by
    have h1 := htK ε hε _ (hRb z hz)
    have h2 : ‖fderiv ℝ (A ε) z‖ ≤ C₁ * (Cφ * C₃ * R + R) := by
      have hR1 : ‖R • ContinuousLinearMap.id ℝ ℂ‖ ≤ R := by
        rw [norm_smul, Real.norm_of_nonneg hR.le]
        exact mul_le_of_le_one_right hR.le ContinuousLinearMap.norm_id_le
      have h5 : ‖fderiv ℝ h (R * z)‖ ≤ C₃ := hC₃ _ (hRb z hz)
      have h6 := hCφ ((h (R * z) - c) / ε)
      have h7 : 0 ≤ Cφ := (abs_nonneg _).trans h6
      have h8 : 0 ≤ C₃ := (norm_nonneg _).trans h5
      rw [(hdA ε hε z).fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hC₁ _ h1) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hC₁ _ h1)))
      rw [ContinuousLinearMap.opNorm_prod]
      refine max_le ?_ (hR1.trans (le_add_of_nonneg_left (by positivity)))
      rw [norm_smul, mul_assoc]
      refine (mul_le_mul h6 ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul h5 hR1 (norm_nonneg _) h8)) (norm_nonneg _) h7).trans
          (le_add_of_nonneg_right hR.le)
    have h3 := (fderiv ℝ (A ε) z).le_of_opNorm_le h2 1
    have h4 := (fderiv ℝ (A ε) z).le_of_opNorm_le h2 I
    rw [norm_mul]
    refine mul_le_mul ?_ (hC₂ _ h1) (norm_nonneg _) (by positivity)
    rw [norm_one, mul_one] at h3
    rw [norm_I, mul_one] at h4
    rw [det_eq_re_im, Real.norm_eq_abs]
    have h5 := (abs_re_le_norm (fderiv ℝ (A ε) z 1)).trans h3
    have h6 := (abs_im_le_norm (fderiv ℝ (A ε) z 1)).trans h3
    have h7 := (abs_re_le_norm (fderiv ℝ (A ε) z I)).trans h4
    have h8 := (abs_im_le_norm (fderiv ℝ (A ε) z I)).trans h4
    have h9 := (norm_nonneg _).trans h2
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul h5 h8 (abs_nonneg _) h9
    have := mul_le_mul h7 h6 (abs_nonneg _) h9
    linarith
  have hlim (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      Tendsto (fun ε => (fderiv ℝ (A ε) z).det * f (A ε z)) (𝓝[>] 0)
        (𝓝 (R ^ 2 * {w | c < h w}.indicator f (R * z))) := by
    have hcont : Continuous fun z : ℂ => h (R * z) := hh.continuous.comp hRz.continuous
    rcases lt_or_ge c (h (R * z)) with h1 | h1
    · rw [indicator_of_mem (show _ ∈ {w | c < h w} from h1)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show 0 < h (R * z) - c by linarith)] with ε hε
      have h2 : A ε =ᶠ[𝓝 z] fun z => R * z := by
        filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds
          (show c + ε < h (R * z) by linarith [hε.2]))] with z hz
        simp only [A]
        rw [ht2 ε hε.1 _ hz.le, hΘ0]
      have h3 : HasFDerivAt (fun z : ℂ => (R * z : ℂ)) (R • .id ℝ ℂ) z :=
        ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul R).congr_of_eventuallyEq
          (.of_forall fun z => by simp)
      rw [h2.fderiv_eq, h2.eq_of_nhds, h3.fderiv, det_eq_re_im]
      simp [sq]
    · rw [indicator_of_notMem (show _ ∉ {w | c < h w} from h1.not_gt), mul_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε : 0 < ε := hε
      have h2 : h (A ε z) = c := (hlA ε hε _ (hRb z hz) (by linarith)).trans (ht0 ε hε _ h1)
      have h3 : IsLocalMin (fun z => h (A ε z)) z := by
        filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds
          (show h (R * z) < c + ε₀ / 2 by linarith)), isOpen_ball.mem_nhds hz] with x hx hx1
        rw [h2, hlA ε hε _ (hRb x hx1) hx.le]
        rcases le_total (h (R * x)) c with h4 | h4
        · exact (ht0 ε hε _ h4).ge
        · exact (ht1 ε hε _ h4).1
      have h4 := h3.fderiv_eq_zero
      have h5 : fderiv ℝ (fun z => h (A ε z)) z = (fderiv ℝ h (A ε z)).comp (fderiv ℝ (A ε) z) :=
        fderiv_comp z (hh.differentiable (by simp) _) ((hA ε).differentiable (by simp) _)
      have h6 : (fderiv ℝ (A ε) z).det = 0 := by
        by_contra h6
        refine hc _ h2.le (ContinuousLinearMap.ext fun v => ?_)
        have h7 := congrArg (fun L : ℂ →L[ℝ] ℝ => L (adjugate (fderiv ℝ (A ε) z) v))
          (h5.symm.trans h4)
        simp only [ContinuousLinearMap.comp_apply, apply_adjugate, zero_apply] at h7
        rw [← real_smul, map_smul, smul_eq_mul] at h7
        simpa [h6] using h7
      rw [h6, zero_mul]
  have hmain := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (ball 0 1))
    (l := 𝓝[>] (0 : ℝ)) (F := fun ε z => (fderiv ℝ (A ε) z).det * f (A ε z))
    (fun _ => 2 * (C₁ * (Cφ * C₃ * R + R)) ^ 2 * C₂) (.of_forall fun ε => ?_) ?_ ?_
    ((ae_restrict_iff' measurableSet_ball).2 (.of_forall hlim))
  · have h1 : ∫ z in ball (0 : ℂ) 1, R ^ 2 * {w | c < h w}.indicator f (R * z) =
        ∫ w in {w | c < h w}, f w := by
      have h2 := Measure.setIntegral_comp_smul_of_pos volume ({w | c < h w}.indicator f)
        (ball (0 : ℂ) 1) hR
      have h3 : MeasurableSet {w | c < h w} :=
        (isOpen_lt continuous_const hh.continuous).measurableSet
      have h4 : {w | c < h w} ∩ ball 0 R = {w | c < h w} :=
        inter_eq_left.2 fun w (hw : c < h w) => mem_ball_zero_iff.2 (hcR w hw.le)
      simp only [real_smul] at h2
      rw [integral_const_mul, h2, smul_unitBall_of_pos hR, finrank_real_complex, smul_eq_mul,
        mul_inv_cancel_left₀ (by positivity), integral_indicator h3, Measure.restrict_restrict h3,
        h4]
    rw [h1] at hmain
    obtain ⟨m, hm⟩ := Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto hmain (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      obtain ⟨m, hm⟩ := hAz ε hε
      exact ⟨m, hm.symm⟩)
    exact ⟨m, hm.symm⟩
  · exact (((ContinuousLinearMap.continuous_det.comp ((hA ε).continuous_fderiv (by simp))).mul
      (hf.comp (hA ε).continuous))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (ae_restrict_iff' measurableSet_ball).2 (.of_forall (hbound ε hε))
  · exact integrableOn_const measure_ball_lt_top.ne

end EmbeddedContact
