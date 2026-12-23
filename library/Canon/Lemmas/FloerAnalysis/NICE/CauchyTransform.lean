/-
Solutions of the inhomogeneous Cauchy-Riemann equation on the plane and on the half plane.
-/
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Cauchy transform of a test function

For a smooth function `φ` of compact support on the plane the convolution of `φ` with the kernel
`1 / (2 π u)` solves `∂M/∂x + i ∂M/∂y = φ` and decays at least as fast as `1 / |w|`.  If `φ` lives
in the open upper half plane, adding the reflection `w ↦ conj (M (conj w))` gives a solution on
the half plane with real values on the real line.  These explicit solutions are the preimages of
test functions under the linearised Cauchy-Riemann operators of the index one discs in a nice
diagram.

## Main results

* `FloerAnalysis.exists_dbar_eq`: the equation on the plane.
* `FloerAnalysis.exists_dbar_eq_real`: the equation on the half plane with real boundary values.
-/

open Complex MeasureTheory Set Filter Topology
open scoped Real ContDiff ComplexConjugate Convolution

namespace FloerAnalysis

variable {φ : ℂ → ℂ}

/-- The kernel `1 / u` is locally integrable on the plane. -/
theorem locallyIntegrable_inv : LocallyIntegrable (fun u : ℂ => u⁻¹) volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp [Complex.finrank_real_complex])
    (by simp [Complex.finrank_real_complex]) ?_ ?_
  · exact .of_forall fun u => by rw [norm_inv, one_mul, Real.rpow_neg_one]
  · exact measurable_inv.aestronglyMeasurable

/-- In polar coordinates about a point, the integral of the radial derivative of a test function
along all rays is `-2π` times its value at the point, and that of its angular derivative is
zero. -/
theorem integral_inv_mul_dbar (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (w : ℂ) :
    ∫ u, u⁻¹ * (fderiv ℝ φ (w - u) 1 + I * fderiv ℝ φ (w - u) I) = 2 * π * φ w := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  -- the unit vector and its quarter turn
  set e : ℝ → ℂ := fun a => Real.cos a + Real.sin a * I with hedef
  set e' : ℝ → ℂ := fun a => -(Real.sin a : ℂ) + Real.cos a * I with he'def
  set A : ℝ × ℝ → ℂ := fun p => fderiv ℝ φ (w - p.1 * e p.2) (e p.2) with hAdef
  set B : ℝ × ℝ → ℂ := fun p => fderiv ℝ φ (w - p.1 * e p.2) (e' p.2) with hBdef
  have hne : ∀ a, e a * conj (e a) = 1 := fun a => by
    apply Complex.ext <;> simp [hedef, -ofReal_cos, -ofReal_sin]
    · nlinarith [Real.sin_sq_add_cos_sq a]
    · ring
  have key : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      p.1 • ((Complex.polarCoord.symm p)⁻¹ *
          (fderiv ℝ φ (w - Complex.polarCoord.symm p) 1 +
            I * fderiv ℝ φ (w - Complex.polarCoord.symm p) I)) = A p + I * B p := by
    intro p hp
    have hr : (p.1 : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hp.1)
    have he0 : e p.2 ≠ 0 := left_ne_zero_of_mul (by rw [hne]; exact one_ne_zero)
    have hpt : Complex.polarCoord.symm p = p.1 * e p.2 := Complex.polarCoord_symm_apply p
    rw [hpt, real_smul]
    simp only [hAdef, hBdef]
    set L := fderiv ℝ φ (w - p.1 * e p.2)
    have h1 : L (e p.2) = (Real.cos p.2 : ℂ) * L 1 + (Real.sin p.2 : ℂ) * L I := by
      have : e p.2 = Real.cos p.2 • (1 : ℂ) + Real.sin p.2 • I := by simp [hedef, real_smul]
      rw [this, map_add, map_smul, map_smul, real_smul, real_smul]
    have h2 : L (e' p.2) = -(Real.sin p.2 : ℂ) * L 1 + (Real.cos p.2 : ℂ) * L I := by
      have : e' p.2 = (-Real.sin p.2) • (1 : ℂ) + Real.cos p.2 • I := by
        simp [he'def, real_smul]
      rw [this, map_add, map_smul, map_smul, real_smul, real_smul, ofReal_neg]
    rw [h1, h2, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hr, one_mul,
      inv_eq_of_mul_eq_one_right (hne p.2)]
    simp only [hedef, map_add, map_mul, conj_ofReal, conj_I]
    linear_combination (-(Real.sin p.2 : ℂ) * L I) * I_mul_I
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) key]
  have hce : Continuous e := by
    rw [hedef]
    fun_prop
  have hce' : Continuous e' := by
    rw [he'def]
    fun_prop
  have hfd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hcA : Continuous A := by
    rw [hAdef]
    fun_prop
  have hcB : Continuous B := by
    rw [hBdef]
    fun_prop
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hzero : ∀ (r a : ℝ), ‖w‖ + R < r →
      φ (w - r * e a) = 0 ∧ fderiv ℝ φ (w - r * e a) = 0 := by
    intro r a hr
    have hout : w - r * e a ∉ tsupport φ := by
      intro hmem
      have h1 := mem_closedBall_zero_iff.1 (hR hmem)
      have h2 : ‖e a‖ = 1 := by
        have := congrArg (‖·‖) (hne a)
        simp only [norm_mul, norm_conj, norm_one] at this
        nlinarith [norm_nonneg (e a)]
      have h3 := norm_sub_norm_le ((r : ℂ) * e a) w
      rw [norm_mul, h2, mul_one, norm_real, Real.norm_eq_abs, norm_sub_rev] at h3
      linarith [le_abs_self r]
    exact ⟨image_eq_zero_of_notMem_tsupport hout, fderiv_of_notMem_tsupport ℝ hout⟩
  have hint : ∀ F : ℝ × ℝ → ℂ, Continuous F → (∀ r a, ‖w‖ + R < r → F (r, a) = 0) →
      IntegrableOn F (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) (volume.prod volume) := by
    intro F hF hF0
    refine (IntegrableOn.union
      (hF.continuousOn.integrableOn_compact
        ((isCompact_Icc (a := (0 : ℝ)) (b := ‖w‖ + R)).prod (isCompact_Icc (a := -π) (b := π))))
      ((integrableOn_zero (s := Ioi (‖w‖ + R) ×ˢ Icc (-π) π)).congr_fun ?_
        (measurableSet_Ioi.prod measurableSet_Icc))).mono_set ?_
    · exact fun p hp => (hF0 p.1 p.2 hp.1).symm
    · rintro ⟨r, a⟩ ⟨hr, ha⟩
      rcases le_or_gt r (‖w‖ + R) with h | h
      · exact Or.inl ⟨⟨le_of_lt hr, h⟩, Ioo_subset_Icc_self ha⟩
      · exact Or.inr ⟨h, Ioo_subset_Icc_self ha⟩
  have hA0 : ∀ r a, ‖w‖ + R < r → A (r, a) = 0 := fun r a h => by simp [hAdef, (hzero r a h).2]
  have hB0 : ∀ r a, ‖w‖ + R < r → B (r, a) = 0 := fun r a h => by simp [hBdef, (hzero r a h).2]
  have hiA := hint A hcA hA0
  have hiB : IntegrableOn (fun p => I * B p) (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) (volume.prod volume) :=
    (hint B hcB hB0).const_mul I
  rw [Measure.volume_eq_prod, integral_add hiA hiB, ← Measure.prod_restrict,
    integral_prod_symm _ (by rwa [IntegrableOn, ← Measure.prod_restrict] at hiA),
    integral_prod _ (by rwa [IntegrableOn, ← Measure.prod_restrict] at hiB)]
  have hd : ∀ x, HasFDerivAt φ (fderiv ℝ φ x) x := fun x =>
    (hφ.differentiable one_ne_zero x).hasFDerivAt
  -- along a ray
  have hray : ∀ a : ℝ, ∫ r in Ioi (0 : ℝ), A (r, a) = φ w := by
    intro a
    have hder : ∀ r : ℝ, HasDerivAt (fun r : ℝ => -φ (w - r * e a)) (A (r, a)) r := by
      intro r
      have h1 : HasDerivAt (fun r : ℝ => w - r * e a) (-(e a)) r := by
        simpa using ((hasDerivAt_id r).ofReal_comp.mul_const (e a)).const_sub w
      have h2 := ((hd _).comp_hasDerivAt r h1).neg
      rw [map_neg, neg_neg] at h2
      exact h2
    have hlim : Tendsto (fun r : ℝ => -φ (w - r * e a)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' <| (eventually_gt_atTop (‖w‖ + R)).mono fun r hr => by
        simp [(hzero r a hr).1]
    have hi : IntegrableOn (fun r => A (r, a)) (Ioi (0 : ℝ)) := by
      have hsub : Ioi (0 : ℝ) ⊆ Icc 0 (‖w‖ + R) ∪ Ioi (‖w‖ + R) := fun r hr => by
        rcases le_or_gt r (‖w‖ + R) with h | h
        · exact Or.inl ⟨le_of_lt hr, h⟩
        · exact Or.inr h
      refine (IntegrableOn.union ((hcA.comp (continuous_id.prodMk continuous_const)).continuousOn
        |>.integrableOn_compact isCompact_Icc)
        (integrableOn_zero.congr_fun (fun r hr => (hA0 r a hr).symm) measurableSet_Ioi)).mono_set
        hsub
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hder r) hi hlim]
    simp
  -- around a circle
  have hcircle : ∀ r ∈ Ioi (0 : ℝ), ∫ a in Ioo (-π) π, I * B (r, a) = 0 := by
    intro r hr
    have hder : ∀ a : ℝ, HasDerivAt (fun a : ℝ => φ (w - r * e a)) (-(r : ℝ) • B (r, a)) a := by
      intro a
      have h0 : HasDerivAt e (e' a) a := by
        simpa [hedef, he'def] using
          (Real.hasDerivAt_cos a).ofReal_comp.fun_add
            ((Real.hasDerivAt_sin a).ofReal_comp.mul_const I)
      have h1 : HasDerivAt (fun a : ℝ => w - r * e a) ((-r) • e' a) a := by
        simpa [real_smul] using (h0.const_mul (r : ℂ)).const_sub w
      have h2 := (hd _).comp_hasDerivAt a h1
      rwa [map_smul] at h2
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := π)
      (fun a _ => hder a)
      (((hcB.comp (continuous_const.prodMk continuous_id)).const_smul (-r)).intervalIntegrable _ _)
    have h4 : e π = e (-π) := by simp [hedef]
    rw [h4, sub_self, intervalIntegral.integral_smul, smul_eq_zero] at h3
    have h5 : ∫ a in (-π)..π, B (r, a) = 0 := h3.resolve_left (neg_ne_zero.2 (ne_of_gt hr))
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), h5, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hcircle,
    setIntegral_congr_fun measurableSet_Ioo fun a _ => hray a]
  simp [Real.pi_pos.le, real_smul]
  left
  ring

/-- For a smooth function of compact support the equation `∂M/∂x + i ∂M/∂y = φ` has a smooth
solution on the plane that decays at least as fast as `1 / |w|`. -/
theorem exists_dbar_eq (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ M : ℂ → ℂ, ContDiff ℝ ∞ M ∧ (∀ w, fderiv ℝ M w 1 + I * fderiv ℝ M w I = φ w) ∧
      ∃ C : ℝ, ∀ w, ‖M w‖ * (1 + ‖w‖) ≤ C := by
  set L := ContinuousLinearMap.mul ℝ ℂ with hLdef
  set T : ℂ → ℂ := (fun u : ℂ => u⁻¹) ⋆[L, volume] φ with hTdef
  have hTs : ContDiff ℝ ∞ T := hc.contDiff_convolution_right L locallyIntegrable_inv hφ
  have hfc : HasCompactSupport (fderiv ℝ φ) := hc.fderiv ℝ
  have hint : ∀ w, Integrable (fun u : ℂ => L.precompR ℂ u⁻¹ (fderiv ℝ φ (w - u))) := fun w =>
    (hfc.convolutionExists_right (L.precompR ℂ) locallyIntegrable_inv
      (hφ.continuous_fderiv (by simp)) w)
  have hTd : ∀ w v, fderiv ℝ T w v = ∫ u, u⁻¹ * fderiv ℝ φ (w - u) v := by
    intro w v
    rw [(hc.hasFDerivAt_convolution_right L locallyIntegrable_inv (hφ.of_le (by simp)) w).fderiv,
      convolution_def, ContinuousLinearMap.integral_apply (hint w)]
    rfl
  have hTeq : ∀ w, fderiv ℝ T w 1 + I * fderiv ℝ T w I = 2 * π * φ w := by
    intro w
    have hi : ∀ v, Integrable fun u : ℂ => u⁻¹ * fderiv ℝ φ (w - u) v := fun v =>
      (ContinuousLinearMap.apply ℝ ℂ v).integrable_comp (hint w)
    rw [hTd, hTd, ← integral_const_mul, ← integral_add (hi 1) ((hi I).const_mul I),
      ← integral_inv_mul_dbar (hφ.of_le (by simp)) hc w]
    exact integral_congr_ae (.of_forall fun u => by ring)
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
    exact ⟨max R 1, by simp, hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, ∀ w ∈ Metric.closedBall (0 : ℂ) (2 * R), ‖T w‖ ≤ Q :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn hTs.continuous.continuousOn
  set N : ℝ := ∫ u, ‖φ u‖ with hNdef
  have hN : 0 ≤ N := integral_nonneg fun u => norm_nonneg _
  have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  have hdecay : ∀ w, 2 * R ≤ ‖w‖ → ‖T w‖ ≤ 2 / ‖w‖ * N := by
    intro w hw
    have hw0 : 0 < ‖w‖ := by linarith
    rw [hTdef, convolution_def, hNdef, ← integral_sub_left_eq_self (fun u => ‖φ u‖) volume w,
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hφi.comp_sub_left w).norm.const_mul _)
      (.of_forall fun u => ?_)
    rw [hLdef, ContinuousLinearMap.mul_apply', norm_mul, norm_inv]
    by_cases hu : w - u ∈ tsupport φ
    · have h1 := mem_closedBall_zero_iff.1 (hR hu)
      have h2 : ‖w‖ / 2 ≤ ‖u‖ := by linarith [norm_sub_norm_le w u]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [← inv_div]
      exact inv_anti₀ (by linarith) h2
    · simp [image_eq_zero_of_notMem_tsupport hu]
  refine ⟨fun w => (2 * π : ℂ)⁻¹ * T w, contDiff_const.mul hTs, fun w => ?_,
    ‖(2 * π : ℂ)⁻¹‖ * (max Q 0 * (1 + 2 * R) + 2 * N * (1 / (2 * R) + 1)), fun w => ?_⟩
  · have hd := (hTs.differentiable (by simp) w).hasFDerivAt.const_mul ((2 * π : ℂ)⁻¹)
    rw [hd.fderiv]
    have : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    simp only [smul_apply, smul_eq_mul]
    rw [mul_left_comm I, ← mul_add, hTeq, inv_mul_cancel_left₀ this]
  · rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hQ0 : 0 ≤ max Q 0 * (1 + 2 * R) := by positivity
    have hN0 : 0 ≤ 2 * N * (1 / (2 * R) + 1) := by positivity
    rcases le_or_gt (2 * R) ‖w‖ with h | h
    · have hw0 : 0 < ‖w‖ := by linarith
      have h1 : 1 / ‖w‖ ≤ 1 / (2 * R) := one_div_le_one_div_of_le (by linarith) h
      have h2 : ‖T w‖ * (1 + ‖w‖) ≤ 2 * N * (1 / ‖w‖ + 1) := by
        refine (mul_le_mul_of_nonneg_right (hdecay w h) (by positivity)).trans (le_of_eq ?_)
        field_simp
      nlinarith
    · have h1 : ‖T w‖ ≤ max Q 0 :=
        (hQ w (mem_closedBall_zero_iff.2 h.le)).trans (le_max_left _ _)
      have h2 : ‖T w‖ * (1 + ‖w‖) ≤ max Q 0 * (1 + 2 * R) :=
        mul_le_mul h1 (by linarith) (by positivity) (le_max_right _ _)
      linarith

/-- For a smooth function of compact support in the open upper half plane the equation
`∂M/∂x + i ∂M/∂y = φ` has, on the closed half plane, a smooth solution that is real on the real
line and decays at least as fast as `1 / |w|`. -/
theorem exists_dbar_eq_real (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ {w | 0 < w.im}) :
    ∃ M : ℂ → ℂ, ContDiff ℝ ∞ M ∧
      (∀ w : ℂ, 0 ≤ w.im → fderiv ℝ M w 1 + I * fderiv ℝ M w I = φ w) ∧
      (∀ w : ℂ, w.im = 0 → (M w).im = 0) ∧ ∃ C : ℝ, ∀ w, ‖M w‖ * (1 + ‖w‖) ≤ C := by
  obtain ⟨M, hM, heq, C, hC⟩ := exists_dbar_eq hφ hc
  set c : ℂ →L[ℝ] ℂ := conjCLE.toContinuousLinearMap with hcdef
  have hc' : ∀ z, c z = conj z := fun z => rfl
  refine ⟨fun w => M w + c (M (c w)), hM.add (c.contDiff.comp (hM.comp c.contDiff)),
    fun w hw => ?_, fun w hw => ?_, C + C, fun w => ?_⟩
  · have h1 := (hM.differentiable (by simp) w).hasFDerivAt
    have h2 := (hM.differentiable (by simp) (c w)).hasFDerivAt
    have h3 : HasFDerivAt (fun w => c (M (c w))) (c.comp ((fderiv ℝ M (c w)).comp c)) w :=
      c.hasFDerivAt.comp w (h2.comp w c.hasFDerivAt)
    rw [(h1.fun_add h3).fderiv]
    have h0 : φ (c w) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
      have : (0 : ℝ) < (c w).im := hs hmem
      rw [hc', conj_im] at this
      linarith
    simp only [add_apply, ContinuousLinearMap.comp_apply]
    rw [show c (1 : ℂ) = 1 by simp [hc'], show c I = -I by simp [hc'], map_neg]
    simp only [hc'] at h0 ⊢
    have e := congrArg (starRingEnd ℂ) ((heq (conj w)).trans h0)
    simp only [map_add, map_mul, map_zero, conj_I, map_neg] at e ⊢
    linear_combination heq w + e
  · have : c w = w := by rw [hc', conj_eq_iff_im.2 hw]
    simp only [this, hc', add_im, conj_im]
    ring
  · have h1 := hC w
    have h2 := hC (c w)
    rw [hc', norm_conj] at h2
    have h3 : ‖M w + c (M (c w))‖ ≤ ‖M w‖ + ‖M (c w)‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [hc' (M (c w)), norm_conj]
    simp only [hc'] at h3 ⊢
    nlinarith [norm_nonneg w]

end FloerAnalysis
