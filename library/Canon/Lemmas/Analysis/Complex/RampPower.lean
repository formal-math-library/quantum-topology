/-
Powers of the positive part of the real part, as functions on the plane.
-/
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Canon.Lemmas.Analysis.Complex.SliceParts

/-!
# Ramps of power type

For `0 < a` the function `(max (re z) 0) ^ a` has a locally integrable derivative along `1`, whose
power `p` is integrable near the imaginary axis exactly when `-1 < (a - 1) p`.

## Main results

* `PlaneSlice.integral_fderiv_one_smul_rampPow`: the derivative in the sense of distributions.
* `PlaneSlice.memLp_two_rampPowDeriv`: it is square integrable on compact sets for `1 / 2 < a`.
* `PlaneSlice.not_memLp_rampPowDeriv`: otherwise a power is not integrable on the unit square.
-/

open MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal

noncomputable section

namespace PlaneSlice

/-- The ramp of exponent `a` on the line. -/
def rampPow (a x : ℝ) : ℂ := ((max x 0 ^ a : ℝ) : ℂ)

/-- Its derivative off `0`. -/
def rampPowDeriv (a x : ℝ) : ℂ := if 0 < x then ((a * x ^ (a - 1) : ℝ) : ℂ) else 0

theorem continuous_rampPow {a : ℝ} (ha : 0 < a) : Continuous (rampPow a) :=
  Complex.continuous_ofReal.comp
    ((continuous_id.max continuous_const).rpow_const fun _ => Or.inr ha.le)

theorem hasDerivAt_rampPow {a x : ℝ} (ha : 0 < a) (hx : x ≠ 0) :
    HasDerivAt (rampPow a) (rampPowDeriv a x) x := by
  rcases lt_or_gt_of_ne hx with hx | hx
  · rw [rampPowDeriv, if_neg hx.not_gt]
    refine (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [rampPow, max_eq_right (le_of_lt (mem_Iio.1 hy)), Real.zero_rpow ha.ne']
  · rw [rampPowDeriv, if_pos hx]
    refine (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).ofReal_comp.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [rampPow, max_eq_left (le_of_lt (mem_Ioi.1 hy))]

theorem measurable_rampPowDeriv (a : ℝ) : Measurable (rampPowDeriv a) :=
  Measurable.ite measurableSet_Ioi
    (Complex.measurable_ofReal.comp ((measurable_id.pow_const _).const_mul a)) measurable_const

/-- The positive powers of the derivative that are integrable on bounded intervals. -/
theorem integrableOn_norm_rampPowDeriv_pow {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : n ≠ 0)
    (hna : -1 < (a - 1) * n) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun x => ‖rampPowDeriv a x‖ ^ n) (Icc (-R) R) := by
  rw [← Icc_union_Ioc_eq_Icc (neg_nonpos.2 hR) hR]
  refine IntegrableOn.union ((integrableOn_zero (ε' := ℝ)).congr_fun
    (fun x hx => by simp [rampPowDeriv, hx.2.not_gt, hn]) measurableSet_Icc) ?_
  have h : IntervalIntegrable (fun x : ℝ => x ^ ((a - 1) * n)) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' hna
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR] at h
  refine IntegrableOn.congr_fun (h.const_mul (a ^ n)) (fun x hx => ?_) measurableSet_Ioc
  rw [rampPowDeriv, if_pos hx.1, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos ha (Real.rpow_pos_of_pos hx.1 _)), mul_pow, Real.rpow_mul hx.1.le,
    Real.rpow_natCast]

theorem exists_Icc_of_isCompact {K : Set ℝ} (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ K ⊆ Icc (-R) R := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max R 0, le_max_right _ _, fun x hx => ?_⟩
  have := hR hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at this
  exact ⟨by linarith [this.1, le_max_left R 0], this.2.trans (le_max_left R 0)⟩

theorem locallyIntegrable_rampPowDeriv {a : ℝ} (ha : 0 < a) :
    LocallyIntegrable (rampPowDeriv a) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR, hKR⟩ := exists_Icc_of_isCompact hK
  have h := (integrableOn_norm_rampPowDeriv_pow ha one_ne_zero (by push_cast; linarith) hR).mono_set hKR
  simp only [pow_one] at h
  exact (integrable_norm_iff (measurable_rampPowDeriv a).aestronglyMeasurable).1 h

/-- Integration by parts along `1` for a ramp. -/
theorem integral_fderiv_one_smul_rampPow {a : ℝ} (ha : 0 < a) {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hs : HasCompactSupport w) :
    ∫ z, fderiv ℝ w z 1 • rampPow a z.re = -∫ z, w z • rampPowDeriv a z.re :=
  integral_fderiv_one_smul_comp_re hw hs (continuous_rampPow ha)
    (locallyIntegrable_rampPowDeriv ha) fun _ hx => hasDerivAt_rampPow ha hx

/-- For `1 / 2 < a` the derivative is square integrable on every compact set. -/
theorem memLp_two_rampPowDeriv {a : ℝ} (ha : 1 / 2 < a) {K : Set ℂ} (hK : IsCompact K) :
    MemLp (fun z : ℂ => rampPowDeriv a z.re) 2 (volume.restrict K) := by
  have hm : AEStronglyMeasurable (fun z : ℂ => rampPowDeriv a z.re) (volume.restrict K) :=
    (locallyIntegrable_comp_re (locallyIntegrable_rampPowDeriv
      (by linarith : (0 : ℝ) < a))).aestronglyMeasurable.restrict
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h1 : LocallyIntegrable (fun x => ((‖rampPowDeriv a x‖ ^ 2 : ℝ) : ℂ)) volume := by
    rw [locallyIntegrable_iff]
    intro A hA
    obtain ⟨R, hR, hAR⟩ := exists_Icc_of_isCompact hA
    exact ((integrableOn_norm_rampPowDeriv_pow (by linarith) two_ne_zero
      (by push_cast; linarith) hR).mono_set hAR).ofReal
  simpa [← Complex.ofReal_pow] using ((locallyIntegrable_comp_re h1).integrableOn_isCompact hK).re

/-- The square `[0, 1] × [0, 1]`. -/
def unitSquare : Set ℂ := Complex.equivRealProdCLM ⁻¹' (Icc 0 1 ×ˢ Icc 0 1)

theorem isCompact_unitSquare : IsCompact unitSquare :=
  Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.2 (isCompact_Icc.prod isCompact_Icc)

/-- The powers that are not integrable on the unit square. -/
theorem not_memLp_rampPowDeriv {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : n ≠ 0)
    (hna : (a - 1) * n ≤ -1) :
    ¬ MemLp (fun z : ℂ => rampPowDeriv a z.re) n (volume.restrict unitSquare) := by
  intro h
  have h2 : IntegrableOn (fun z : ℂ => ‖rampPowDeriv a z.re‖ ^ n)
      (Complex.measurableEquivRealProd ⁻¹' (Icc 0 1 ×ˢ Icc 0 1)) := h.integrable_norm_pow hn
  have h3 : Integrable (fun p : ℝ × ℝ => ‖rampPowDeriv a p.1‖ ^ n)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod ((volume : Measure ℝ).restrict (Icc 0 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.measurableEmbedding
      (f := fun p : ℝ × ℝ => ‖rampPowDeriv a p.1‖ ^ n) (s := Icc 0 1 ×ˢ Icc 0 1)).1 h2
  have h4 : IntegrableOn (fun x : ℝ => ‖rampPowDeriv a x‖ ^ n) (Ioo 0 1) := by
    refine IntegrableOn.mono_set ?_ Ioo_subset_Icc_self
    refine (Integrable.comp_fst_iff (f := fun x : ℝ => ‖rampPowDeriv a x‖ ^ n) ?_).1 h3
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc]
    norm_num
  have h5 : IntegrableOn (fun x : ℝ => x ^ ((a - 1) * n)) (Ioo 0 1) := by
    refine IntegrableOn.congr_fun (h4.const_mul ((a ^ n)⁻¹)) (fun x hx => ?_) measurableSet_Ioo
    rw [rampPowDeriv, if_pos hx.1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos ha (Real.rpow_pos_of_pos hx.1 _)), mul_pow, Real.rpow_mul hx.1.le,
      Real.rpow_natCast, inv_mul_cancel_left₀ (pow_ne_zero _ ha.ne')]
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).1 h5
  linarith

end PlaneSlice
