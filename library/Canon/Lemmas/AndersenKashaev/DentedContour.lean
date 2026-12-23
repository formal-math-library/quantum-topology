import Canon.Lemmas.AndersenKashaev.Strip
import Canon.Lemmas.Analysis.DentedLine
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The quantum dilogarithm as an integral along the real line with a half-circle

On its strip Faddeev's quantum dilogarithm is the exponential of the integral of
`exp (-2izw) / (4 w sinh (bw) sinh (w/b))` along the real line in which the origin is bypassed by a
half-circle in the upper half-plane. The radius is any number less than the distance `π Re b`,
`π Re b⁻¹` of the real line from the other poles.

## Main results

* `AndersenKashaev.faddeevPhiC_eq_dentedLine`: for a complex parameter.
* `AndersenKashaev.faddeevPhi_eq_dentedLine`: for a positive parameter.
-/

open MeasureTheory Filter Topology Set
open scoped Real

noncomputable section

namespace AndersenKashaev

/-- The kernel is integrable on the positive half-line away from the origin. -/
theorem integrableOn_kernel_Ici {b z : ℂ} (hb : 0 < b.re) (hz : |z.im| < width b / 2) {r : ℝ}
    (hr : 0 < r) : IntegrableOn (fun t : ℝ => kernel b z t) (Ici r) := by
  obtain ⟨η, h0, hη⟩ := exists_between (sub_pos.2 hz)
  have hz' : |(z + η * Complex.I).im| < width b / 2 := by
    have := abs_add_le z.im η
    rw [abs_of_pos h0] at this
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    linarith
  obtain ⟨B, hB, hbd⟩ := exists_tendsto_bound_kernel hb hz' 0
  refine (ContinuousOn.locallyIntegrableOn (fun t ht => ?_)
    measurableSet_Ici).integrableOn_of_isBigO_atTop (g := fun t => Real.exp (-(2 * η) * t))
    (Asymptotics.IsBigO.of_bound 1 ?_)
    ⟨Ioi 0, Ioi_mem_atTop 0, exp_neg_integrableOn_Ioi 0 (by positivity)⟩
  · have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr.trans_le ht).ne'
    exact ((differentiableAt_kernel hb z ht0 (by simpa using mul_pos Real.pi_pos hb)
      (by simpa using mul_pos Real.pi_pos (inv_re_pos hb))).continuousAt.comp
      (f := fun t : ℝ => (t : ℂ)) Complex.continuous_ofReal.continuousAt).continuousWithinAt
  · filter_upwards [hbd, hB.eventually (eventually_le_nhds one_pos)] with t h h1
    have e : kernel b z t =
        Complex.exp ((-(2 * η) * t : ℝ) : ℂ) * kernel b (z + η * Complex.I) t := by
      rw [kernel, kernel, ← mul_div_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      linear_combination (2 * (η : ℂ) * t) * Complex.I_sq
    have h2 := (h 0 (by simp)).1.trans h1
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h2
    rw [e, norm_mul, ← Complex.ofReal_exp, Complex.norm_real, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) h2

/-- The kernel is integrable on the negative half-line away from the origin. -/
theorem integrableOn_kernel_Iic {b z : ℂ} (hb : 0 < b.re) (hz : |z.im| < width b / 2) {r : ℝ}
    (hr : 0 < r) : IntegrableOn (fun t : ℝ => kernel b z t) (Iic (-r)) := by
  have h := integrableOn_kernel_Ici hb (z := -z) (by simpa using hz) hr
  rw [← neg_neg r] at h
  refine h.comp_neg_Iic.neg.congr_fun (fun t _ => ?_) measurableSet_Iic
  simp [kernel, neg_div, div_neg]

/-- **The contour with a half-circle.** On the strip the quantum dilogarithm is the exponential of
the integral of the kernel along the real line, from `-∞` to `∞`, in which the origin is bypassed by
a half-circle in the upper half-plane. -/
theorem faddeevPhiC_eq_dentedLine {b z : ℂ} (hb : 0 < b.re) (hz : |z.im| < width b / 2) {r : ℝ}
    (hr : 0 < r) (h1 : r < π * b.re) (h2 : r < π * b⁻¹.re) :
    Complex.faddeevPhiC b z = Complex.exp ((∫ t : ℝ in Iic (-r), kernel b z t) +
      (∫ θ : ℝ in π..0, kernel b z (circleMap 0 r θ) * (circleMap 0 r θ * Complex.I)) +
      ∫ t : ℝ in Ioi r, kernel b z t) := by
  obtain ⟨c0, hc⟩ := isHeight_default hb
  have hc1 := hc.2
  rw [abs_of_pos c0] at hc1
  obtain ⟨B, hB, hbd⟩ := exists_tendsto_bound_kernel hb hz (b.re⁻¹ + b⁻¹.re⁻¹)⁻¹
  rw [faddeevPhiC_eq_exp_faddeevPhiLog hb hz, faddeevPhiLog_eq_logPhi, logPhi,
    Complex.integral_line_eq_dentedLine c0 (lt_min hc1.1 hc1.2) hr (lt_min h1 h2)
      (fun w hw h => differentiableAt_kernel hb z h (hw.trans_le (min_le_left _ _))
        (hw.trans_le (min_le_right _ _))) (integrable_kernel hb hc hz)
      (integrableOn_kernel_Iic hb hz hr)
      ((integrableOn_kernel_Ici hb hz hr).mono_set Ioi_subset_Ici_self) hB
      (hbd.mono fun R h y hy => h y (by rw [abs_of_nonneg hy.1]; exact hy.2))]

/-- The same contour for the quantum dilogarithm of a positive parameter. -/
theorem faddeevPhi_eq_dentedLine {b r : ℝ} (hb : 0 < b) {z : ℂ} (hz : |z.im| < (b + b⁻¹) / 2)
    (hr : 0 < r) (hrb : r < π * min b b⁻¹) :
    Complex.faddeevPhi b z = Complex.exp ((∫ t : ℝ in Iic (-r), StateIntegral.phiKernel b z t) +
      (∫ θ : ℝ in π..0,
        StateIntegral.phiKernel b z (circleMap 0 r θ) * (circleMap 0 r θ * Complex.I)) +
      ∫ t : ℝ in Ioi r, StateIntegral.phiKernel b z t) := by
  have hi : ((b : ℂ)⁻¹).re = b⁻¹ := by rw [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [← faddeevPhiC_ofReal hb]
  refine faddeevPhiC_eq_dentedLine (b := b) (by simpa using hb) ?_ hr
    (hrb.trans_le ?_) (hrb.trans_le ?_)
  · rwa [width, hi, Complex.ofReal_re]
  · rw [Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) Real.pi_pos.le
  · rw [hi]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) Real.pi_pos.le

end AndersenKashaev
