/-
A change of the parameter of a circle which moves a quarter turn to a given point.
-/
import Canon.Bridge.Proofs.Manifold.TubeDisc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Two marks moved to the top and the bottom of a circle

The projective change of the parameter of a circle carries the quarter turns to any two given
parameters less than a period apart, and extends radially to the disc.

## Main results

* `Skein.MarkedBridge.exists_markShift`
-/

noncomputable section

open Set Real Canon.Smoothing
open scoped ContDiff Topology

namespace Skein.MarkedBridge

/-- **Two marks.**  A smooth change of parameter with positive speed, equivariant for periods,
takes `-1/4` to `a` and `1/4` to `b`; radially it is a continuous map of the disc. -/
theorem exists_markShift {a b : ℝ} (hab : a < b) (hba : b < a + 1) :
    ∃ (φ : ℝ → ℝ) (Φ : ℂ → ℂ), ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 1) = φ t + 1) ∧ φ (-1 / 4) = a ∧ φ (1 / 4) = b ∧ Continuous Φ ∧
      (∀ z, ‖Φ z‖ = ‖z‖) ∧ ∀ r : ℝ, 0 ≤ r → ∀ t, Φ (r • turnPoint t) = r • turnPoint (φ t) := by
  set L : ℝ := π * (1 / 2 - (b - a)) / 2
  have hL : |L| < π / 4 := by
    rw [abs_lt]
    constructor <;> simp only [L] <;> nlinarith [pi_pos]
  have hL2 : -(π / 2) < L ∧ L < π / 2 := by
    constructor <;> linarith [(abs_lt.1 hL).1, (abs_lt.1 hL).2, pi_pos]
  set p : ℝ := tan L
  have hp : |p| < 1 := by
    rw [abs_lt, ← tan_pi_div_four, ← tan_neg]
    exact ⟨tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [pi_pos]) hL2.2 (abs_lt.1 hL).1,
      tan_lt_tan_of_lt_of_lt_pi_div_two hL2.1 (by linarith [pi_pos]) (abs_lt.1 hL).2⟩
  have hatan : arctan p = L := arctan_tan hL2.1 hL2.2
  set m : ℝ := (a + b) / 2
  have hden : ∀ x : ℝ, 0 < 1 + p * cos x := fun x => by
    have h1 : |p * cos x| ≤ |p| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one x)
    linarith [(abs_le.1 h1).1]
  let q : ℝ → ℝ := fun t => p * sin (2 * π * t) / (1 + p * cos (2 * π * t))
  let φ : ℝ → ℝ := fun t => m + t - arctan (q t) / π
  have hφ : ContDiff ℝ ∞ φ :=
    (contDiff_const.add contDiff_id).sub ((((contDiff_const.mul (contDiff_sin.comp
        (by fun_prop))).div
      (contDiff_const.add (contDiff_const.mul (contDiff_cos.comp (by fun_prop))))
      fun t => (hden _).ne').arctan).div_const _)
  have hder : ∀ t, HasDerivAt φ ((1 - p ^ 2) / (1 + 2 * p * cos (2 * π * t) + p ^ 2)) t := by
    intro t
    set θ : ℝ := 2 * π * t
    have hθ : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hq := ((hθ.sin.const_mul p).div ((hθ.cos.const_mul p).const_add 1) (hden θ).ne').arctan
    have hφ' := ((hasDerivAt_id t).const_add m).sub (hq.div_const π)
    refine hφ'.congr_deriv ?_
    have h1 : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
    have h2 : 0 < 1 + 2 * p * cos θ + p ^ 2 := by
      nlinarith [mul_pos (hden θ) (hden θ), sq_nonneg (p * sin θ)]
    have h3 := hden θ
    have h4 : (1 + p * cos θ) ^ 2 + (p * sin θ) ^ 2 = 1 + 2 * p * cos θ + p ^ 2 := by
      linear_combination p ^ 2 * h1
    show 1 - 1 / (1 + (p * sin θ / (1 + p * cos θ)) ^ 2) *
      ((p * (cos θ * (2 * π)) * (1 + p * cos θ) - p * sin θ * (p * (-sin θ * (2 * π)))) /
        (1 + p * cos θ) ^ 2) / π = (1 - p ^ 2) / (1 + 2 * p * cos θ + p ^ 2)
    rw [show 1 + (p * sin θ / (1 + p * cos θ)) ^ 2 =
      (1 + 2 * p * cos θ + p ^ 2) / (1 + p * cos θ) ^ 2 by rw [← h4]; field_simp,
      one_div, inv_div]
    generalize hD : 1 + 2 * p * cos θ + p ^ 2 = D at h2 h4 ⊢
    field_simp
    rw [← hD]
    linear_combination (-2 * p ^ 2) * h1
  have hper : ∀ t, φ (t + 1) = φ t + 1 := fun t => by
    simp only [φ, q, show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, sin_add_two_pi,
      cos_add_two_pi]
    ring
  let ψ : ℂ → ℝ := fun z => m - arctan (p * z.im / (‖z‖ + p * z.re)) / π
  let Φ : ℂ → ℂ := fun z => z * turnPoint (ψ z)
  have hnorm : ∀ z, ‖Φ z‖ = ‖z‖ := fun z => by rw [norm_mul, norm_turnPoint, mul_one]
  refine ⟨φ, Φ, hφ, fun t => ?_, hper, ?_, ?_, ?_, hnorm, fun r hr t => ?_⟩
  · rw [(hder t).deriv]
    have h2 : 0 < 1 + 2 * p * cos (2 * π * t) + p ^ 2 := by
      nlinarith [mul_pos (hden (2 * π * t)) (hden (2 * π * t)),
        sq_nonneg (p * sin (2 * π * t)), sin_sq_add_cos_sq (2 * π * t)]
    exact div_pos (by nlinarith [sq_abs p, abs_nonneg p]) h2
  · have hs : sin (2 * π * (-1 / 4)) = -1 := by
      rw [show 2 * π * (-1 / 4) = -(π / 2) by ring, sin_neg, sin_pi_div_two]
    have hc : cos (2 * π * (-1 / 4)) = 0 := by
      rw [show 2 * π * (-1 / 4) = -(π / 2) by ring, cos_neg, cos_pi_div_two]
    simp only [φ, q, hs, hc, mul_zero, add_zero, div_one, mul_neg, mul_one, arctan_neg, hatan]
    simp only [m, L]
    field_simp
    ring
  · have hs : sin (2 * π * (1 / 4)) = 1 := by
      rw [show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two]
    have hc : cos (2 * π * (1 / 4)) = 0 := by
      rw [show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two]
    simp only [φ, q, hs, hc, mul_zero, add_zero, div_one, mul_one, hatan]
    simp only [m, L]
    field_simp
    ring
  · refine continuous_iff_continuousAt.2 fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · show Filter.Tendsto Φ (𝓝 0) (𝓝 (Φ 0))
      rw [show Φ 0 = 0 by simp [Φ]]
      exact squeeze_zero_norm (fun w => (hnorm w).le) (continuous_norm.tendsto' 0 0 norm_zero)
    · have hd : ‖z‖ + p * z.re ≠ 0 := by
        have h1 : |p * z.re| < ‖z‖ := by
          rw [abs_mul]
          rcases eq_or_ne z.re 0 with h | h
          · simp [h, hz]
          · exact (mul_lt_of_lt_one_left (abs_pos.2 h) hp).trans_le (Complex.abs_re_le_norm z)
        linarith [(abs_lt.1 h1).1]
      exact continuousAt_id.mul (contDiff_turnPoint.continuous.continuousAt.comp
        (continuousAt_const.sub (((continuous_arctan.continuousAt).comp
          ((continuousAt_const.mul Complex.continuous_im.continuousAt).div
            (continuousAt_id.norm.add (continuousAt_const.mul Complex.continuous_re.continuousAt))
            hd)).div_const π)))
  · rcases hr.eq_or_lt with rfl | hr'
    · simp [Φ]
    have hn : ‖r • turnPoint t‖ = r := by
      rw [norm_smul, norm_turnPoint, mul_one, Real.norm_of_nonneg hr]
    have hre : (r • turnPoint t).re = r * cos (2 * π * t) := by
      rw [Complex.smul_re, turnPoint, Complex.exp_ofReal_mul_I_re, smul_eq_mul]
    have him : (r • turnPoint t).im = r * sin (2 * π * t) := by
      rw [Complex.smul_im, turnPoint, Complex.exp_ofReal_mul_I_im, smul_eq_mul]
    have hψ : ψ (r • turnPoint t) = m - arctan (q t) / π := by
      simp only [ψ, hn, hre, him, q]
      congr 3
      field_simp
    show r • turnPoint t * turnPoint (ψ (r • turnPoint t)) = _
    rw [hψ, smul_mul_assoc, ← turnPoint_add]
    congr 2
    simp only [φ]
    ring

end Skein.MarkedBridge
