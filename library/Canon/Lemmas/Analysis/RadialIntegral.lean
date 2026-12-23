/-
The integrals of `1 / (1 + |y|²)²` and `1 / (1 + |y|²)³` over three-dimensional Euclidean space.
-/
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Radial integrals on three-dimensional Euclidean space

The function `y ↦ 1 / (1 + ‖y‖²)²` on three-dimensional Euclidean space has integral `π²`.
In polar coordinates the integral is the volume `4π / 3` of the unit ball times
three times the integral of `r² / (1 + r²)²` over the positive half-line, which is `π / 4`: a
primitive is `(arctan r - r / (1 + r²)) / 2`.  The function is the density of the round metric of
the three-sphere on an open hemisphere, read in the central projection onto a tangent space.

In the same way `y ↦ 1 / (1 + ‖y‖²)³` has integral `π² / 4`: the integral of
`r² / (1 + r²)³` over the positive half-line is `π / 16`, a primitive being
`(arctan r + (r³ - r) / (1 + r²)²) / 8`.  Eight times this function is the density of the round
metric of the three-sphere read in the stereographic projection.

## Main results

* `Real.integral_Ioi_sq_mul_inv_one_add_sq_sq`: the integral over the half-line is `π / 4`.
* `EuclideanSpace.integral_inv_one_add_norm_sq_sq`: the integral on Euclidean space is `π²`.
* `Real.integral_Ioi_sq_mul_inv_one_add_sq_cube`: the integral over the half-line is `π / 16`.
* `EuclideanSpace.integral_inv_one_add_norm_sq_cube`: the integral on Euclidean space is
  `π² / 4`.
-/

open MeasureTheory Set Filter Topology Real

noncomputable section

namespace Real

/-- The function `r ↦ r² / (1 + r²)²` is integrable on the positive half-line. -/
theorem integrableOn_sq_mul_inv_one_add_sq_sq :
    IntegrableOn (fun r : ℝ => r ^ 2 * ((1 + r ^ 2)⁻¹) ^ 2) (Ioi 0) := by
  refine (integrable_inv_one_add_sq.integrableOn (s := Ioi (0 : ℝ))).mono' ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by
      refine (continuous_id.pow 2).mul ((Continuous.inv₀ (by fun_prop) fun r => ?_).pow 2)
      positivity)).restrict
  · refine Eventually.of_forall fun r => ?_
    have h1 : (0 : ℝ) < 1 + r ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h2 : r ^ 2 * ((1 + r ^ 2)⁻¹) ^ 2 = (r ^ 2 * (1 + r ^ 2)⁻¹) * (1 + r ^ 2)⁻¹ := by ring
    rw [h2]
    have h3 : r ^ 2 * (1 + r ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h1]
      linarith
    exact mul_le_of_le_one_left (inv_nonneg.mpr h1.le) h3

/-- The integral of `r² / (1 + r²)²` over the positive half-line is `π / 4`. -/
theorem integral_Ioi_sq_mul_inv_one_add_sq_sq :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * ((1 + r ^ 2)⁻¹) ^ 2 = π / 4 := by
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun r : ℝ => (arctan r - r * (1 + r ^ 2)⁻¹) / 2)
      (r ^ 2 * ((1 + r ^ 2)⁻¹) ^ 2) r := by
    intro r _
    have h1 : (0 : ℝ) < 1 + r ^ 2 := by positivity
    have ha := Real.hasDerivAt_arctan r
    have hq : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add 1
    have hinv : HasDerivAt (fun x : ℝ => (1 + x ^ 2)⁻¹) (-(2 * r) / (1 + r ^ 2) ^ 2) r :=
      hq.inv h1.ne'
    have hall : HasDerivAt (fun x : ℝ => (arctan x - x * (1 + x ^ 2)⁻¹) / 2)
        ((1 / (1 + r ^ 2) - (1 * (1 + r ^ 2)⁻¹ + r * (-(2 * r) / (1 + r ^ 2) ^ 2))) / 2) r :=
      (ha.sub ((hasDerivAt_id' r).mul hinv)).div_const 2
    refine hall.congr_deriv ?_
    field_simp
    ring
  have hlim : Tendsto (fun r : ℝ => (arctan r - r * (1 + r ^ 2)⁻¹) / 2) atTop (𝓝 (π / 4)) := by
    have h1 : Tendsto arctan atTop (𝓝 (π / 2)) :=
      tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
    have h2 : Tendsto (fun r : ℝ => r * (1 + r ^ 2)⁻¹) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
        positivity
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        have h3 : (0 : ℝ) < 1 + r ^ 2 := by positivity
        rw [← div_eq_mul_inv, div_le_iff₀ h3, inv_mul_eq_div, le_div_iff₀ hr]
        nlinarith
    have h3 := (h1.sub h2).div_const 2
    have h4 : (π / 2 - 0) / 2 = π / 4 := by ring
    rwa [h4] at h3
  have := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv integrableOn_sq_mul_inv_one_add_sq_sq hlim
  rw [this]
  simp

/-- The function `r ↦ r² / (1 + r²)³` is integrable on the positive half-line. -/
theorem integrableOn_sq_mul_inv_one_add_sq_cube :
    IntegrableOn (fun r : ℝ => r ^ 2 * ((1 + r ^ 2)⁻¹) ^ 3) (Ioi 0) := by
  refine (integrable_inv_one_add_sq.integrableOn (s := Ioi (0 : ℝ))).mono' ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by
      refine (continuous_id.pow 2).mul ((Continuous.inv₀ (by fun_prop) fun r => ?_).pow 3)
      positivity)).restrict
  · refine Eventually.of_forall fun r => ?_
    have h1 : (0 : ℝ) < 1 + r ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h2 : r ^ 2 * ((1 + r ^ 2)⁻¹) ^ 3 =
        (r ^ 2 * (1 + r ^ 2)⁻¹) * (1 + r ^ 2)⁻¹ * (1 + r ^ 2)⁻¹ := by ring
    rw [h2]
    have h3 : r ^ 2 * (1 + r ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h1]
      linarith
    have h4 : (1 + r ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg r])
    have h5 : 0 ≤ (1 + r ^ 2)⁻¹ := inv_nonneg.mpr h1.le
    calc r ^ 2 * (1 + r ^ 2)⁻¹ * (1 + r ^ 2)⁻¹ * (1 + r ^ 2)⁻¹
        ≤ 1 * 1 * (1 + r ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ h5
          exact mul_le_mul h3 h4 h5 zero_le_one
      _ = (1 + r ^ 2)⁻¹ := by ring

/-- The integral of `r² / (1 + r²)³` over the positive half-line is `π / 16`. -/
theorem integral_Ioi_sq_mul_inv_one_add_sq_cube :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * ((1 + r ^ 2)⁻¹) ^ 3 = π / 16 := by
  have hderiv : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt (fun r : ℝ => (arctan r + (r ^ 3 - r) * ((1 + r ^ 2)⁻¹) ^ 2) / 8)
        (r ^ 2 * ((1 + r ^ 2)⁻¹) ^ 3) r := by
    intro r _
    have h1 : (0 : ℝ) < 1 + r ^ 2 := by positivity
    have ha := Real.hasDerivAt_arctan r
    have hq : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add 1
    have hinv : HasDerivAt (fun x : ℝ => (1 + x ^ 2)⁻¹) (-(2 * r) / (1 + r ^ 2) ^ 2) r :=
      hq.inv h1.ne'
    have hinv2 := hinv.fun_pow 2
    have hp : HasDerivAt (fun x : ℝ => x ^ 3 - x) (3 * r ^ 2 - 1) r :=
      ((hasDerivAt_pow 3 r).sub (hasDerivAt_id' r)).congr_deriv (by norm_num)
    have hall : HasDerivAt (fun x : ℝ => (arctan x + (x ^ 3 - x) * ((1 + x ^ 2)⁻¹) ^ 2) / 8) _ r :=
      (ha.add (hp.mul hinv2)).div_const 8
    refine hall.congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    field_simp
    ring
  have hlim : Tendsto (fun r : ℝ => (arctan r + (r ^ 3 - r) * ((1 + r ^ 2)⁻¹) ^ 2) / 8) atTop
      (𝓝 (π / 16)) := by
    have h1 : Tendsto arctan atTop (𝓝 (π / 2)) :=
      tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
    have h2 : Tendsto (fun r : ℝ => (r ^ 3 - r) * ((1 + r ^ 2)⁻¹) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        have : 0 ≤ r ^ 3 - r := by nlinarith [sq_nonneg r]
        positivity
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        have h3 : (0 : ℝ) < 1 + r ^ 2 := by positivity
        have hr0 : (0 : ℝ) < r := by linarith
        rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
          le_div_iff₀ hr0]
        nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
    have h3 := (h1.add h2).div_const 8
    have h4 : (π / 2 + 0) / 8 = π / 16 := by ring
    rwa [h4] at h3
  have := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv integrableOn_sq_mul_inv_one_add_sq_cube hlim
  rw [this]
  simp

end Real

/-- The integral of `1 / (1 + ‖y‖²)²` over three-dimensional Euclidean space is `π²`. -/
theorem EuclideanSpace.integral_inv_one_add_norm_sq_sq :
    ∫ y : EuclideanSpace ℝ (Fin 3), ((1 + ‖y‖ ^ 2)⁻¹) ^ 2 = π ^ 2 := by
  have h := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (fun r : ℝ => ((1 + r ^ 2)⁻¹) ^ 2)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) =
      π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ π * 4 / 3)]
  rw [h, hdim, hball]
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • ((1 + y ^ 2)⁻¹) ^ 2 = π / 4 := by
    simpa using Real.integral_Ioi_sq_mul_inv_one_add_sq_sq
  rw [h2]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- The integral of `1 / (1 + ‖y‖²)³` over three-dimensional Euclidean space is `π² / 4`. -/
theorem EuclideanSpace.integral_inv_one_add_norm_sq_cube :
    ∫ y : EuclideanSpace ℝ (Fin 3), ((1 + ‖y‖ ^ 2)⁻¹) ^ 3 = π ^ 2 / 4 := by
  have h := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (fun r : ℝ => ((1 + r ^ 2)⁻¹) ^ 3)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) =
      π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ π * 4 / 3)]
  rw [h, hdim, hball]
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • ((1 + y ^ 2)⁻¹) ^ 3 = π / 16 := by
    simpa using Real.integral_Ioi_sq_mul_inv_one_add_sq_cube
  rw [h2]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring
