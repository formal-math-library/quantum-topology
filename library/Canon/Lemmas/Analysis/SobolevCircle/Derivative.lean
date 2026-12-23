/-
The Sobolev energy and the derivative.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Weight
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Sobolev energy and the derivative

For a continuously differentiable periodic function the energy of order `s` is the sum of the
energy of order `s - 1` of the function and a fixed multiple of that of its derivative.

## Main results

* `SobolevCircle.fourierCoeff_of_hasDerivAt`: the coefficients of the derivative.
* `SobolevCircle.energy_eq_add_energy_deriv`: the identity of the energies.
-/

open MeasureTheory AddCircle Complex
open scoped ENNReal Real

noncomputable section

namespace SobolevCircle

variable {T : ℝ} [hT : Fact (0 < T)]

/-- The Fourier coefficients of the derivative of a periodic function. -/
theorem fourierCoeff_of_hasDerivAt (f f' : C(AddCircle T, ℂ))
    (h : ∀ y : ℝ, HasDerivAt (fun z : ℝ => f z) (f' y) y) (n : ℤ) :
    fourierCoeff f' n = 2 * π * I * n / T * fourierCoeff f n := by
  have hd : ∀ y : ℝ, HasDerivAt (fun z : ℝ => fourier (-n) (z : AddCircle T) * f z)
      (fourier (-n) (y : AddCircle T) * f' y -
        2 * π * I * n / T * (fourier (-n) (y : AddCircle T) * f y)) y := fun y =>
    ((hasDerivAt_fourier_neg T n y).mul (h y)).congr_deriv (by ring)
  have hc : ∀ φ : C(AddCircle T, ℂ), Continuous fun z : ℝ => fourier (-n) (z : AddCircle T) * φ z :=
    fun φ => ((map_continuous (fourier (-n))).mul (map_continuous φ)).comp
      (AddCircle.continuous_mk' T)
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (fun y _ => hd y)
    (((hc f').sub (continuous_const.mul (hc f))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub ((hc f').intervalIntegrable _ _)
    ((hc f).intervalIntegrable _ _ |>.const_mul _), intervalIntegral.integral_const_mul,
    show ((T : ℝ) : AddCircle T) = ((0 : ℝ) : AddCircle T) by simp, sub_self, sub_eq_zero] at h0
  simp only [fourierCoeff_eq_intervalIntegral _ n 0, zero_add, smul_eq_mul, h0, mul_smul_comm]

/-- **The energy and the derivative**: the energy of order `s` of a continuously differentiable
function is the energy of order `s - 1` plus `(T / 2π)²` times that of the derivative. -/
theorem energy_eq_add_energy_deriv (s : ℝ) (f f' : C(AddCircle T, ℂ))
    (h : ∀ y : ℝ, HasDerivAt (fun z : ℝ => f z) (f' y) y) :
    energy s f = energy (s - 1) f + ENNReal.ofReal ((T / (2 * π)) ^ 2) * energy (s - 1) f' := by
  rw [energy, energy, energy, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  have hn : ‖(2 * π * I * n / T : ℂ)‖ = 2 * π * |(n : ℝ)| / T := by
    simp [abs_of_pos Real.pi_pos, abs_of_pos hT.out]
  have key : weight s n * ‖fourierCoeff f n‖ ^ 2 =
      weight (s - 1) n * ‖fourierCoeff f n‖ ^ 2 +
        (T / (2 * π)) ^ 2 * (weight (s - 1) n * ‖fourierCoeff f' n‖ ^ 2) := by
    rw [fourierCoeff_of_hasDerivAt f f' h, norm_mul, hn,
      show weight s n = weight (s - 1) n * (1 + (n : ℝ) ^ 2) by
        conv_lhs => rw [show s = s - 1 + 1 by ring, weight_add]
        rw [show weight 1 n = 1 + (n : ℝ) ^ 2 from Real.rpow_one _]]
    have := hT.out.ne'
    field_simp
    rw [sq_abs]
    ring
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (weight_pos _ _).le, ← ENNReal.ofReal_mul (sq_nonneg (T / (2 * π)))]
  have hT0 := weight_pos (s - 1) n
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), key]

end SobolevCircle
