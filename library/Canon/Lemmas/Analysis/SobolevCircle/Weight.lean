/-
Weighted sums of squared Fourier coefficients on the circle.
-/
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Sobolev energies on the circle

For a real number `s` the squares of the Fourier coefficients of a function on the circle, summed
with the weights `(1 + n²)^s`, are the square of its Sobolev norm of order `s`.  The sum is taken
in `[0, ∞]`, so that it needs no hypothesis.

## Main definitions

* `SobolevCircle.weight s n`: the weight `(1 + n²)^s`.
* `SobolevCircle.energy s f`: the weighted sum of the squared coefficients of `f`.

## Main results

* `SobolevCircle.energy_mono`: the energy increases with the order.
* `SobolevCircle.energy_zero`: the energy of order `0` of a continuous function is the integral of
  its square.
-/

open MeasureTheory AddCircle
open scoped ENNReal

noncomputable section

namespace SobolevCircle

/-- The weight `(1 + n²)^s`. -/
def weight (s : ℝ) (n : ℤ) : ℝ :=
  (1 + (n : ℝ) ^ 2) ^ s

/-- The base of the weights is at least one. -/
theorem one_le_one_add_sq (n : ℤ) : 1 ≤ 1 + (n : ℝ) ^ 2 :=
  le_add_of_nonneg_right (sq_nonneg _)

/-- Weights are positive. -/
theorem weight_pos (s : ℝ) (n : ℤ) : 0 < weight s n :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_one_add_sq n)) s

/-- The weight of order zero is one. -/
@[simp] theorem weight_zero (n : ℤ) : weight 0 n = 1 :=
  Real.rpow_zero _

/-- Weights increase with the order. -/
theorem weight_mono {s t : ℝ} (h : s ≤ t) (n : ℤ) : weight s n ≤ weight t n :=
  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_sq n) h

/-- The weight of a sum of orders. -/
theorem weight_add (s t : ℝ) (n : ℤ) : weight (s + t) n = weight s n * weight t n :=
  Real.rpow_add (zero_lt_one.trans_le (one_le_one_add_sq n)) s t

variable {T : ℝ} [hT : Fact (0 < T)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The square of the Sobolev norm of order `s`, possibly infinite. -/
def energy (s : ℝ) (f : AddCircle T → E) : ℝ≥0∞ :=
  ∑' n : ℤ, ENNReal.ofReal (weight s n) * ‖fourierCoeff f n‖ₑ ^ 2

/-- The energy increases with the order. -/
theorem energy_mono {s t : ℝ} (h : s ≤ t) (f : AddCircle T → E) : energy s f ≤ energy t f :=
  ENNReal.tsum_le_tsum fun n => by
    gcongr
    exact weight_mono h n

/-- The energy of the zero function. -/
@[simp] theorem energy_zero_fun (s : ℝ) : energy s (0 : AddCircle T → E) = 0 := by
  simp [energy, fourierCoeff]

/-- The energy is homogeneous of degree two. -/
theorem energy_const_smul (s : ℝ) (c : ℂ) (f : AddCircle T → E) :
    energy s (c • f) = ‖c‖ₑ ^ 2 * energy s f := by
  simp only [energy, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [fourierCoeff.const_smul, enorm_smul]
  ring

/-- **Parseval**: the energy of order zero of a continuous function is the integral of the square
of its absolute value. -/
theorem energy_zero (f : C(AddCircle T, ℂ)) :
    energy 0 f = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂haarAddCircle := by
  have h := hasSum_sq_fourierCoeff (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ f)
  simp only [fourierCoeff_toLp] at h
  have hi : Integrable (fun x => ‖f x‖ ^ 2) haarAddCircle :=
    (map_continuous f).norm.pow 2 |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint : ∫ x, ‖ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ f x‖ ^ 2 ∂haarAddCircle =
      ∫ x, ‖f x‖ ^ 2 ∂haarAddCircle :=
    integral_congr_ae ((ContinuousMap.coeFn_toAEEqFun haarAddCircle f).mono fun x hx => by
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)
  rw [hint] at h
  calc
    energy 0 f = ∑' n : ℤ, ENNReal.ofReal (‖fourierCoeff f n‖ ^ 2) := by
      simp [energy, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂haarAddCircle) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) h.summable, h.tsum_eq]
    _ = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂haarAddCircle := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => sq_nonneg _)]
      simp [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end SobolevCircle
