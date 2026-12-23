/-
The modules of the real and of the complex numbers.
-/
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The modules of the real and of the complex numbers

Multiplication by `u` multiplies the Haar measure of `ℝ` by `|u|` and that of `ℂ` by `|u|²`.

## Main results

* `ComplementaryLemmas.Weil.distribHaarChar_real_eq`
* `ComplementaryLemmas.Weil.distribHaarChar_complex_eq`
-/

open MeasureTheory
open scoped Pointwise

namespace ComplementaryLemmas.Weil

theorem distribHaarChar_real_eq (u : ℝˣ) : distribHaarChar ℝ u = ‖(u : ℝ)‖₊ := by
  have hs : u • Set.Icc (0 : ℝ) 1 = (u : ℝ) • Set.Icc (0 : ℝ) 1 := by
    ext; simp only [Set.mem_smul_set, Units.smul_def]
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := volume) (s := Set.Icc (0 : ℝ) 1)
    (by simp) (by simp) ?_
  rw [hs, Measure.addHaar_smul, Module.finrank_self, pow_one, ← Real.norm_eq_abs, ofReal_norm,
    enorm_eq_nnnorm]

theorem distribHaarChar_complex_eq (u : ℂˣ) : distribHaarChar ℂ u = ‖(u : ℂ)‖₊ ^ 2 := by
  have hs : u • Metric.closedBall (0 : ℂ) 1 = (u : ℂ) • Metric.closedBall (0 : ℂ) 1 := by
    ext; simp only [Set.mem_smul_set, Units.smul_def]
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := volume) (s := Metric.closedBall (0 : ℂ) 1)
    (by simp [NNReal.pi_pos.ne']) (by simp) ?_
  rw [hs, smul_closedBall _ _ zero_le_one, smul_zero, Complex.volume_closedBall,
    Complex.volume_closedBall, mul_one, ENNReal.ofReal_one, one_pow, one_mul]
  congr 1
  rw [ENNReal.coe_pow, ofReal_norm, enorm_eq_nnnorm]

end ComplementaryLemmas.Weil
