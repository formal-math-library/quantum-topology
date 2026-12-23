import Canon.CategoryTheory.Monoidal.Fusion.Examples
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

universe u

namespace QuantumSl2

open CategoryTheory

theorem qRootUnit_add_two_eq_exp (k : ℕ) :
    ((qRootUnit (k + 2) : ℂˣ) : ℂ) = Complex.exp (Real.pi * Complex.I / ((k : ℂ) + 2)) := by
  rw [qRootUnit, Units.val_mk0, qPow]
  push_cast
  ring_nf

theorem qPow_add_two_eq_cpow (k : ℕ) (x : ℂ) :
    qPow (k + 2) x = Complex.exp (Real.pi * Complex.I / ((k : ℂ) + 2)) ^ x := by
  have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hc : ((k : ℂ) + 2) = (((k : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
  have him : (Real.pi * Complex.I / ((k : ℂ) + 2)).im = Real.pi / ((k : ℝ) + 2) := by
    rw [hc, Complex.div_ofReal_im]
    simp
  have hpos : 0 < Real.pi / ((k : ℝ) + 2) := div_pos Real.pi_pos (by linarith)
  have hle : Real.pi / ((k : ℝ) + 2) ≤ Real.pi := div_le_self Real.pi_pos.le hk
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; exact hle), qPow]
  congr 1
  push_cast
  ring

theorem qPow_add_two_twist_exponent (k n : ℕ) :
    qPow (k + 2) ((n : ℂ) * ((n : ℂ) + 2) / 2) =
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * ((n : ℂ) + 2) / (4 * ((k : ℂ) + 2)))) := by
  have hk : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
  rw [qPow]
  congr 1
  push_cast
  field_simp
  ring

end QuantumSl2
