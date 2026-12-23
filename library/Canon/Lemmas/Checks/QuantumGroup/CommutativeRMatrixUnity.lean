/-
The formal commutative R-matrix at the numbers where all denominators vanish.
-/
import Canon.Lemmas.Checks.CommutativeRMatrixExponent

/-!
# The commutative R-matrix at roots of unity

The exponent of the formal commutative R-matrix has the denominators `q^(ml) - q^(-ml)`, and the
terms where one of them vanishes are `0`.  For `q^(2l) = 1` all of them vanish, and the series is
its first coefficient, the scalar `q^(-(μ,ν))`.
-/

open scoped TensorProduct

namespace Checks.QuantumGroup

open _root_.QuantumGroup QuantumAffine

variable {I : Type*} [Fintype I] {C : CartanDatum I} {q : ℂˣ}
  (V : Type*) [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]
  (W : Type*) [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W]

/-- For `q^(2l) = 1` the formal commutative R-matrix is the scalar `q^(-(μ,ν))`. -/
theorem formalRMatrixCoeff_of_pow_eq_one [DecidableEq I] {ħ : ℂ}
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) {l : ℕ}
    {c : I → I → LaurentPolynomial ℤ} (hc : C.IsTCartanInverse l c) (h : (q : ℂ) ^ (2 * l) = 1)
    (μ ν : I → ℤ) (n : ℕ) :
    formalRMatrixCoeff C q V W hq hc μ ν n =
      if n = 0 then Complex.exp (-(Real.pi * Complex.I * ħ) * weightForm C l c μ ν) • 1 else 0 := by
  have h0 : logRMatrixCoeff C q V W l c = fun _ => 0 := funext fun m =>
    CommutativeRMatrixExponent.logRMatrixCoeff_eq_zero c <| by
      rw [zpow_neg, zpow_natCast]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_add, show m * l + m * l = 2 * l * m by ring, pow_mul, h, one_pow]
  have h1 : (PowerSeries.mk fun m => if m = 0 then 0 else 0 :
      PowerSeries (Module.End ℂ (V ⊗[ℂ] W))) = 0 := PowerSeries.ext fun m => by simp
  rw [formalRMatrixCoeff, h0, expCoeff, h1, Finset.sum_range_succ', Finset.sum_eq_zero fun l _ => by
    rw [zero_pow l.succ_ne_zero, map_zero, smul_zero]]
  simp [PowerSeries.coeff_one]

end Checks.QuantumGroup
