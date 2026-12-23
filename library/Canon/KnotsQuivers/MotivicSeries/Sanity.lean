/-
Tests for the motivic generating series of a symmetric quiver.
-/
import Canon.KnotsQuivers.MotivicSeries
import Canon.Lemmas.KnotsQuivers.NormalForm
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tests for the motivic series

* its constant term is one;
* values at small dimension vectors of one and of two vertices;
* the normal form `(-q) ^ (d · C · d) q ^ |d| / (q²; q²)_d`, whose vertex without loops is the
  `q`-exponential;
* different quivers on one vertex have different series.
-/

noncomputable section

namespace KnotsQuivers.MotivicSeriesSanity

open Finsupp

/-- The constant term is one. -/
theorem coeff_zero {m : ℕ} (C : Matrix (Fin m) (Fin m) ℤ) :
    MvPowerSeries.coeff 0 (motivicSeries C) = 1 := by
  simp [coeff_motivicSeries, quadraticForm, qPochhammerSelf, dotProduct]

/-- One vertex with `m` loops in degree one: `(-q) ^ (m - 1) / (1 - q ^ (-2))`. -/
theorem coeff_one (m : ℤ) :
    MvPowerSeries.coeff (single 0 1) (motivicSeries !![m]) =
      (-RatFunc.X) ^ m / (1 - RatFunc.X ^ 2) * RatFunc.X := by
  simp [coeff_motivicSeries, quadraticForm, qPochhammerSelf, dotProduct, Matrix.mulVec]

/-- One vertex with `m` loops in degree two. -/
theorem coeff_two (m : ℤ) :
    MvPowerSeries.coeff (single 0 2) (motivicSeries !![m]) =
      (-RatFunc.X) ^ (4 * m) / ((1 - RatFunc.X ^ 2) * (1 - RatFunc.X ^ 4)) * RatFunc.X ^ 2 := by
  simp [coeff_motivicSeries, quadraticForm, qPochhammerSelf, dotProduct, Matrix.mulVec,
    Finset.prod_Icc_succ_top, ← pow_mul]
  left
  ring_nf

/-- Two vertices: the arrows between them are counted in both directions. -/
theorem coeff_one_one (a b c : ℤ) :
    MvPowerSeries.coeff (single 0 1 + single 1 1) (motivicSeries !![a, b; b, c]) =
      (-RatFunc.X) ^ (a + 2 * b + c) / (1 - RatFunc.X ^ 2) ^ 2 * RatFunc.X ^ 2 := by
  simp [coeff_motivicSeries, quadraticForm, qPochhammerSelf, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two, ← pow_two]
  left
  ring_nf

/-- The series is `∑ (-q) ^ (d · C · d) (q x) ^ d / ∏ (q²; q²)_{d i}`. -/
theorem normal_form {σ : Type*} [Fintype σ] (C : Matrix σ σ ℤ) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (motivicSeries C) =
      (-RatFunc.X : RatFunc ℚ) ^ quadraticForm C d /
          (∏ i, qPochhammerSelf ((RatFunc.X : RatFunc ℚ) ^ 2) (d i)) *
        RatFunc.X ^ (∑ i, d i) :=
  coeff_motivicSeries C d

/-- A vertex without loops has the `q`-exponential `∑ (q x) ^ n / (q²; q²)_n`. -/
theorem vertex (n : ℕ) :
    MvPowerSeries.coeff (single () n) (motivicSeries (0 : Matrix Unit Unit ℤ)) =
      (RatFunc.X : RatFunc ℚ) ^ n / qPochhammerSelf ((RatFunc.X : RatFunc ℚ) ^ 2) n := by
  simp [coeff_motivicSeries, quadraticForm]
  ring

/-- Quivers on one vertex with different numbers of loops have different series. -/
theorem ne_of_loops : motivicSeries !![(0 : ℤ)] ≠ motivicSeries !![1] := by
  intro h
  have h' := congrArg (MvPowerSeries.coeff (single 0 1)) h
  rw [coeff_one, coeff_one, zpow_zero, zpow_one] at h'
  have hd : (1 - RatFunc.X ^ 2 : RatFunc ℚ) ≠ 0 :=
    sub_ne_zero.2 (Ne.symm (ratFuncX_pow_ne_one two_ne_zero))
  rw [mul_left_inj' RatFunc.X_ne_zero, div_left_inj' hd] at h'
  have := congrArg RatFunc.intDegree h'
  simp at this

end KnotsQuivers.MotivicSeriesSanity

end
