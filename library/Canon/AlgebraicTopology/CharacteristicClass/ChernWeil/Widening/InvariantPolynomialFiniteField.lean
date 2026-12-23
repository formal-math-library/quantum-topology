import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil
import Mathlib.Data.ZMod.Basic

noncomputable section

namespace InvariantPolynomialFiniteField

/-- The instance: over the field `ZMod 2`, the polynomial `X₀₀² + X₁₁` in the entries of a
`2 × 2` matrix is an invariant polynomial in the sense of `Matrix.IsInvariantPolynomial`. As a
function on `ZMod 2`-points it is the trace, since `a² = a` for every `a` in `ZMod 2`. -/
theorem isInvariantPolynomial_sq_add_zmodTwo :
    Matrix.IsInvariantPolynomial
      (MvPolynomial.X ((0, 0) : Fin 2 × Fin 2) ^ 2 + MvPolynomial.X ((1, 1) : Fin 2 × Fin 2) :
        MvPolynomial (Fin 2 × Fin 2) (ZMod 2)) := by
  intro X Y
  have hsq : ∀ a : ZMod 2, a ^ 2 = a := by decide
  have ht := Matrix.trace_mul_comm X Y
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at ht
  simp only [map_add, map_pow, MvPolynomial.eval_X, hsq]
  exact ht

/-- The source's standing assumption fails at `ZMod 2`: the source's coefficient fields `ℂ` and
`ℝ` are infinite of characteristic zero, while `ZMod 2` is not of characteristic zero and is
finite. -/
theorem zmodTwo_not_charZero_and_finite : ¬ CharZero (ZMod 2) ∧ Finite (ZMod 2) := by
  refine ⟨fun h => ?_, inferInstance⟩
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
  exact two_ne_zero (Nat.cast_eq_zero.mp h2)

/-- The source excludes this polynomial: over `ℂ` the same `X₀₀² + X₁₁` is not invariant. At
`X = [[0, 1], [0, 0]]`, `Y = [[0, 0], [2, 0]]` one has `XY = [[2, 0], [0, 0]]` and
`YX = [[0, 0], [0, 2]]`, with values `4` and `2`. -/
theorem not_isInvariantPolynomial_sq_add_complex :
    ¬ Matrix.IsInvariantPolynomial
      (MvPolynomial.X ((0, 0) : Fin 2 × Fin 2) ^ 2 + MvPolynomial.X ((1, 1) : Fin 2 × Fin 2) :
        MvPolynomial (Fin 2 × Fin 2) ℂ) := by
  intro h
  have := h !![0, 1; 0, 0] !![0, 0; 2, 0]
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- The polynomial identity fails: the image of `X₀₀² + X₁₁` over the polynomial ring
`(ZMod 2)[t]` is not invariant there. At `X = [[0, 1], [0, 0]]`, `Y = [[0, 0], [t, 0]]` the values
are `t²` and `t`, which differ in their coefficient of `t²`. So over `ZMod 2` the pointwise
invariance is strictly weaker than `P(XY) = P(YX)` in indeterminate entries. -/
theorem not_isInvariantPolynomial_sq_add_polynomial :
    ¬ Matrix.IsInvariantPolynomial
      (MvPolynomial.map Polynomial.C
        (MvPolynomial.X ((0, 0) : Fin 2 × Fin 2) ^ 2 + MvPolynomial.X ((1, 1) : Fin 2 × Fin 2) :
          MvPolynomial (Fin 2 × Fin 2) (ZMod 2)) :
        MvPolynomial (Fin 2 × Fin 2) (Polynomial (ZMod 2))) := by
  intro h
  have := h !![0, 1; 0, 0] !![0, 0; Polynomial.X, 0]
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this
  have h2 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 2) this
  simp [Polynomial.coeff_X] at h2

/-- The printed case back: over `ℂ` the trace `X₀₀ + X₁₁` on `2 × 2` matrices is an invariant
polynomial. -/
theorem isInvariantPolynomial_trace_complex :
    Matrix.IsInvariantPolynomial
      (MvPolynomial.X ((0, 0) : Fin 2 × Fin 2) + MvPolynomial.X ((1, 1) : Fin 2 × Fin 2) :
        MvPolynomial (Fin 2 × Fin 2) ℂ) := by
  intro X Y
  have ht := Matrix.trace_mul_comm X Y
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at ht
  simp only [map_add, MvPolynomial.eval_X]
  exact ht

end InvariantPolynomialFiniteField
