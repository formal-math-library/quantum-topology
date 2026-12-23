import Canon.Algebra.Homology.MatrixFactorization.Graded
import Mathlib.Algebra.Ring.Int.Field

namespace PositiveGradingWidth

open MvPolynomial

/-- Over the coefficient ring `k = ℤ`, in one variable of weight `1`, the generator `x₀` lies in
the degree-`1` piece of `positiveGrading` and not in the degree-`0` piece.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-not-standing-convention-r-is-now-a-graded-polynomial-ring-not-a. -/
theorem X_mem_positiveGrading_int :
    (X 0 : MvPolynomial (Fin 1) ℤ) ∈ positiveGrading ℤ (fun _ => 1) 1 ∧
      (X 0 : MvPolynomial (Fin 1) ℤ) ∉ positiveGrading ℤ (fun _ => 1) 0 := by
  refine ⟨isWeightedHomogeneous_X ℤ (fun _ : Fin 1 => (((1 : ℕ+) : ℕ) : ℤ)) 0, fun h => ?_⟩
  have e := IsWeightedHomogeneous.inj_right (X_ne_zero 0)
    (isWeightedHomogeneous_X ℤ (fun _ : Fin 1 => (((1 : ℕ+) : ℕ) : ℤ)) 0) h
  exact absurd e (by decide)

/-- The coefficient ring of the instance above is not a field, as the source's standing
assumption (`k = ℚ`, a field) would have it.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-not-standing-convention-r-is-now-a-graded-polynomial-ring-not-a. -/
theorem int_not_isField : ¬ IsField ℤ :=
  Int.not_isField

/-- With the infinite set of variables `σ = ℕ` (all of weight `1`), the generator `x₃₇` lies in
the degree-`1` piece of `positiveGrading` over `ℚ` and not in the degree-`0` piece.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-not-standing-convention-r-is-now-a-graded-polynomial-ring-not-a. -/
theorem X_mem_positiveGrading_nat :
    (X 37 : MvPolynomial ℕ ℚ) ∈ positiveGrading ℚ (fun _ => 1) 1 ∧
      (X 37 : MvPolynomial ℕ ℚ) ∉ positiveGrading ℚ (fun _ => 1) 0 := by
  refine ⟨isWeightedHomogeneous_X ℚ (fun _ : ℕ => (((1 : ℕ+) : ℕ) : ℤ)) 37, fun h => ?_⟩
  have e := IsWeightedHomogeneous.inj_right (X_ne_zero 37)
    (isWeightedHomogeneous_X ℚ (fun _ : ℕ => (((1 : ℕ+) : ℕ) : ℤ)) 37) h
  exact absurd e (by decide)

/-- The set of variables of the instance above is not finite, as the source's standing
assumption (finitely many variables `xᵢ`) would have it.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-not-standing-convention-r-is-now-a-graded-polynomial-ring-not-a. -/
theorem nat_not_finite : ¬ Finite ℕ :=
  not_finite_iff_infinite.mpr inferInstance

/-- The printed case given back: over the field `ℚ` in one variable of weight `1`, `x₀` lies in
degree `1`, and the coefficient ring is a field.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-not-standing-convention-r-is-now-a-graded-polynomial-ring-not-a. -/
theorem X_mem_positiveGrading_rat :
    (X 0 : MvPolynomial (Fin 1) ℚ) ∈ positiveGrading ℚ (fun _ => 1) 1 ∧ IsField ℚ :=
  ⟨isWeightedHomogeneous_X ℚ (fun _ : Fin 1 => (((1 : ℕ+) : ℕ) : ℤ)) 0, Field.toIsField ℚ⟩

end PositiveGradingWidth
