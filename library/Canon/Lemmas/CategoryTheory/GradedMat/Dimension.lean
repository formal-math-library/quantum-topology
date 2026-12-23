/-
The graded dimension of a graded finite set.
-/
import Canon.Lemmas.CategoryTheory.GradedMat.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The graded dimension of a graded finite set

The graded dimension of an object `X` of `GradedMat` is the Laurent polynomial
`∑ x, T ^ deg x`: the coefficient of `T ^ n` is the number of elements of degree `n`, the
dimension of the part of degree `n` of the graded vector space with the homogeneous basis `X`.
Isomorphic objects have the same graded dimension, and the graded dimension of a direct sum is
the sum of the graded dimensions.

## Main definitions and results

* `CategoryTheory.GradedMat.gdim`: the graded dimension.
* `CategoryTheory.GradedMat.gdim_eq_of_iso`: it is an isomorphism invariant.
* `CategoryTheory.GradedMat.gdim_biprod`: it is additive on direct sums.
-/

namespace CategoryTheory

open Limits LaurentPolynomial

namespace GradedMat

/-- The graded dimension of a graded finite set: the Laurent polynomial `∑ x, T ^ deg x`. -/
noncomputable def gdim (X : GradedMat) : ℤ[T;T⁻¹] :=
  ∑ x : X.carrier, T (X.deg x)

/-- The coefficient of `T ^ n` in the graded dimension is the number of elements of
degree `n`. -/
theorem coeff_gdim (X : GradedMat) (n : ℤ) :
    (gdim X).coeff n = ((Finset.univ.filter fun x : X.carrier => X.deg x = n).card : ℤ) := by
  rw [gdim, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The matrix of a morphism intertwines the projections to the elements of degree `n`. -/
theorem diagonal_mul_mat {X Y : GradedMat} (f : X ⟶ Y) (n : ℤ) :
    Matrix.diagonal (fun x : X.carrier => if X.deg x = n then (1 : ℚ) else 0) * mat f =
      mat f * Matrix.diagonal fun y : Y.carrier => if Y.deg y = n then (1 : ℚ) else 0 := by
  ext x y
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : X.deg x = Y.deg y
  · rw [h, mul_comm]
  · rw [mat_apply_of_ne f h, mul_zero, zero_mul]

/-- Isomorphic graded finite sets have the same number of elements of each degree. -/
theorem card_filter_deg_eq_of_iso {X Y : GradedMat} (e : X ≅ Y) (n : ℤ) :
    (Finset.univ.filter fun x : X.carrier => X.deg x = n).card =
      (Finset.univ.filter fun y : Y.carrier => Y.deg y = n).card := by
  have h₁ : mat e.hom * mat e.inv = 1 := congrArg mat e.hom_inv_id
  have h₂ : mat e.inv * mat e.hom = 1 := congrArg mat e.inv_hom_id
  have key : Matrix.trace (Matrix.diagonal fun x : X.carrier =>
        if X.deg x = n then (1 : ℚ) else 0) =
      Matrix.trace (Matrix.diagonal fun y : Y.carrier => if Y.deg y = n then (1 : ℚ) else 0) :=
    calc Matrix.trace (Matrix.diagonal fun x : X.carrier => if X.deg x = n then (1 : ℚ) else 0)
        = Matrix.trace (Matrix.diagonal (fun x : X.carrier =>
            if X.deg x = n then (1 : ℚ) else 0) * mat e.hom * mat e.inv) := by
          rw [Matrix.mul_assoc, h₁, Matrix.mul_one]
      _ = Matrix.trace (mat e.inv * mat e.hom * Matrix.diagonal fun y : Y.carrier =>
            if Y.deg y = n then (1 : ℚ) else 0) := by
          rw [diagonal_mul_mat, Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = Matrix.trace (Matrix.diagonal fun y : Y.carrier =>
            if Y.deg y = n then (1 : ℚ) else 0) := by
          rw [h₂, Matrix.one_mul]
  rw [Matrix.trace_diagonal, Matrix.trace_diagonal, Finset.sum_boole, Finset.sum_boole] at key
  exact_mod_cast key

/-- Isomorphic graded finite sets have the same graded dimension. -/
theorem gdim_eq_of_iso {X Y : GradedMat} (e : X ≅ Y) : gdim X = gdim Y :=
  AddMonoidAlgebra.coeff_injective <| Finsupp.ext fun n => by
    rw [coeff_gdim, coeff_gdim, card_filter_deg_eq_of_iso e n]

/-- The graded dimension of a disjoint union is the sum of the graded dimensions. -/
theorem gdim_sum (X Y : GradedMat) : gdim (sum X Y) = gdim X + gdim Y :=
  Fintype.sum_sum_type _

/-- The graded dimension of a direct sum is the sum of the graded dimensions. -/
theorem gdim_biprod (X Y : GradedMat) : gdim (X ⊞ Y) = gdim X + gdim Y := by
  rw [gdim_eq_of_iso (biprodIsoSum X Y), gdim_sum]

end GradedMat

end CategoryTheory
