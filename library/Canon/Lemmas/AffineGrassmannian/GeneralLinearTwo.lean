import Canon.Lemmas.Hopf.GeneralLinearTwo
import Canon.RingTheory.HopfAlgebra.Points

/-!
# Points of the general linear group `GL₂` as matrices

The points of `GL₂ = Spec k[x₀₀, x₀₁, x₁₀, x₁₁, det⁻¹]` with values in a `k`-algebra `R` are
given by their four entries, the values of the coordinate functions `x i j`; the product of
points is the product of matrices and the unit point is the unit matrix.

## Main definitions

* `HopfPoint.GLTwo.pointOfMatrix v hv`: the point with entries `v i j`, for a matrix `v` with
  invertible determinant.

## Main results

* `HopfPoint.GLTwo.mul_val_x`: the entries of a product of points.
* `HopfPoint.GLTwo.one_val_x`: the entries of the unit point.
-/

noncomputable section

open WithConv HopfAlgebra

namespace HopfPoint.GLTwo

variable {k : Type*} [CommRing k] {R : Type*} [CommRing R] [Algebra k R]

/-- The point of `GL₂` with values in `R` whose entries are those of a matrix `v` with invertible
determinant. -/
def pointOfMatrix (v : Fin 2 → Fin 2 → R) (hv : IsUnit (v 0 0 * v 1 1 - v 0 1 * v 1 0)) :
    Points k (GLTwo k) R :=
  Points.ofAlgHom k (GLTwo k) (lift v hv)

/-- The entries of the point given by a matrix are the entries of the matrix. -/
@[simp]
theorem pointOfMatrix_val_x (v : Fin 2 → Fin 2 → R)
    (hv : IsUnit (v 0 0 * v 1 1 - v 0 1 * v 1 0)) (i j : Fin 2) :
    (Units.val (pointOfMatrix (k := k) v hv)).ofConv (x i j) = v i j :=
  lift_x v hv i j

/-- The entries of a product of two points of `GL₂` are those of the product of matrices. -/
theorem mul_val_x (u v : Points k (GLTwo k) R) (i j : Fin 2) :
    (Units.val (u * v)).ofConv (x i j) =
      ∑ l, (Units.val u).ofConv (x i l) * (Units.val v).ofConv (x l j) := by
  rw [Units.val_mul]
  change (Units.val u * Units.val v) (x i j) = _
  rw [AlgHom.convMul_apply, comul_x, map_sum]
  simp only [Algebra.TensorProduct.lift_tmul]

/-- The entries of the unit point of `GL₂` are those of the unit matrix. -/
theorem one_val_x (i j : Fin 2) :
    (Units.val (1 : Points k (GLTwo k) R)).ofConv (x i j) = if i = j then 1 else 0 := by
  rw [Units.val_one]
  change (1 : WithConv (GLTwo k →ₐ[k] R)) (x i j) = _
  rw [AlgHom.convOne_apply, counit_x]
  split_ifs <;> simp

end HopfPoint.GLTwo
