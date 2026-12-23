import Canon.Lemmas.ClassicalLanglands.Picard.FreeQuotient
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tables of disjoint points

The functions at finitely many points are free on a family if the family has an invertible matrix of
values at the points.

## Main definition

* `ClassicalLanglands.Picard.CoordTable.IsAt`: the table of the values at disjoint points.
-/

universe u

namespace ClassicalLanglands.Picard

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {ι : Type u} [Fintype ι]
  [DecidableEq ι] {b : ι → A} {R : Type u} [CommRing R] [Algebra k R]

/-- The table is that of the functions at finitely many disjoint points. -/
structure CoordTable.IsAt (φ : CoordTable (k := k) b R) (x : ι → A →ₐ[k] R) : Prop where
  isUnit_det : IsUnit (Matrix.of fun i l ↦ x i (b l)).det
  sum_eq : ∀ a i, ∑ l, φ.toLinearMap a l * x i (b l) = x i a

end ClassicalLanglands.Picard
