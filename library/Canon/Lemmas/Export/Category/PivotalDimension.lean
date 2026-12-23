import Canon.Lemmas.SquaredNorm.Fusion
import Canon.Lemmas.TensorCat.TracePairing

/-!
# Both dimensions of a simple object in a pivotal fusion category

In a pivotal fusion category over an algebraically closed field both traces of the identity of a
simple object are non-zero.

## Main results

* `Export.dim_ne_zero_of_simple`, `Export.rightTrace_id_ne_zero_of_simple`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

namespace Export

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  (X : C) [Simple X]

include k in
/-- The dimension of a simple object of a pivotal fusion category is not the zero morphism. -/
theorem dim_ne_zero_of_simple : PivotalCategoryB.dim X ≠ 0 := fun h =>
  scalarDim_ne_zero_of_simple k ‹IsFusion k C› X
    ((endScalar_eq_zero_iff (IsTensor.unit_end (k := k) (C := C)) _).mpr h)

/-- The scalar of the right trace of the identity of a simple object of a pivotal fusion
category is not zero. -/
theorem endScalar_rightTrace_id_ne_zero_of_simple :
    endScalar k (PivotalCategoryB.rightTrace (𝟙 X)) ≠ 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have : Simple (Xᘁ : C) := IsMultitensor.simple_of_exactPairing k X (Xᘁ : C)
  rw [← PivotalCategoryB.scalarDim_rightDual k (IsTensor.unit_end (k := k) (C := C))]
  exact scalarDim_ne_zero_of_simple k ‹IsFusion k C› (Xᘁ : C)

include k in
/-- The right trace of the identity of a simple object of a pivotal fusion category is not the
zero morphism. -/
theorem rightTrace_id_ne_zero_of_simple : PivotalCategoryB.rightTrace (𝟙 X) ≠ 0 := fun h =>
  endScalar_rightTrace_id_ne_zero_of_simple k X
    ((endScalar_eq_zero_iff (IsTensor.unit_end (k := k) (C := C)) _).mpr h)

end Export
