/-
Statement: simple objects of pivotal fusion categories have nonzero dimension.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.Pivotal
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Dimensions of simple objects in pivotal fusion categories

Over an algebraically closed field, both traces of the identity of a simple object of a pivotal
fusion category are nonzero scalars.
-/

open CategoryTheory MonoidalCategory

namespace Export

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [TensorCat.IsFusion k C]

/-- In a pivotal fusion category over an algebraically closed field, the dimension of a simple
object, the trace of its identity formed with the pivotal structure, is a nonzero scalar multiple
of the identity of the unit object, whether the left or the right trace is used.

Catalogue: qt-thm-w-export-qdim-simple-ne-zero -/
theorem qdim_simple_ne_zero (X : C) [Simple X] :
    (∃ d : k, d ≠ 0 ∧ PivotalCategoryB.dim X = d • 𝟙 (𝟙_ C)) ∧
      ∃ d' : k, d' ≠ 0 ∧ PivotalCategoryB.rightTrace (𝟙 X) = d' • 𝟙 (𝟙_ C) :=
  sorry

end Export
