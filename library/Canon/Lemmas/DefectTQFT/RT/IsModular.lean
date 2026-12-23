/-
The category of a Reshetikhin–Turaev theory is modular.
-/
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.Manifold.SphereConnected

/-!
# The category of a Reshetikhin–Turaev theory

A theory has a value on the 3-sphere, and the invariant of a closed manifold is only defined for a
modular category and a square root of its dimension.

* `DefectTQFT.RTTheory.isModular`: the category of a theory is modular.
* `DefectTQFT.RTTheory.sq_eq_premodularDim`: the number `D` of a theory is a square root of the
  dimension of its category.
-/

open scoped Manifold
open CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe v u

namespace DefectTQFT.RTTheory

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- The invariant of the 3-sphere is defined for the category and the number of a theory. -/
theorem isModular_and_sq_eq (Z : RTTheory k θ D) :
    TensorCat.IsModular k θ ∧ D ^ 2 = TensorCat.premodularDim k θ := by
  have : ConnectedSpace (BordismB.sphere 2).carrier := Manifold.connectedSpace_sphere 3
  obtain ⟨_, -, ⟨_, h⟩, -⟩ := Z.isGraphTQFT.2.2
    (DecoratedCobordism.plain (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) rfl rfl
      (BordismB.sphere 2) 0) this
  exact ⟨h.1.1, h.2.1⟩

/-- The category of a theory is modular. -/
theorem isModular (Z : RTTheory k θ D) : TensorCat.IsModular k θ := Z.isModular_and_sq_eq.1

/-- The number of a theory is a square root of the dimension of its category. -/
theorem sq_eq_premodularDim (Z : RTTheory k θ D) : D ^ 2 = TensorCat.premodularDim k θ :=
  Z.isModular_and_sq_eq.2

end DefectTQFT.RTTheory
