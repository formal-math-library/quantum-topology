/-
Acting by an element on the modules of an algebra.
-/
import Canon.TensorCat.RightModule

/-!
# Acting by an element

* `DefectTQFT.Walls.actElement z N`: the action of the element `z` of an algebra on a right
  module `N`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- Acting by an element on the right of a module. -/
abbrev actElement (z : 𝟙_ C ⟶ A) (N : TensorCat.RightMod A) : N.X ⟶ N.X :=
  (ρ_ N.X).inv ≫ N.X ◁ z ≫ N.act

end DefectTQFT.Walls
