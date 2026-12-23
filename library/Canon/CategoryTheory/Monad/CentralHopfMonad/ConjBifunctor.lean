/-
The bifunctor of which the coends of a centralizer are taken.
-/
import Canon.Lemmas.CategoryTheory.RightDualMonoidal
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The bifunctor `(X, Y) ↦ ∨X ⊗ V ⊗ Y`

* `CategoryTheory.conjBifunctor V`: this bifunctor, for an object `V` of a monoidal category in
  which every object has a left dual in the sense of Bruguières and Virelizier.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory Opposite

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The bifunctor `(X, Y) ↦ (∨X ⊗ V) ⊗ Y`, contravariant in `X` through the transpose; the
coends of `Centralizer` are taken of it.

See more: standard textbooks
Convention: the source's left dual `∨X` is Mathlib's right dual `Xᘁ`, and `∨X ⊗ V ⊗ Y` is bracketed to the left. -/
@[simps, reducible]
def conjBifunctor (V : C) : Cᵒᵖ ⥤ C ⥤ C where
  obj X := tensorLeft ((unop X)ᘁ ⊗ V)
  map f :=
    { app := fun Y => (rightAdjointMate f.unop ▷ V) ▷ Y
      naturality := fun _ _ g => whisker_exchange _ g }
  map_id X := by ext Y; simp
  map_comp f g := by ext Y; simp [comp_rightAdjointMate]

end CategoryTheory
