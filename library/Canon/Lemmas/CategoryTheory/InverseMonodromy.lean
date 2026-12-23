/-
The identity functor of a braided category with the inverse double braiding as tensorator.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The inverse double braiding as a monoidal structure on the identity

In a braided monoidal category `B` the inverse double braidings
`c_{Y,X}⁻¹ ≫ c_{X,Y}⁻¹ : X ⊗ Y ⟶ X ⊗ Y` make the identity functor monoidal: it is the
composite of Mathlib's `mopFunctor B` and `unmopFunctor B`, whose tensorators are braidings,
taken for the reversed braiding (`CategoryTheory.inverseMonodromyMonoidal`). This structure
commutes with the braiding (`CategoryTheory.inverseMonodromy_braiding`).
-/

namespace CategoryTheory

open MonoidalCategory

universe v u

variable (B : Type u) [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- The identity functor of a braided category as a monoidal functor whose tensorator is the
inverse double braiding and whose unit constraint is the identity. -/
@[instance_reducible]
def inverseMonodromyMonoidal : (𝟭 B).Monoidal :=
  letI := reverseBraiding B
  inferInstanceAs (mopFunctor B ⋙ unmopFunctor B).Monoidal

variable {B}

/-- The inverse double braiding commutes with the braiding. -/
theorem inverseMonodromy_braiding (X Y : B) :
    ((β_ Y X).inv ≫ (β_ X Y).inv) ≫ (β_ X Y).hom =
      (β_ X Y).hom ≫ (β_ X Y).inv ≫ (β_ Y X).inv := by
  simp

end CategoryTheory
