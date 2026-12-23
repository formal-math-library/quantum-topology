/-
Isomorphisms of the Drinfeld centre between equal objects.
-/
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Equal objects of the Drinfeld centre

The isomorphism of the centre between two equal objects lies over that of their underlying
objects.

## Main statements

* `Center.eqToHom_f`: the underlying morphism.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The underlying morphism of an `eqToHom` in the Drinfeld centre. -/
theorem Center.eqToHom_f {X Y : Center C} (p : X = Y) :
    (eqToHom p).f = eqToHom (congrArg (fun Z : Center C => Z.1) p) := by
  subst p
  rfl

end CategoryTheory
