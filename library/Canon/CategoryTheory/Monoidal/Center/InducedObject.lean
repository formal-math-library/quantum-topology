/-
Objects of the Drinfeld centre which are induced from an object of the category.
-/
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Induced objects of the Drinfeld centre

Induction from a monoidal category to its Drinfeld centre is the adjoint of the functor which
forgets the half-braiding.  Whether or not the adjoint exists on the whole category, a single
object of the centre can be its value at a given object.

## Main definitions

* `CategoryTheory.Center.IsInducedObject Y i`: through `i : X ⟶ Y.1` the object `Y` of the centre
  is the value at `X` of a left adjoint of forgetting.
* `CategoryTheory.Center.IsCoinducedObject Y p`: through `p : Y.1 ⟶ X` it is the value at `X` of
  a right adjoint of forgetting.
-/

namespace CategoryTheory.Center

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The object `Y` of the Drinfeld centre is **induced** from the object `X` of `C` through
`i : X ⟶ Y.1`: every morphism from `X` to the underlying object of an object `Z` of the centre is
`i` followed by exactly one morphism `Y ⟶ Z` of the centre.  So `Y` is the value at `X` of the
left adjoint of the forgetful functor, with unit `i`.

See more: standard textbooks
Convention: `C` is any monoidal category, a fusion category being the usual case; induction is here the left adjoint of forgetting; a right adjoint gives the coinduced object, a separate notion. -/
def IsInducedObject (Y : Center C) (i : X ⟶ Y.1) : Prop :=
  ∀ Z : Center C, Function.Bijective fun f : Y ⟶ Z => i ≫ f.f

/-- The object `Y` of the Drinfeld centre is **coinduced** from the object `X` of `C` through
`p : Y.1 ⟶ X`: every morphism to `X` from the underlying object of an object `Z` of the centre is
exactly one morphism `Z ⟶ Y` of the centre followed by `p`.  So `Y` is the value at `X` of the
right adjoint of the forgetful functor, with counit `p`.

See more: standard textbooks
Convention: this is induction where that is taken to be the right adjoint of forgetting. -/
def IsCoinducedObject (Y : Center C) (p : Y.1 ⟶ X) : Prop :=
  ∀ Z : Center C, Function.Bijective fun f : Z ⟶ Y => f.f ≫ p

end CategoryTheory.Center
