import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.CategoryTheory.Category.Cat

/-!
# The constant strict 2-functor to categories

`CategoryTheory.Bicategory.constToCat B X`: the strict 2-functor from a bicategory `B` to the
2-category of categories that sends every object to the category `X`, every 1-morphism to the
identity functor of `X` and every 2-morphism to the identity transformation.
-/

universe w v u v' u'

open CategoryTheory

namespace CategoryTheory.Bicategory

variable (B : Type u) [Bicategory.{w, v} B] (X : Cat.{v', u'})

attribute [local simp] Strict.leftUnitor_eqToIso Strict.rightUnitor_eqToIso
  Strict.associator_eqToIso in
/-- The constant strict 2-functor to categories at a category `X`: every object goes to `X`,
every 1-morphism to the identity functor and every 2-morphism to the identity. -/
def constToCat : StrictPseudofunctor B Cat.{v', u'} :=
  StrictPseudofunctor.mk'
    { obj := fun _ => X
      map := fun _ => 𝟙 X
      map₂ := fun _ => 𝟙 (𝟙 X)
      map_id := fun _ => rfl
      map_comp := fun _ _ => (Category.comp_id (𝟙 X)).symm }

/-- The constant 2-functor at `X` sends every object to `X`. -/
theorem constToCat_obj (a : B) : (constToCat B X).obj a = X :=
  rfl

/-- The constant 2-functor at `X` sends every 2-morphism to the identity transformation of the
identity functor of `X`. -/
theorem constToCat_map₂ {a b : B} {f g : a ⟶ b} (x : f ⟶ g) :
    (constToCat B X).map₂ x = 𝟙 (𝟙 X) :=
  rfl

end CategoryTheory.Bicategory
