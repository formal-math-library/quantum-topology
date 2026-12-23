/-
Dagger categories, bundled: a category with an involutive contravariant endofunctor that is the
identity on objects.
-/
import Mathlib.CategoryTheory.Category.Basic

namespace CategoryTheory

universe v u

set_option linter.checkUnivs false in
/-- A dagger category: a type `Obj` of objects with a category structure, together with an
assignment `adj` sending each morphism `f : A ⟶ B` to a morphism `adj f : B ⟶ A` (its adjoint
`f†`), which keeps identities, reverses composition and is an involution.  So `adj` is the action
on morphisms of a contravariant functor from the category to itself that fixes every object and
whose square is the identity.

See more: chen-standard-lambda-lattices p.32 -/
structure DaggerCat where
  /-- The type of objects. -/
  Obj : Type u
  /-- The category structure on the objects. -/
  [category : Category.{v} Obj]
  /-- The adjoint of a morphism, which runs in the opposite direction. -/
  adj : ∀ {A B : Obj}, (A ⟶ B) → (B ⟶ A)
  /-- The adjoint of an identity morphism is that identity. -/
  adj_id : ∀ A : Obj, adj (𝟙 A) = 𝟙 A
  /-- The adjoint of a composite is the composite of the adjoints in the opposite order. -/
  adj_comp : ∀ {A B C : Obj} (f : A ⟶ B) (g : B ⟶ C), adj (f ≫ g) = adj g ≫ adj f
  /-- The adjoint of the adjoint of a morphism is that morphism. -/
  adj_adj : ∀ {A B : Obj} (f : A ⟶ B), adj (adj f) = f

/-- The category structure on the objects of a dagger category, as an instance. -/
instance DaggerCat.instCategory (D : DaggerCat.{v, u}) : Category.{v} D.Obj :=
  D.category

end CategoryTheory
