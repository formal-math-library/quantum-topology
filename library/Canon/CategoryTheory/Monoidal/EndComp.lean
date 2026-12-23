import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Functor.Category

/-!
# The monoidal category of endofunctors, with `F ⊗ G = F ∘ G`

For a category `C`, the category `End(C)` of functors `C ⥤ C` and natural transformations is
monoidal under composition. In `endofunctorCompMonoidalCategory C` the tensor product of `F` and
`G` is the composite `F ∘ G` that applies `G` first, as in the literature. Mathlib's
`CategoryTheory.endofunctorMonoidalCategory` has the tensor product in the other order, `F ⋙ G`,
which applies `F` first.
-/

universe v u

namespace CategoryTheory

variable (C : Type u) [Category.{v} C]

/-- The monoidal structure of the category `End(C)` of endofunctors of a category `C`, whose
objects are the functors `C ⥤ C` and whose morphisms are the natural transformations. The tensor
product of `F` and `G` is the composite `F ∘ G`, the functor `X ↦ F (G X)`. On morphisms it is the
horizontal composition: for `α : F ⟶ F'` and `β : G ⟶ G'`, the component of `α ⊗ β` at `X` is
`F (G X) ⟶ F' (G X) ⟶ F' (G' X)`, given by `α` and then by `F'` applied to `β`. The unit object
is the identity functor. The associativity constraint `(F ∘ G) ∘ H ⟶ F ∘ (G ∘ H)` and the unit
constraints `id ∘ F ⟶ F` and `F ∘ id ⟶ F` are identities.

See more: egno-tensor-categories p.45
See more: egno-tensor-categories p.53 -/
@[instance_reducible]
def endofunctorCompMonoidalCategory : MonoidalCategory (C ⥤ C) where
  tensorObj F G := G ⋙ F
  whiskerLeft F _ _ β := Functor.whiskerRight β F
  whiskerRight α G := Functor.whiskerLeft G α
  tensorHom α β := β ◫ α
  tensorUnit := 𝟭 C
  associator F G H := (Functor.associator H G F).symm
  leftUnitor F := Functor.rightUnitor F
  rightUnitor F := Functor.leftUnitor F

end CategoryTheory
