import Mathlib.CategoryTheory.Category.Cat

/-!
# The functor category of diagrams of a given shape

`CategoryTheory.functorCategory D C` is the category of `D`-shaped diagrams in `C`, for a small
category `D`: its objects are the functors `D ⥤ C` and its morphisms are the natural
transformations, composed componentwise. It is built here from `NatTrans` directly and is equal
to Mathlib's category structure on `D ⥤ C`, which the tests prove.
-/

namespace CategoryTheory

universe v₂ u u₂

/-- The functor category `D[C]` of a small category `D` and a category `C`, as a bundled
category: the objects are the functors `D ⥤ C` (the `D`-shaped diagrams in `C`), a morphism from
`F` to `F'` is a natural transformation from `F` to `F'`, the identity of `F` is the identity
transformation, and composition is the vertical composition of natural transformations, which is
computed componentwise.

See more: lurie-htt p.21
See more: rouquier-2-kac-moody p.6
Original citation: Riehl (2014), Categorical homotopy theory, p.14.
See more: Stacks Project, Tag 0013; Adámek, Herrlich, Strecker, Abstract and Concrete Categories,
6.15 -/
def functorCategory (D : Type u) [SmallCategory D] (C : Type u₂) [Category.{v₂} C] :
    Cat.{max u v₂, max u u₂ v₂} where
  α := D ⥤ C
  str :=
    { Hom := fun F F' => NatTrans F F'
      id := fun F => NatTrans.id F
      comp := fun α β => NatTrans.vcomp α β }

end CategoryTheory
