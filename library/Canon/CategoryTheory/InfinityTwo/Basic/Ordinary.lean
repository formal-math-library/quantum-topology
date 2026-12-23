import Canon.CategoryTheory.InfinityTwo.Basic
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint

/-!
# Ordinary 2-categories among the `(∞,2)`-categories

An `(∞,2)`-category is ordinary, a 2-category in the classical sense, when the arrows between any
two of its objects form an ordinary category. The inclusion of the ordinary `(∞,2)`-categories has
a left adjoint, written `S ↦ S^ordn`.

## Main definitions

* `SSet.IsOrdinary`: the quasicategories equivalent to the nerve of a category.
* `CategoryTheory.SimplicialObject.IsOrdinaryInfinityTwoCategory`: ordinary `(∞,2)`-categories.
* `CategoryTheory.SimplicialObject.ordnFunctor`: the functor `S ↦ S^ordn`.
-/

universe u

open CategoryTheory Simplicial

/-- A quasicategory is *ordinary* when its map to the nerve of its homotopy category is an
equivalence. -/
def SSet.IsOrdinary (C : SSet.{u}) : Prop :=
  C.Quasicategory ∧ IsCategoricalEquivalence (nerveAdjunction.unit.app C)

namespace CategoryTheory.SimplicialObject

/-- An `(∞,2)`-category is *ordinary*, a 2-category in the classical sense, when the category of
arrows between any two of its objects is an ordinary category.

The condition is often stated for the level `1`, the category of all arrows. Taken literally that
asks for more, since the ends of an arrow vary too: the space of objects may then have no second
homotopy group. This excludes the 2-category with one object, one arrow and the group with two
elements as its 2-arrows, whose space of objects is `K(ℤ/2, 2)`. -/
def IsOrdinaryInfinityTwoCategory (E : SimplicialObject SSet.{u}) : Prop :=
  E.IsInfinityTwoCategory ∧ ∀ x y : (E _⦋0⦌) _⦋0⦌, (E.homCategory x y).IsOrdinary

/-- The category of ordinary `(∞,2)`-categories. -/
abbrev InfinityTwoCatOrdn :=
  ObjectProperty.FullSubcategory (IsOrdinaryInfinityTwoCategory.{u})

/-- The maps of ordinary `(∞,2)`-categories that are equivalences in every level. -/
abbrev InfinityTwoCatOrdn.levelwiseEquivOrdn : MorphismProperty InfinityTwoCatOrdn.{u} :=
  levelwiseCatEquiv.inverseImage (ObjectProperty.ι _)

/-- The homotopy category of ordinary `(∞,2)`-categories. -/
abbrev InfinityTwoCatOrdn.homotopyCategoryOrdn :=
  InfinityTwoCatOrdn.levelwiseEquivOrdn.{u}.Localization

/-- The simplicial category of ordinary `(∞,2)`-categories. -/
abbrev InfinityTwoCatOrdn.simplicialLocalizationOrdn :=
  InfinityTwoCatOrdn.levelwiseEquivOrdn.{u}.HammockLocalization

/-- The objects of the homotopy category of `(∞,2)`-categories that come from ordinary ones. -/
abbrev _root_.AdditionalLemmas.ordinaryTwoCat : ObjectProperty InfinityTwoCat.homotopyCategory.{u} :=
  ObjectProperty.map (fun S : InfinityTwoCat.{u} => S.obj.IsOrdinaryInfinityTwoCategory)
    InfinityTwoCat.levelwiseEquiv.Q

/-- The functor `S ↦ S^ordn`, the left adjoint of the inclusion of the ordinary
`(∞,2)`-categories into all `(∞,2)`-categories. It keeps the objects and the arrows of `S` and
identifies two 2-arrows when a 3-arrow joins them.

It is defined between the homotopy categories, on those `(∞,2)`-categories on which the left
adjoint has a value; that these are all is not proved here. It is often described as the functor
that replaces every level by its homotopy category. Taken literally that is a different functor:
the space of objects would lose its second homotopy group, and the 2-category with one object, one
arrow and the group with two elements as its 2-arrows, which is ordinary, would become a point. -/
noncomputable def ordnFunctor :
    AdditionalLemmas.ordinaryTwoCat.{u}.ι.PartialLeftAdjointSource ⥤
      AdditionalLemmas.ordinaryTwoCat.{u}.FullSubcategory :=
  AdditionalLemmas.ordinaryTwoCat.ι.partialLeftAdjoint

end CategoryTheory.SimplicialObject
