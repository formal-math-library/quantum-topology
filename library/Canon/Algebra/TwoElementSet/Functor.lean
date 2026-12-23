import Canon.Algebra.TwoElementSet
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The functor from two-element sets to infinite cyclic groups

Two-element sets and the bijections between them form a groupoid. Sending a set `S` to the group
`ℤS` and a bijection to the isomorphism that it induces on generators is a functor to abelian
groups. In Floer theory it turns the orientation sets of critical points into the summands of
the chain group, and the bijections given by oriented trajectories into the terms of the
differential.

## Main definitions

* `TwoElementSet.TwoElementSetGroupoid`: two-element types with bijections.
* `TwoElementSet.cyclicGroupFunctor`: the functor `S ↦ ℤS`, `b ↦ (map b)`.
-/

noncomputable section

universe u

open CategoryTheory

namespace TwoElementSet

/-- The property of a type to have exactly two members. -/
def hasTwoMembers : ObjectProperty (Type u) := fun S => Nat.card S = 2

/-- The groupoid of types with exactly two members, its morphisms being the bijections. -/
abbrev TwoElementSetGroupoid : Type (u + 1) :=
  Core (ObjectProperty.FullSubcategory hasTwoMembers.{u})

/-- The bijection underlying a morphism of two-element sets. -/
def TwoElementSetGroupoid.toEquiv {S T : TwoElementSetGroupoid.{u}} (b : S ⟶ T) :
    S.of.obj ≃ T.of.obj :=
  ((ObjectProperty.ι _).mapIso b.iso).toEquiv

/-- The functor that takes a two-element set `Λ` to `ℤΛ`, the infinite cyclic group having the
two members of `Λ` as its two generators, and a bijection `Λ₁ → Λ₀` to the isomorphism of groups
`ℤΛ₁ → ℤΛ₀` with the same effect on generators. For the orientation sets of two critical points
and the bijection that an oriented one-dimensional piece `[Ǎ]` of a trajectory space gives, the
latter is the isomorphism written `ε[Ǎ]` by Kronheimer and Mrowka.

See more: kronheimer-mrowka-unknot-detector p.35
See more: kronheimer-mrowka-unknot-detector p.36
See more: kronheimer-mrowka-unknot-detector p.36
See more: kronheimer-mrowka-unknot-detector p.35
Convention: stated for arbitrary two-element sets and bijections between them; orientation sets and the bijections of trajectory components are an instance, and nothing of gauge theory enters the group or the induced isomorphism. -/
def cyclicGroupFunctor : TwoElementSetGroupoid.{u} ⥤ AddCommGrpCat.{u} where
  obj S := AddCommGrpCat.of (cyclicGroup S.of.obj)
  map b :=
    AddCommGrpCat.ofHom (cyclicGroup.map (TwoElementSetGroupoid.toEquiv b)).toAddMonoidHom
  map_id _ := AddCommGrpCat.hom_ext (cyclicGroup.hom_ext fun s => cyclicGroup.map_of _ s)
  map_comp b c := AddCommGrpCat.hom_ext (cyclicGroup.hom_ext fun s =>
    (cyclicGroup.map_of _ s).trans
      ((congrArg (cyclicGroup.map (TwoElementSetGroupoid.toEquiv c))
        (cyclicGroup.map_of (TwoElementSetGroupoid.toEquiv b) s)).trans
        (cyclicGroup.map_of _ _)).symm)

end TwoElementSet

end
