import Canon.AlgebraicTopology.Reedy.Basic
import Canon.CategoryTheory.Limits.Weighted.Basic
import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Latching and matching maps

This file defines latching and matching maps in two settings.

* Simplicial objects: the matching object is a weighted limit and the latching object a weighted
  colimit. Both weights are boundaries of a simplex, the contravariant one for matching and the
  covariant one for latching. The maps are `CategoryTheory.SimplicialObject.matchingMap` and
  `CategoryTheory.SimplicialObject.latchingMap`.
* Diagrams on a category with a Reedy structure: one takes the limit over the matching category
  and the colimit over the latching category (Dugger, *A primer on homotopy colimits*,
  Definition 13.8). The maps are `HomotopicalAlgebra.ReedyStructure.matchingMap` and
  `HomotopicalAlgebra.ReedyStructure.latchingMap`; a transformation of diagrams has the relative
  versions `relativeMatchingMap` and `relativeLatchingMap`.

A diagram satisfies `HomotopicalAlgebra.ReedyStructure.IsReedyCofibrant` if each of its latching
maps is a cofibration, and `IsReedyFibrant` if each of its matching maps is a fibration.
-/

universe w v u v' u'

open CategoryTheory Limits
open Opposite Simplicial

/-- The covariant weight given by the boundary of the `d`-simplex. Its elements at `m` are the
maps `⦋d⦌ ⟶ m` which fail to be monomorphisms. -/
def SimplexCategory.latchingWeight (d : ℕ) :
    Subfunctor (coyoneda.obj (op ⦋d⦌)) where
  obj m := {s | ¬ Mono (C := SimplexCategory) (X := ⦋d⦌) (Y := m) s}
  map p s hs := fun hsp ↦ hs <| by
    haveI : Mono (s ≫ p) := hsp
    exact mono_of_mono s p

namespace CategoryTheory

namespace SimplicialObject

variable {A : Type u'} [Category.{v'} A]

/-- The `d`-th matching object of `S`: its weighted limit, with the boundary of the `d`-simplex
as weight. -/
noncomputable abbrev matchingObject (d : ℕ) (S : SimplicialObject A)
    [HasWeightedLimit (∂Δ[d] : SSet.{0}) S] : A :=
  Functor.weightedLimObjObj (∂Δ[d] : SSet.{0}) S

/-- The map from the `d`-simplices of `S` to the matching object. A simplex of the boundary
corresponds to a map into `⦋d⦌`, and the component there is `S` applied to that map. -/
noncomputable def matchingMap (d : ℕ) (S : SimplicialObject A)
    [HasWeightedLimit (∂Δ[d] : SSet.{0}) S] : S.obj (op ⦋d⦌) ⟶ matchingObject d S :=
  (Functor.isLimitWeightedLimCone (∂Δ[d] : SSet.{0}) S).lift
    (fun _ t ↦ S.map (SSet.stdSimplex.objEquiv t.val).op)
    (fun _ _ _ _ ↦ by exact (S.map_comp _ _).symm)

/-- The weight for simplicial objects obtained from the covariant boundary of the `d`-simplex by
regarding it as a functor on the double opposite of the simplex category. -/
abbrev latchingWeight (d : ℕ) : SimplexCategoryᵒᵖᵒᵖ ⥤ Type :=
  unopUnop SimplexCategory ⋙
    (SimplexCategory.latchingWeight d).toFunctor

/-- The `d`-th latching object of `S`: its weighted colimit, with the covariant boundary of the
`d`-simplex as weight. -/
noncomputable abbrev latchingObject (d : ℕ) (S : SimplicialObject A)
    [HasWeightedColimit (latchingWeight d) S] : A :=
  Functor.weightedColimObjObj (latchingWeight d) S

/-- The map from the latching object to the `d`-simplices of `S`. The component at a map out of
`⦋d⦌` that is not a monomorphism is `S` applied to that map. -/
noncomputable def latchingMap (d : ℕ) (S : SimplicialObject A)
    [HasWeightedColimit (latchingWeight d) S] : latchingObject d S ⟶ S.obj (op ⦋d⦌) :=
  Quiver.Hom.unop <|
    (Functor.isLimitWeightedLimCone (latchingWeight d) S.op).lift
      (Z := op (S.obj (op ⦋d⦌)))
      (fun _ t ↦ Quiver.Hom.op (S.map t.val.op))
      (fun _ _ _ _ ↦ by exact congrArg Quiver.Hom.op (S.map_comp _ _).symm)

end SimplicialObject

end CategoryTheory

namespace HomotopicalAlgebra

namespace ReedyStructure

variable {K : Type u} [Category.{v} K]
  {P Q : MorphismProperty K} [P.IsMultiplicative] [Q.IsMultiplicative]
  {β : Type w} [LinearOrder β] [OrderBot β]
  [SuccOrder β] [WellFoundedLT β] (R : ReedyStructure P Q β)

/-- The domain functor from the latching category at `a` to `K`. -/
abbrev latchingForget (a : K) :
    R.LatchingCategory a ⥤ K :=
  (ObjectProperty.ι _ ⋙ Over.forget _) ⋙
    wideSubcategoryInclusion Q

/-- The codomain functor from the matching category at `a` to `K`. -/
abbrev matchingForget (a : K) :
    R.MatchingCategory a ⥤ K :=
  (ObjectProperty.ι _ ⋙ Under.forget _) ⋙
    wideSubcategoryInclusion P

variable {B : Type u'} [Category.{v'} B]

/-- The latching map of `F` at `a`. Its source is the colimit of `F` over the latching category,
and on the summand of a map into `a` it is `F` applied to that map. -/
noncomputable def latchingMap (F : K ⥤ B) (a : K)
    [HasColimit (R.latchingForget a ⋙ F)] : colimit (R.latchingForget a ⋙ F) ⟶ F.obj a :=
  colimit.desc (R.latchingForget a ⋙ F)
    { pt := F.obj a
      ι := ((wideSubcategoryInclusion Q ⋙ F).mapCocone ((Over.forgetCocone _).whisker
        (ObjectProperty.ι _))).ι }

/-- The matching map of `F` at `a`. Its target is the limit of `F` over the matching category,
and its projection to the factor of a map out of `a` is `F` applied to that map. -/
noncomputable def matchingMap (F : K ⥤ B) (a : K)
    [HasLimit (R.matchingForget a ⋙ F)] : F.obj a ⟶ limit (R.matchingForget a ⋙ F) :=
  limit.lift (R.matchingForget a ⋙ F)
    { pt := F.obj a
      π := ((wideSubcategoryInclusion P ⋙ F).mapCone ((Under.forgetCone _).whisker
        (ObjectProperty.ι _))).π }

/-- The relative latching map at `a` of a transformation `η : F ⟶ G`. Its source is the pushout
of two maps out of the latching object of `F`: the latching map, and the map to the latching
object of `G` that `η` induces. -/
noncomputable def relativeLatchingMap {F G : K ⥤ B} (a : K) (η : F ⟶ G)
    [HasColimit (R.latchingForget a ⋙ F)] [HasColimit (R.latchingForget a ⋙ G)]
    [HasPushout (R.latchingMap F a)
      (colimMap (Functor.whiskerLeft (R.latchingForget a) η))] :
    pushout (R.latchingMap F a)
      (colimMap (Functor.whiskerLeft (R.latchingForget a) η)) ⟶ G.obj a :=
  pushout.desc (η.app a) (R.latchingMap G a) <| by
    apply colimit.hom_ext
    intro b
    simp only [ι_colimMap_assoc, colimit.ι_desc, colimit.ι_desc_assoc, latchingMap]
    have square := η.naturality b.obj.hom.hom
    exact square

/-- The relative matching map at `a` of a transformation `η : F ⟶ G`. Its target is the pullback
of two maps into the matching object of `G`: the map from the matching object of `F` that `η`
induces, and the matching map. -/
noncomputable def relativeMatchingMap {F G : K ⥤ B} (a : K) (η : F ⟶ G)
    [HasLimit (R.matchingForget a ⋙ F)] [HasLimit (R.matchingForget a ⋙ G)]
    [HasPullback (limMap (Functor.whiskerLeft (R.matchingForget a) η))
      (R.matchingMap G a)] :
    F.obj a ⟶
      pullback (limMap (Functor.whiskerLeft (R.matchingForget a) η)) (R.matchingMap G a) :=
  pullback.lift (R.matchingMap F a) (η.app a) <| by
    apply limit.hom_ext
    intro b
    simp only [limMap_π, limit.lift_π, limit.lift_π_assoc, Category.assoc, matchingMap]
    have square := η.naturality b.obj.hom.hom
    exact square

/-- Reedy cofibrancy of a diagram: the latching map at every object is a cofibration. -/
def IsReedyCofibrant (F : K ⥤ B)
    [CategoryWithCofibrations B] [∀ a, HasColimit (R.latchingForget a ⋙ F)] : Prop :=
  ∀ b : K, cofibrations B (R.latchingMap F b)

/-- Reedy fibrancy of a diagram: the matching map at every object is a fibration. -/
def IsReedyFibrant (F : K ⥤ B)
    [CategoryWithFibrations B] [∀ a, HasLimit (R.matchingForget a ⋙ F)] : Prop :=
  ∀ b : K, fibrations B (R.matchingMap F b)

end ReedyStructure

end HomotopicalAlgebra
