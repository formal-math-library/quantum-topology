import Canon.InfinityCat.CechNerve
import Canon.InfinityCat.OppositeEdge
import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic

/-!
# Augmented Čech nerves in an ∞-category

The power functor of an object `f : c → d` of the slice of an ∞-category `D` over `d` also has a
value at the empty set, the final object `d` of the slice.  Restricting it along the functor from
the augmented simplex category to finite sets gives the Čech nerve of `f` together with its
augmentation to `d`.  An augmented cosimplicial object of `D` is an augmented Čech conerve of a
morphism when its opposite is an augmented Čech nerve in `D.op`.

## Main definitions

* `InfinityCat.augmentedSimplicialPower F`: the augmented simplicial object of a functor `F` on
  finite sets.
* `InfinityCat.IsAugmentedCechNerve f X`: the augmented simplicial object `X` is an augmented
  Čech nerve of `f`.
* `InfinityCat.oppositeAugmentedObject X`: the augmented simplicial object of `D.op` given by an
  augmented cosimplicial object `X` of `D`.
* `InfinityCat.IsAugmentedCechConerve f X`: the augmented cosimplicial object `X` is an augmented
  Čech conerve of `f`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- The functor from the augmented simplex category to finite sets that extends `[k] ↦ {0, …, k}`
by sending the initial object to the empty set. -/
def augmentedSimplexToFin : AugmentedSimplexCategory ⥤ FintypeCat.Skeleton.{u} :=
  WithInitial.lift simplexToFin (Z := FintypeCat.Skeleton.mk 0)
    (fun _ i ↦ i.down.elim0) (fun _ _ _ ↦ funext fun i ↦ i.down.elim0)

variable {C D : SSet.{u}}

/-- The augmented simplicial object of an ∞-category `C` associated to a functor `F` out of the
opposite of the category of finite sets: `F` after the opposite of `augmentedSimplexToFin`. -/
def augmentedSimplicialPower (F : nerve FintypeCat.Skeleton.{u}ᵒᵖ ⟶ C) :
    nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ) ⟶ C :=
  nerveMap (AsSmall.down ⋙ augmentedSimplexToFin.op) ≫ F

/-- For a morphism `f` from `c` to `d` of an ∞-category `D`, an augmented simplicial object `X` of
`D` is an augmented Čech nerve of `f` when the slice of `D` over `d` has a power functor `F` of
the object `f` such that `X` is equivalent to the augmented simplicial object of `F` followed by
the projection of the slice to `D`.  Its value at `[k]` is then the `(k + 1)`-fold fibre product
of `c` over `d` and its value at the empty set is `d`.

See more: lurie-htt p.561
See more: gaitsgory-rozenblyum-vol1 p.149
Convention: the slice over an object is the fat slice, whose objects over `c` are the edges from `c` to `d`; the nerve is determined up to equivalence, so this is a property of `X`; `D` may be any simplicial set, the ∞-categories with fibre products being the quasicategories in which Čech nerves exist. -/
def IsAugmentedCechNerve {c d : D _⦋0⦌} (f : Edge c d)
    (X : nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ) ⟶ D) : Prop :=
  ∃ F : nerve FintypeCat.Skeleton.{u}ᵒᵖ ⟶ altSliceOver (yonedaEquiv.symm d),
    IsPowerFunctor (altSliceOver.coneVertex d f.edge f.tgt_eq) F ∧
      AreNaturallyEquivalent
        (augmentedSimplicialPower F ≫ altSliceOver.forget (yonedaEquiv.symm d)) X

/-- The augmented simplicial object of `D.op` given by an augmented cosimplicial object of `D`. -/
def oppositeAugmentedObject (X : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ D) :
    nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ) ⟶ D.op :=
  nerveReverseAlong (AsSmall.down ⋙ AsSmall.up.op) ≫ opFunctor.map X

/-- For a morphism `f` from `a` to `b` of an ∞-category `D`, an augmented cosimplicial object `X`
of `D` is an augmented Čech conerve of `f` when it is, read in the opposite ∞-category, an
augmented Čech nerve of `f`.  Its value at `[n]` is then the `(n + 1)`-fold coproduct of `b` under
`a`; for algebras this is the `(n + 1)`-fold tensor power of `b` over `a`.

See more: lurie-htt p.561
See more: gaitsgory-rozenblyum-vol1 p.149
Convention: the dual of the Čech nerve, with values in `D` itself; `D` may be any simplicial set, the ∞-categories with pushouts being the quasicategories in which conerves exist. -/
def IsAugmentedCechConerve {a b : D _⦋0⦌} (f : Edge a b)
    (X : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ D) : Prop :=
  IsAugmentedCechNerve (opEdge f) (oppositeAugmentedObject X)

end InfinityCat
