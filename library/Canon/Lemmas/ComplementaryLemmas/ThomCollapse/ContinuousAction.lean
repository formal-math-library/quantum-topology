/-
Colimits of spaces with a continuous action.
-/
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.CompactOpen

/-!
# Colimits of spaces with a continuous action

A colimit of spaces with continuous actions of a locally compact group has a continuous action, as
the action is a map from the colimit to the space of maps out of the group.

## Main results

* `ComplementaryLemmas.continuous_colimit_action`
-/

universe v u t

open CategoryTheory Limits

namespace ComplementaryLemmas

/-- The action on a colimit is continuous if the group is locally compact and the actions on the
terms are continuous. -/
theorem continuous_colimit_action {J : Type u} [Category.{v} J] {G : Type t} [Group G]
    [TopologicalSpace G] [LocallyCompactSpace G] (F : J ⥤ Action TopCat.{t} G) [HasColimit F]
    [PreservesColimit F (Action.forget TopCat.{t} G)]
    (hF : ∀ j, Continuous fun q : G × (F.obj j).V => ((F.obj j).ρ q.1).hom q.2) :
    Continuous fun q : G × (colimit F).V => ((colimit F).ρ q.1).hom q.2 := by
  let c : Cocone (F ⋙ Action.forget TopCat.{t} G) :=
    { pt := TopCat.of C(G, (colimit F).V)
      ι :=
        { app j := TopCat.ofHom (ContinuousMap.curry ⟨fun q : (F.obj j).V × G =>
            (colimit.ι F j).hom.hom (((F.obj j).ρ q.2).hom q.1),
              (colimit.ι F j).hom.hom.continuous.comp ((hF j).comp continuous_swap)⟩)
          naturality := fun i j f => by
            ext x
            refine ContinuousMap.ext fun g => ?_
            have h1 : (F.map f).hom.hom (((F.obj i).ρ g).hom x) =
                ((F.obj j).ρ g).hom ((F.map f).hom.hom x) :=
              ConcreteCategory.congr_hom ((F.map f).comm g) x
            have h2 := ConcreteCategory.congr_hom (congrArg Action.Hom.hom (colimit.w F f))
              (((F.obj i).ρ g).hom x)
            exact (congrArg (colimit.ι F j).hom.hom h1.symm).trans h2 } }
  let t := isColimitOfPreserves (Action.forget TopCat.{t} G) (colimit.isColimit F)
  have key (x : (colimit F).V) (g : G) : (t.desc c).hom x g = ((colimit F).ρ g).hom x := by
    obtain ⟨j, y, rfl⟩ := Concrete.isColimit_exists_rep _ t x
    refine (congrArg (fun f : C(G, (colimit F).V) => f g)
      (ConcreteCategory.congr_hom (t.fac c j) y)).trans ?_
    exact ConcreteCategory.congr_hom ((colimit.ι F j).comm g) y
  exact ((ContinuousMap.continuous_uncurry_of_continuous (t.desc c).hom).comp continuous_swap).congr
    fun q => key q.2 q.1

end ComplementaryLemmas
