import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram

/-!
# Preservation of small limits

A map of infinity-categories preserves small limits when the image of every limit cone over a
small diagram is a limit cone.

## Main definitions

* `InfinityCat.PreservesSmallLimits F`: the map `F` preserves small limits.
-/

universe w u

open CategoryTheory Simplicial

namespace InfinityCat

/-- A map `F : C ⟶ D` of ∞-categories *preserves small limits* if it sends limits to limits: for
every small simplicial set `K`, every diagram `p : K ⟶ C` and every limit cone over `p`, the image
of the cone under `F` is a limit cone over `p ≫ F`.  The apex of the image is the image of the
apex, and its legs are the images of the legs.

The notion is meant for ∞-categories, but it makes sense for a map of any simplicial sets and is
defined for these.  Between ∞-categories the limits of one diagram are equivalent, so it is enough
that `F` sends one limit cone over each small diagram that has a limit to a limit cone.

See more: lurie-htt p.66
Convention: wider than the source, whose C and D are ∞-categories: C and D are any simplicial sets; small means w-small sets of simplices; every limit cone is tested, and a diagram without one is no condition; a cone is a vertex of the fat cone space, which its apex and its legs determine. -/
def PreservesSmallLimits {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
  ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C) (c : SSet.ConeOver p),
    SSet.IsLimitOfDiagram p c →
      ∃ c' : SSet.ConeOver (p ≫ F), SSet.coneApex c' = F.app _ (SSet.coneApex c) ∧
        SSet.coneLegs c' = ((ihom K).map ((ihom Δ[1]).map F)).app _ (SSet.coneLegs c) ∧
        SSet.IsLimitOfDiagram (p ≫ F) c'

end InfinityCat
