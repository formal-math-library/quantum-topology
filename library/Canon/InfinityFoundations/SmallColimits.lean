import Canon.AlgebraicTopology.Quasicategory.Colimit
import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram

/-!
# Infinity-categories with all small limits or colimits

Small refers to a universe `w`, which need not be the universe of the simplicial sets.

## Main definitions

* `InfinityCat.HasSmallColimits C`: every small diagram in `C` has a colimit.
* `InfinityCat.HasSmallLimits C`: every small diagram in `C` has a limit.
* `SSet.IsCocomplete C`: another name of `InfinityCat.HasSmallColimits C`.
-/

universe w u

open CategoryTheory Simplicial

namespace InfinityCat

/-- The infinity-category `C` has all small colimits: every map to `C` from a simplicial set
with `w`-small sets of simplices has a colimit cocone.

See more: lurie-htt p.476
Convention: small means w-small and C is any simplicial set, an ∞-category in the source; a colimit is an initial object of the fat cocone space. -/
def HasSmallColimits (C : SSet.{u}) : Prop :=
  ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C),
    ∃ c : (SSet.coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c

/-- The infinity-category `C` has all small limits: every map to `C` from a simplicial set
with `w`-small sets of simplices has a limit cone.

See more: lurie-htt p.482
Convention: small means w-small and C is any simplicial set, an ∞-category in the source; a limit is a terminal object of the fat cone space. -/
def HasSmallLimits (C : SSet.{u}) : Prop :=
  ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C),
    ∃ c : SSet.ConeOver p, SSet.IsLimitOfDiagram p c

end InfinityCat

/-- Another name of `InfinityCat.HasSmallColimits`, used where presentability of differential
graded categories is stated. -/
def SSet.IsCocomplete (X : SSet.{u}) : Prop :=
  InfinityCat.HasSmallColimits.{w} X
