import Canon.AlgebraicTopology.Quasicategory.Colimit
import Mathlib.SetTheory.Cardinal.HasCardinalLT

/-!
# Colimits of diagrams with fewer than `κ` cells

A simplicial set is `κ`-small if it has fewer than `κ` nondegenerate simplices.

## Main definitions

* `InfinityCat.HasCardinalColimits κ C`: every `κ`-small diagram in `C` has a colimit.
-/

universe w u

open CategoryTheory Simplicial

namespace InfinityCat

/-- The infinity-category `C` admits `κ`-small colimits: every map to `C` from a simplicial set
with fewer than `κ` nondegenerate simplices has a colimit cocone.

See more: lurie-htt p.476
Convention: κ-small means fewer than κ nondegenerate simplices; κ is any cardinal and C any simplicial set, a regular cardinal and an ∞-category in the source; a colimit is an initial object of the fat cocone space. -/
def HasCardinalColimits (κ : Cardinal.{w}) (C : SSet.{u}) : Prop :=
  ∀ K : SSet.{u}, HasCardinalLT (Σ n, K.nonDegenerate n) κ → ∀ p : K ⟶ C,
    ∃ c : (SSet.coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c

end InfinityCat
