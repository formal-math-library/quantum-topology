import Canon.CobordismLurie.LiftedTopologicalEquivariant
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.AnyUniverse.Lifted

/-!
# Passage to singular complexes into a space of any universe is a weak equivalence

For a principal bundle over a small CW complex and a space of any universe on which the group
acts continuously, passage to singular complexes is a weak equivalence from the continuous to the
simplicial equivariant maps.

## Main results

* `CobordismLurie.TopEq.isWeakEquivalence_liftedSingularEquivariantMap`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismLurie.TopEq

attribute [local instance] continuousSMul_ulift

/-- **Passage to singular complexes for a space in any universe** is a weak equivalence out of a
principal bundle over a small CW complex. -/
theorem isWeakEquivalence_liftedSingularEquivariantMap {G P X : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P] [MulAction G P]
    [ContinuousSMul G P] [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)] {π : P → X} (h : IsPrincipalBundle G π) (Y : Type w)
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] :
    IsWeakEquivalence (liftedSingularEquivariantMap G P Y) := by
  have : ContinuousSMul (ULift.{w} G) Y :=
    ⟨(continuous_uliftDown.comp continuous_fst).smul continuous_snd⟩
  exact isWeakEquivalence_liftedTarget (Y := Y) h fun _ _ _ _ => rfl

end CobordismLurie.TopEq
