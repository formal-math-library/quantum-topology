import Canon.CobordismLurie.TopologicalEquivariant.Proofs.AnyUniverse.Small
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.HomotopyInverse

/-!
# Continuous and simplicial equivariant maps into a space of any universe

The comparison of continuous and simplicial equivariant maps out of a principal bundle over a
small CW complex holds for targets in every universe.

## Main results

* `CobordismLurie.TopEq.isWeakEquivalence_singularEquivariantMap_ulift_of_isPrincipalBundle`
-/

universe w

open CategoryTheory Simplicial HigherCat

noncomputable section

namespace CobordismLurie.TopEq

attribute [local instance] continuousSMul_ulift

/-- **Passage to singular complexes is a weak equivalence on equivariant maps out of a principal
bundle over a small CW complex, for a target in any universe.** -/
theorem isWeakEquivalence_singularEquivariantMap_ulift_of_isPrincipalBundle {G P X : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P] [TopologicalSpace X]
    [T2Space X] [Topology.CWComplex (Set.univ : Set X)] [MulAction G P] [ContinuousSMul G P]
    {π : P → X} (h : IsPrincipalBundle G π) (Y : Type w) [TopologicalSpace Y]
    [MulAction (ULift.{w} G) Y] [ContinuousSMul (ULift.{w} G) Y] :
    IsWeakEquivalence (singularEquivariantMap (ULift.{w} G) (ULift.{w} P) Y) := by
  refine isWeakEquivalence_singularEquivariantMap_ulift (fun p g g' e => ?_) fun W _ _ _ =>
    isWeakEquivalence_singularEquivariantMap_of_isPrincipalBundle h
  have e' : (g'⁻¹ * g) • p = p := by
    rw [mul_smul, show g • p = g' • p from e, inv_smul_smul]
  exact (inv_mul_eq_one.1 (h.eq_one_of_smul_eq e')).symm

end CobordismLurie.TopEq
