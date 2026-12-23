import Canon.CobordismProgram.Chains.Proofs.OuterClasses

/-!
# The chains are the free adjunction

Into a target with duals every map out of the chains has a universal cap, and maps of straight
walks and caps with a universal cap extend uniquely to all chains.  So the space of maps out of
the chains is that of the straight walk downwards, which is free: maps out of the chains are
values at the index of a left adjoint.

## Main results

* `CobordismProgram.Chains.isWeakEquivalence_precomp_fallClass`: restriction to the straight walk
  downwards.
* `CobordismProgram.Chains.isWeakEquivalence_precomp_fallChain`: evaluation at the left adjoint.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Chains

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Maps out of the chains are those of the straight walk downwards.** -/
theorem isWeakEquivalence_precomp_fallClass (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    Canon.IsWeakEquivalence (mapSpace.precomp fallClass.sub.ι (Local.model C)) :=
  Walls.isWeakEquivalence_precomp_of_capAttach hC hD hasIdleBottom_fallSides isPushout_baseCorner
    isLocal_baseClass (β := (stageClass capStages).sub.ι)
    (extendsOver_chains hC (T := capComponents hC)
      fun _ _ p ↦ capComponents_subset_outerClasses p hC)
    fun f ↦ mk_precomp_cornerMember_mem_capClasses hC hD f

/-- **The chains are the free adjunction**: maps out of them are values at the index of the left
adjoint. -/
theorem isWeakEquivalence_precomp_fallChain (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    Canon.IsWeakEquivalence (mapSpace.precomp (cellHom fallChain) (Local.model C)) := by
  rw [show cellHom fallChain = toFallClass ≫ fallClass.sub.ι from rfl,
    Canon.mapSpace.precomp_comp]
  exact (isWeakEquivalence_precomp_fallClass hC hD).comp
    (isLocal_toFallClass.isWeakEquivalence (Local.isTarget_of_isSymmetricMonoidalComplete hC))

end CobordismProgram.Chains

end
