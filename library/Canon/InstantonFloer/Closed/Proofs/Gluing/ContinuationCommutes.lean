/-
Continuation maps of regular data commute with the differentials.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.HomotopySplicedTheory
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexOneTangents
import Canon.InstantonFloer.Closed.Proofs.Gluing.ModuliComm

/-!
# The chain map law of continuation

Regular data between admissible perturbations have the spliced switch theories of a trajectory
before and after them and curves along the positive tangents of their moduli spaces of index one.
So their continuation maps commute with the differentials where the ends have switch theories.

## Main results

* `FarTopology.InstantonClosed.continuationMap_comm_of_switchTheory`: the chain map law.
-/

open scoped Manifold ContDiff
open InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **The continuation map of regular data between admissible perturbations is a chain map**,
given the switch theories of the two perturbations. -/
theorem continuationMap_comm_of_switchTheory (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π') (H : Homotopy P π P' π')
    (hreg : H.IsRegular) (d : OrientationData P π) (d' : OrientationData P' π')
    (hS : HasSwitchTheory P π) (hS' : HasSwitchTheory P' π') :
    H.continuationMap d d' ∘ₗ differential d = differential d' ∘ₗ H.continuationMap d d' :=
  continuationMap_comm_of_curves_of_splices hM hπ hπ' H hreg d d' hS hS'
    (hasSplicedSwitchTheory_hessian_homotopy H hπ hπ')
    (hasSplicedSwitchTheory_homotopy_hessian H hπ hπ')
    fun _ _ x => exists_positiveCurve hM hπ hπ' hreg hS' x

end FarTopology.InstantonClosed

end
