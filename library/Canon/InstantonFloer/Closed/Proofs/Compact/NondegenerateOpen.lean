/-
An open set of non-degenerate perturbations with zero in its closure.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalLimit
import Canon.InstantonFloer.Closed.Proofs.Generic.Nondegenerate

/-!
# Non-degeneracy of all critical points

The critical sets of converging perturbations are compact up to gauge, so on an integral homology
sphere the perturbations all of whose critical points are non-degenerate contain an open set
accumulating at zero.

* `FarTopology.InstantonClosed.exists_isOpen_forall_isNondegenerate`: the open set.
-/

open Set Filter InstantonFloer.Closed
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **On an integral homology sphere non-degeneracy of all critical points holds on an open set of
perturbations with zero in its closure.** -/
theorem exists_isOpen_forall_isNondegenerate (P : PerturbationSpace e)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    ∃ G : Set P.Element, IsOpen G ∧ (0 : P.Element) ∈ closure G ∧
      ∀ π ∈ G, ∀ A ∈ criticalSet P.toPerturbationFamily π,
        IsNondegenerate P.toPerturbationFamily π A :=
  have : ConnectedSpace M := hM.2.2.2.2.1
  exists_isOpen_nondegenerate P hM
    fun π π₀ A hπ hA => exists_subseq_gauge_tendsto P.toPerturbationFamily π π₀ A hπ hA

end FarTopology.InstantonClosed
