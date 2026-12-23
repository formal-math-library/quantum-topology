/-
Regular interpolating data between admissible perturbations in the class of every path of frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.SolutionRegularity
import Canon.InstantonFloer.Closed.Proofs.Grading.ExistsRegular

/-!
# Regular data exist in every class of paths of frames

Irreducible solutions between admissible perturbations have regularity models, so data switched
slowly on a path of frames joined to a given one have regular data arbitrarily near them.

* `FarTopology.InstantonClosed.exists_isRegular_joined_perturbationSpace`: the regular data.
-/

open Set InstantonFloer.Closed
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- **Regular interpolating data exist in the class of every path of frames** between admissible
perturbations of two spaces of perturbations. -/
theorem exists_isRegular_joined_perturbationSpace
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (P : PerturbationSpace e)
    {π : P.toPerturbationFamily.Element} (P' : PerturbationSpace e')
    {π' : P'.toPerturbationFamily.Element} (hπ : IsAdmissible P.toPerturbationFamily π)
    (hπ' : IsAdmissible P'.toPerturbationFamily π')
    (H : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π') :
    ∃ K : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π',
      K.IsRegular ∧ AreFramesJoined e e' K.frame H.frame :=
  exists_isRegular_joined_of_isAdmissible hM hπ hπ' univ
    (fun H _ _ _ hB hirr => hasRegularityModel_solutionPiece hM P hπ.2.1 hπ'.2.1 H hB hirr) H

end FarTopology.InstantonClosed

end
