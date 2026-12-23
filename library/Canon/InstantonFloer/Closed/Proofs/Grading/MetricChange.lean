/-
Continuation from one metric to another.
-/
import Canon.InstantonFloer.Closed.Proofs.Grading.ExistsRegularProved
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.HomotopicFrame

/-!
# Continuation from one metric to another

Interpolating data run along a path of frames.  Any second metric has an orthonormal frame on a path
that starts at a given frame, so admissible choices for the two metrics are joined by interpolating
data, and near these there are regular ones.

* `FurtherProofs.InstantonDegrees.exists_frame_isRegular`: the frame of the second metric.
-/

open scoped Manifold ContDiff
open InstantonFloer.Closed FarTopology.InstantonClosed

namespace FurtherProofs.InstantonDegrees

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The metric of the frame `f` has an orthonormal frame `f'` which regular interpolating data
join to `e`**, whatever the admissible perturbations at the two ends. -/
theorem exists_frame_isRegular (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (e f : OrientedFrame o) :
    ∃ f' : OrientedFrame o,
      (∀ x, ∃ R ∈ Matrix.orthogonalGroup (Fin 3) ℝ,
        ∀ a, f'.toFun a x = ∑ b, R a b • f.toFun b x) ∧
      ∀ (P : PerturbationSpace e) (π : P.Element) (P' : PerturbationSpace f') (π' : P'.Element),
        IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
        ∃ H : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π', H.IsRegular := by
  obtain ⟨_, _, _, _, _, _⟩ := id hM
  obtain ⟨f', hrot, hjoin⟩ := exists_rotated_frame_nonempty_homotopy e f
  refine ⟨f', fun x => ⟨f.transition f' x, (hrot x).1, fun a => ?_⟩, fun P π P' π' hπ hπ' => ?_⟩
  · exact (Manifold.sum_frameMatrix_smul f.isFrame f'.toFun a x).symm
  · obtain ⟨H⟩ := hjoin P.toPerturbationFamily π P'.toPerturbationFamily π'
    obtain ⟨K, hK, -⟩ := exists_isRegular_joined_perturbationSpace hM P P' hπ hπ' H
    exact ⟨K, hK⟩

end FurtherProofs.InstantonDegrees
