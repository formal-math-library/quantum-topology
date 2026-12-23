/-
A nice admissible pointed Heegaard diagram of a closed oriented three-manifold.
-/
import Canon.Bridge.Proofs.Heegaard.Diagram
import Canon.Bridge.Proofs.Heegaard.SmallModel
import Canon.Manifold3.PointedHeegaardDiagram
import Canon.Other.Proofs.Floer.Heegaard.Diagram.Proofs

/-!
# A nice admissible diagram of a manifold

## Main results

* `Bridge.exists_isPointedHeegaardDiagram_isNiceDiagram`: a closed connected oriented
  three-manifold has a pointed Heegaard diagram that is nice and admissible.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Bridge

open Canon.Floer.Heegaard

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- A closed connected oriented three-manifold has a nice admissible pointed Heegaard diagram. -/
theorem exists_isPointedHeegaardDiagram_isNiceDiagram {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (g k : ℕ) (H₁ H₂ : Set M) (α β : Fin (g + k - 1) → Circle → M) (w : Fin k → M),
      Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β w ∧
        Manifold3.IsNiceDiagram (H₁ ∩ H₂) α β (range w) ∧
        Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w) := by
  obtain ⟨N, ⟨Φ⟩⟩ := exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace N.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  obtain ⟨H, hM, hn, ha⟩ := (exists_nice_admissible_diagram_proved N).1
  obtain ⟨H₁, H₂, α, β, ι, hι, hr, hα, hβ, hD⟩ :=
    H.exists_isPointedHeegaardDiagram Φ.toHomeomorph hM
  have hA : Manifold3.circleSet α = ι '' H.curves.alphaUnion := by
    rw [CurveSystem.alphaUnion, image_iUnion]
    exact iUnion_congr hα
  have hB : Manifold3.circleSet β = ι '' H.curves.betaUnion := by
    rw [CurveSystem.betaUnion, image_iUnion]
    exact iUnion_congr hβ
  refine ⟨H.genus, H.numBasepoints, H₁, H₂, α, β, _, hD, ?_, ?_⟩
  · rw [← hr, range_comp]
    exact CurveSystem.isNiceDiagram_of_isNice hι H.isTransverse H.finite_crossings hn hA hB
      Subset.rfl
  · rw [← hr, range_comp]
    exact CurveSystem.isAdmissibleDiagram_of_isAdmissible hι H.isTransverse ha hA hB Subset.rfl

end Bridge

end
