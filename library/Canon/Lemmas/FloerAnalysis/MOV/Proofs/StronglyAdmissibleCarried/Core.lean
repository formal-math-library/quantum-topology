/-
Carrying along an isotopy keeps strong admissibility of stages.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SideDiagrams

/-!
# The circles of a stage are embedded

* `FloerAnalysis.MOV.Stage.isEmbedding_map_circle`: the circles of a stage are embedded in the
  manifold.
-/

open scoped Manifold ContDiff
open Set Function Topology

noncomputable section

namespace FloerAnalysis.MOV.Stage

variable {M : Canon.ClosedOrientedManifold 3} {A B : Stage M}
  {o : Manifold.Orientation (𝓡 3) M.carrier}

/-- The circles of a stage are embedded in the manifold. -/
theorem isEmbedding_map_circle (A : Stage M) {γ : Circle → A.diagram.Surface}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) : IsEmbedding (A.map ∘ γ) :=
  A.placed.isEmbedding.comp hγ.isEmbedding

end FloerAnalysis.MOV.Stage

end
