/-
Admissible singly pointed diagrams of manifolds from flows.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.DiagramExistence
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.ManifoldExistence

/-!
# Admissible singly pointed diagrams from flows

A flow of positive genus on a closed oriented three-manifold gives a singly pointed diagram of
the manifold that is admissible for every `Spin^c` structure: the nice diagram of the flow.

## Main results

* `FloerAnalysis.Diag.exists_isDiagramOf_of_flow`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

open Canon

/-- A flow of positive genus gives an admissible singly pointed diagram of every manifold
diffeomorphic to that of the flow, of the genus of the flow. -/
theorem exists_isDiagramOf_of_flow {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier]
    (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (F : HeegaardFlow N) (hg : 0 < (F.zeros 1).card) :
    ∃ D : PointedDiagram,
      D.k = 1 ∧ D.genus = (F.zeros 1).card ∧ D.IsDiagramOf o ∧ D.IsAdmissible := by
  obtain ⟨g, X, _, _, _, _, _, _, oX, C, H₁, H₂, a, b, w, rfl, h, -, hA⟩ :=
    exists_smoothDiagram_admissible_of_flow o Φ F
  exact h.exists_isDiagramOf hg hA

end FloerAnalysis.Diag

end
