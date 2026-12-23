/-
Analytic diagrams from smooth diagrams.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.Diag.SphereThroughGenerator
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.ManifoldExistence
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AnalyticDiagramExists.Core

/-!
# Analytic diagrams exist

A smooth singly pointed diagram has a diagram with analytic data over it: a generic complex
structure on its surface, marked points in every region, a set about the diagonal whose closure
misses the tori and a Hermitian metric.  Genus zero is included.  So every closed connected
oriented three-manifold has an admissible analytic diagram.

## Main results

* `FloerAnalysis.Diag.IsSmoothDiagram.exists_analyticDiagram_over`: the analytic diagram, with the
  same handlebodies, circles and basepoint in the manifold.
* `FloerAnalysis.Diag.IsSmoothDiagram.exists_analyticDiagram`: it is admissible when the smooth
  diagram is.
* `FloerAnalysis.Diag.exists_analyticDiagram_isAdmissible`: every closed connected oriented
  three-manifold has an admissible analytic diagram.
-/

open Set Function Filter Topology

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag.IsSmoothDiagram

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {g k : ℕ} {oX : Manifold.Orientation (𝓡 2) X}
  {C : X × ℝ → M} {H₁ H₂ : Set M}

end FloerAnalysis.Diag.IsSmoothDiagram

namespace FloerAnalysis.Diag

/-- Every closed connected oriented three-manifold has an admissible pointed Heegaard diagram with
a generic complex structure and data for nearly symmetric almost complex structures. -/
theorem exists_analyticDiagram_isAdmissible {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ D : HeegaardFloer.AnalyticDiagram o, D.IsAdmissible := by
  obtain ⟨g, X, tX, cX, mX, hc, h2, hconn, oX, C, H₁, H₂, a, b, w, h, -, hA⟩ :=
    exists_smoothDiagram_admissible o
  obtain ⟨D, -, hD, -⟩ := h.exists_analyticDiagram hA
  exact ⟨D, hD⟩

end FloerAnalysis.Diag

end
