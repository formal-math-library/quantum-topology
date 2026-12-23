/-
Coherent orientation systems of Heegaard diagrams.
-/
import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Nonempty
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Diagram
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming

/-!
# Orientations of Heegaard diagrams

The nearly symmetric paths of the data of a diagram are tamed for its tori and the tori are
framed, so every diagram has a coherent system of orientations.

## Main results

* `HeegaardFloer.AnalyticDiagram.nonempty_orientations`: coherent systems of orientations exist.
-/

open scoped Manifold ContDiff
open Set FloerAnalysis.Orientation

namespace HeegaardFloer.AnalyticDiagram

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **Coherent systems of orientations exist** for every diagram. -/
theorem nonempty_orientations (D : AnalyticDiagram o) : Nonempty D.Orientations := by
  obtain ⟨F, hF⟩ := exists_framedTori_of_analyticDiagram D
  exact nonempty_coherentOrientation hF fun _ hJ => D.isTamedPath hJ

end HeegaardFloer.AnalyticDiagram
