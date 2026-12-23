/-
A property of paths that is true always holds for generic paths.
-/
import Canon.Lemmas.FloerAnalysis.ISO.PairDomains
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity

/-!
# A property of paths that is true always holds for generic paths

## Main results

* `FloerAnalysis.HS.holdsForGenericPath_of_forall`: a property of paths that is true always holds
  for generic paths.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct Topology
open HeegaardFloer Set

namespace FloerAnalysis.HS

variable {Q : MultiDiagram 4}

/-- A property of paths that is true always holds for generic paths. -/
theorem holdsForGenericPath_of_forall {D : PointedDiagram} (data : AnalyticData D)
    {P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (h : ∀ J, P J) : data.HoldsForGenericPath P :=
  ⟨univ, IsGδ.univ, dense_univ, fun J _ => h J.1⟩

end FloerAnalysis.HS
