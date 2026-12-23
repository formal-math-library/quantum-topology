/-
The reversed path of a path for the data is one for the data of the interchanged diagram.
-/
import Canon.Lemmas.FloerAnalysis.ISO.DualDiagram

/-!
# The reversed path of a path for the data is one for the data of the interchanged diagram

## Main results

* `FloerAnalysis.Duality.isPath_reversePath`: reversed paths serve the interchanged data.
-/

open Set
open scoped Manifold ContDiff

open HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- The reversed path of a path for the data is one for the data of the interchanged diagram. -/
theorem Duality.isPath_reversePath {D : PointedDiagram} {A : AnalyticData D}
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : A.IsPath J) :
    (Duality.dualData A).IsPath (Duality.reversePath 𝓘(ℝ, Fin D.d → ℂ) J) := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨h₁, h₂, h₃⟩ := hJ
  exact ⟨Duality.isAlmostComplexPath_reversePath _ h₁, fun s hs => h₂ _ (hmem s hs),
    fun s hs => h₃ _ (hmem s hs)⟩

end FloerAnalysis
