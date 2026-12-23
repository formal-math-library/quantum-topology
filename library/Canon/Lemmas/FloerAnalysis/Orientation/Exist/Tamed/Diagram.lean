/-
The paths of the analytic data of a Heegaard diagram are tamed.
-/
import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric

/-!
# Tamed paths of Heegaard diagrams

The nearly symmetric paths of the data of a diagram are tamed for its two tori.

## Main results

* `HeegaardFloer.AnalyticDiagram.isTamedPath`: the statement.
-/

open scoped Manifold ContDiff
open Set FloerAnalysis.Orientation

namespace HeegaardFloer.AnalyticDiagram

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The paths of a diagram are tamed** for its tori. -/
theorem isTamedPath (D : AnalyticDiagram o)
    {J : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J) :
    IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J := by
  obtain ⟨ha, hb, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have := SmoothEmbedding.isManifold_real D.Surface
  obtain ⟨J₀, ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := D.exists_isNearlySymmetric
  have smooth : ∀ c : Fin (D.genus + 1 - 1) → Circle → D.Surface,
      (∀ k, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (D.inclusion ∘ c k)) →
      ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ) := fun c hc k =>
    (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      D.isDiagram.complexStructure.isEmbedding D.isDiagram.complexStructure.contMDiff
      D.isDiagram.complexStructure.injective_mfderiv (fun _ => rfl) (hc k)).1
  exact isTamedPath_of_isNearlySymmetricPathFor hdiag hg ha hb
    (smooth _ D.isDiagram.lower_isSmoothEmbedding) (smooth _ D.isDiagram.upper_isSmoothEmbedding)
    hVT hJ

end HeegaardFloer.AnalyticDiagram
