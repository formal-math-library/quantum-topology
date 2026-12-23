/-
The index of the holomorphic discs of a nice diagram that avoid the basepoints.
-/
import Canon.FloerAnalysis.IndexFormula.Proofs
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.NICE.CellsIndex

/-!
# The index of discs

For any path of nearly symmetric structures a disc whose class avoids the basepoints has a
non-negative domain that vanishes there, of which the index formula gives the index.

## Main results

* `FloerAnalysis.Cells.exists_domain_of_mem_moduliSpace`: the domain with the index formula.
-/

noncomputable section

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.Cells

variable {D : PointedDiagram} (A : AnalyticData D)
  {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {x y : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
  {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hJ : A.IsPath J)
  (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    x.1 y.1 φ)
  (hφ : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ) {μ : ℤ}
  (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)

include A hJ hu hφ hμ

/-- A disc avoiding the basepoints has a non-negative domain, zero at the basepoints, whose
Euler and point measures sum to the index. -/
theorem exists_domain_of_mem_moduliSpace :
    ∃ f : D.Surface → ℤ, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) ∧ (∀ m, f (D.w m) = 0) ∧
      (μ : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f +
        pointMeasure (range ∘ D.lower) (range ∘ D.upper) f x.1 +
        pointMeasure (range ∘ D.lower) (range ∘ D.upper) f y.1 := by
  obtain ⟨K, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨f, hf, hpos⟩ := exists_nonneg_isDomain (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV hJ.2.1 hu
  exact ⟨f, hf, hpos, fun m => (hφ m _).1 ((hf _ (range_w_subset_off D ⟨m, rfl⟩) _).2 rfl),
    (existsUnique_isMaslovIndex_and_index_formula_proved D x y φ).2.2 μ f hμ hf⟩

end FloerAnalysis.Cells
