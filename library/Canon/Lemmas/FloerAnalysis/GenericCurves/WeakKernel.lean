/-
Weak solutions of the linearised equation of a disc.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.AdjointSolutions
import Canon.Lemmas.FloerAnalysis.Transverse.AdjointValue
import Canon.Lemmas.FloerAnalysis.Transverse.WeakKernel

/-!
# The kernel of the linearised equation of a disc

A square-integrable field along a disc that is orthogonal to the values of the adjoint of the
linearised equation is a section in its kernel.

## Main result

* `FloerAnalysis.GenericCurves.exists_linearisation_eq_zero`
-/

open FloerAnalysis.TR HeegaardFloer MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {u : C(closedBall (0 : ℂ) 1, X)}
  {ξ : StripSections d p}

/-- **Weak solutions of the linearised equation** of a disc are in its kernel. -/
theorem exists_linearisation_eq_zero (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hab : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => J) (chartZero Φ fun _ => J))
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u)
    {f : ℝ × ℝ → Fin d → ℂ} (hf : MemLp f 2 (volume.restrict strip))
    (h0 : ∀ w g, Transverse.IsAdjointTest (linearExpr Φ J (CR.rep ξ)) w g →
      ∫ q in strip, g q (f q) = 0) :
    ∃ η : StripSections d p, linearisation Φ J ξ η = 0 ∧ f =ᵐ[volume.restrict strip] CR.rep η := by
  obtain ⟨A, B, hA, hB, hsq, ⟨k, hk⟩, hlin, hD⟩ :=
    exists_linearisation_eq_linOperator hp hp' hJ h hab hsm hends hξ
  rw [hlin]
  exact Transverse.exists_linOperator_eq_zero hp hp' hA hB hsq hk hf fun w g hw =>
    h0 w g (hw.congr hD)

end FloerAnalysis.GenericCurves
