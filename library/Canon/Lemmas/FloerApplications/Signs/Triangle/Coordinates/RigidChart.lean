/-
Regular solutions of index zero have a bijective linearisation.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.EvalFraming
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularTransport

/-!
# Rigid solutions in their chart families

At a regular triangle whose linearisation is Fredholm of index zero the linearised equation is a
bijection.

## Main results

* `FarFloer.Signs.exists_rigid_chart`: the bijection.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **A regular solution at which the linearisation is Fredholm of index zero** has a bijective
linearisation. -/
theorem exists_rigid_chart (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K) (hp : 2 < p)
    (hp' : p ≠ ⊤) {u : C(closedBall (0 : ℂ) 1, X)}
    (hreg : IsRegularTriangle p K Tα Tβ Tγ x y v u)
    (hfred : ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
      (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ),
      IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R →
      ∀ ξ : Punctured.PuncturedSections d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) u →
        let F := (fderiv ℝ (Punctured.puncturedMap
            (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
            (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
              ((0 : EuclideanSpace ℝ (Fin 0)), ξ)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
            (Punctured.PuncturedSections d isSpaced_zero p))
        F.IsFredholm ∧ F.toLinearMap.index = 0) :
    ∃ Φ Ψ V W ρ R, IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R ∧
      ∃ ξ : Punctured.PuncturedSections d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) u ∧
        Function.Bijective (fderiv ℝ (triangleEquation (p := p) Φ K) ξ) := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, -, hsurj⟩ := hreg
  refine ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, ?_⟩
  rw [(contDiffAt_triangleEquation hS hp hp' hc
    (exists_norm_rep_le_of_isTriangleSection hc hξ)).2]
  obtain ⟨hF, hn⟩ := hfred Φ Ψ V W ρ R hc ξ hξ
  rw [LinearMap.index_of_surjective hsurj] at hn
  have := hF.finite_ker
  exact ⟨LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by exact_mod_cast hn)), hsurj⟩

end FarFloer.Signs

end
