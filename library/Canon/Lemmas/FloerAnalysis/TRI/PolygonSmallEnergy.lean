/-
Small energy on small squares for solutions in a chart of a polygon that shows two families.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiagramEnergy
import Canon.Lemmas.FloerAnalysis.CPT.Setting
import Canon.Lemmas.FloerAnalysis.HS.PairData

/-!
# Small squares of a chart of a polygon carry little energy

A chart of a polygon that shows two families of circles is read in the diagram of that pair.  So
solutions there of the equations of fields tamed with one constant, equal to the complex structure
near the diagonal, that miss a neighbourhood of the basepoints, have little energy on small
squares, uniformly in the fields and the solutions.

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_small_energy_solution`: the bound.
-/

open Complex Metric Set MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)

/-- **Small squares of a chart of a polygon carry little energy.** -/
theorem exists_small_energy_solution {i j : Fin n} (hij : i ≠ j) {N : Set D.Surface}
    (hNo : IsOpen N) (hwN : ∀ m, D.w m ∈ N) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) {C₁ δ η : ℝ} (hC₁ : 0 < C₁) (hδ : 0 < δ)
    (hη : 0 < η) :
    ∃ ρ > 0, ∀ (U : Set (ℝ × ℝ))
      (F : ℝ × ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
      (v : ℝ × ℝ → SymmetricProductSpace D.Surface D.d),
      IsStripSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) F U v →
      IsPreconnected (U ∩ Ioo (0 : ℝ) 1 ×ˢ univ) → (∃ q ∈ U, q.1 = 0 ∨ q.1 = 1) →
      (∀ w ∈ U ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∀ p ∈ SymmetricProductSpace.points (v w), p ∉ N) →
      (∀ w ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
        (∀ (x : SymmetricProductSpace D.Surface D.d) (a : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x),
          F w x (F w x a) = -a) ∧
        (∀ x ∈ Δ.nearDiagonal, ∀ a : Fin D.d → ℂ, F w x a = I • a) ∧
        ∀ p : Fin D.d → D.Surface, Function.Injective p → ∀ a b : Fin D.d → ℂ,
          mkDeriv p b = F w (SymmetricProductSpace.mk p) (mkDeriv p a) →
            ∑ k, (Δ.metric.inner (p k) (a k) (a k) + Δ.metric.inner (p k) (b k) (b k)) ≤
              C₁ * ∑ k, Δ.metric.inner (p k) (Complex.I * a k) (b k)) →
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ ρ, closedBall z δ ⊆ U →
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
          ENNReal.ofReal (‖fderiv ℝ (e ∘ v) w‖ ^ 2) ≤ ENNReal.ofReal η := by
  obtain ⟨ρ, hρ, hmain⟩ := (Δ.pairData i j hij).exists_small_energy hNo hwN he hC₁ hδ hη
  refine ⟨ρ, hρ, fun U F v hsol hUc hedge hN hF z hz s hs hzU => ?_⟩
  have heq : ∀ w ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
      planeVel v w (0, 1) = F w (v w) (planeVel v w (1, 0)) := fun w hw =>
    eq_apply_of_add_apply_eq_zero _ ((hF w hw).1 _) (hsol.equation w hw)
  refine hmain hsol.isOpen hUc hedge hsol.contMDiffOn hN hsol.edge_zero hsol.edge_one
    (fun w hw hwV => ?_) (fun w hw => ?_) z hz hzU s hs
  · rw [heq w hw]
    exact (hF w hw).2.1 _ hwV _
  · exact isTamedAt_of_equation (hF w hw).2.2 (heq w hw)

end MultiAnalyticData

end FloerAnalysis
