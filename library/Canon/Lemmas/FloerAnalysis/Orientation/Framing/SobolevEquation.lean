/-
The linearised equation of holomorphic strips between Sobolev spaces, written out.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.Coefficients
import Canon.Lemmas.FloerAnalysis.TR.StripEquation
import Canon.Lemmas.FloerAnalysis.TR.StructureGauge

/-!
# The linearised equation between Sobolev spaces

## Main results

* `FloerAnalysis.Orientation.linOperator_lead_eq_iff`: the operator of a representative between
  `W^{1,p}` and `L^p` is that of the linearised equation, almost everywhere on the strip.
-/

open scoped Manifold ContDiff ENNReal
open Set MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {x y : X} {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X}

/-- A section of class `W^{1,p}` has the value `g` under the operator of a representative exactly
when it solves the linearised equation for `g` almost everywhere. -/
theorem linOperator_lead_eq_iff {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ) (ξ : TR.StripSections d p)
    (g : Lp (Fin d → ℂ) p (volume.restrict strip)) :
    TR.linOperator (lead r J) r.potential ξ = g ↔ ∀ᵐ q ∂volume.restrict strip,
      (ξ.1 q).2.1 + r.coframe q (J q.1 (r.map q) (r.frame q (ξ.1 q).2.2)) +
        r.potential q (ξ.1 q).1 = g q := by
  obtain ⟨hA, hB⟩ := hasUniformDerivBounds_coefficients hr hJ
  obtain ⟨CA, -, hCA⟩ := hA.exists_norm_le
  obtain ⟨CB, -, hCB⟩ := hB.exists_norm_le
  have key := TR.linOperator_ae_eq (hA.1 ()).continuousOn (hB.1 ()).continuousOn ⟨max CA CB,
    fun q hq => ⟨(hCA () q hq).trans (le_max_left _ _), (hCB () q hq).trans (le_max_right _ _)⟩⟩ ξ
  exact ⟨fun h => key.symm.trans (h ▸ .rfl), fun h => Lp.ext (key.trans h)⟩

end FloerAnalysis.Orientation
