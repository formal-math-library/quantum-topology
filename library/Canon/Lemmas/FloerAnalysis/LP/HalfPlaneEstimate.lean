import Canon.Lemmas.FloerAnalysis.LP.PlaneEstimate
import Canon.Lemmas.FloerAnalysis.LP.Reflection

/-!
# The half plane estimate with real edge values

For maps into `ℂ^d` that are real on the edge `s = 0`, the derivative on the half plane `0 < s` is
bounded in `L^p`, `2 ≤ p < ∞`, by `∂ₛ + i ∂ₜ`.  This is the hypothesis of the strip estimate.
-/

open MeasureTheory Complex
open scoped NNReal ENNReal ContDiff

noncomputable section

namespace FloerAnalysis.LP

variable {d : ℕ}

/-- Conjugation of every coordinate of `ℂ^d` is isometric, anticommutes with `i` and fixes exactly
the real vectors. -/
lemma exists_conj_pi (d : ℕ) : ∃ σ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (∀ x, ‖σ x‖ = ‖x‖) ∧
    (∀ x, σ (I • x) = -(I • σ x)) ∧ ∀ x, σ x = x ↔ ∀ k, (x k).im = 0 := by
  refine ⟨ContinuousLinearMap.pi fun k => (conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj k),
    fun x => ?_, fun x => ?_, fun x => ?_⟩
  · simp [Pi.norm_def]
  · ext k; simp
  · exact funext_iff.trans (forall_congr' fun k => conj_eq_iff_im)

/-- **The half plane estimate** for continuously differentiable maps of compact support into `ℂ^d`
with real values on the edge. -/
theorem exists_eLpNorm_fderiv_halfPlane_le {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ⊤) (d : ℕ) :
    ∃ C : ℝ≥0, ∀ v : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ 1 v → HasCompactSupport v →
      (∀ t, v (0, t) ∈ {x : Fin d → ℂ | ∀ k, (x k).im = 0}) →
      eLpNorm (fderiv ℝ v) p (volume.restrict {z | 0 < z.1}) ≤
        C * eLpNorm (fun z => fderiv ℝ v z (1, 0) + I • fderiv ℝ v z (0, 1)) p
          (volume.restrict {z | 0 < z.1}) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_fderiv_le_prod hp hp' d
  obtain ⟨σ, hσn, hσI, hσfix⟩ := exists_conj_pi d
  refine ⟨2 * C, fun v hv hvs hb => ?_⟩
  obtain ⟨K, hK⟩ := hv.lipschitzWith_of_hasCompactSupport hvs one_ne_zero
  exact eLpNorm_fderiv_halfPlane_le (I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) σ hσn
    (fun x => by simp [hσI]) (one_le_two.trans hp) hp' (fun f hf hfs => by simpa using hC f hf hfs)
    hK.lipschitzOnWith hvs fun t => (hσfix _).2 (hb t)

end FloerAnalysis.LP
