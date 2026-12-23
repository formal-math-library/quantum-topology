import Canon.Lemmas.FloerAnalysis.LP.HalfPlaneEstimate
import Canon.Lemmas.FloerAnalysis.LP.ReflectionWeak
import Canon.Lemmas.FloerAnalysis.LP.WeakRegularity

/-!
# The half plane estimate for weak derivatives and real edge values

For maps into `ℂ^d` continuous on the closed half plane `0 ≤ s`, with weak partial derivatives in
`L^p` and real on the edge, these are bounded in `L^p` by `∂ₛ + i ∂ₜ`.
-/

open MeasureTheory Complex Set
open scoped NNReal ENNReal

noncomputable section

namespace FloerAnalysis.LP

/-- **The half plane estimate** for maps with weak partial derivatives and real edge values. -/
theorem exists_eLpNorm_weakPartials_halfPlane_le {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ⊤) (d : ℕ) :
    ∃ C : ℝ≥0, ∀ v v₁ v₂ : ℝ × ℝ → Fin d → ℂ, ContinuousOn v (Ici (0 : ℝ) ×ˢ univ) →
      MemLp v p (volume.restrict (Ici (0 : ℝ) ×ˢ univ)) →
      MemLp v₁ p (volume.restrict (Ici (0 : ℝ) ×ˢ univ)) →
      MemLp v₂ p (volume.restrict (Ici (0 : ℝ) ×ˢ univ)) →
      HasWeakPartial (Ici (0 : ℝ) ×ˢ univ) (1, 0) v v₁ →
      HasWeakPartial (Ici (0 : ℝ) ×ˢ univ) (0, 1) v v₂ →
      (∀ t, v (0, t) ∈ {x : Fin d → ℂ | ∀ k, (x k).im = 0}) →
      eLpNorm (fun x => (v₁ x, v₂ x)) p (volume.restrict (Ici (0 : ℝ) ×ˢ univ)) ≤
        C * eLpNorm (fun x => v₁ x + I • v₂ x) p (volume.restrict (Ici (0 : ℝ) ×ˢ univ)) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_weakPartials_le hp hp' d
  obtain ⟨σ, hσn, hσI, hσfix⟩ := exists_conj_pi d
  refine ⟨2 * C, fun v v₁ v₂ hv hv₀ hv₁ hv₂ h₁ h₂ hb => ?_⟩
  simpa using eLpNorm_weakPartial_halfPlane_le (I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) σ hσn
    (fun x => by simp [hσI]) (one_le_two.trans hp) (C := C)
    (fun u a b hu ha hb h₁' h₂' => by simpa using hC u a b hu ha hb h₁' h₂')
    hv hv₀ hv₁ hv₂ h₁ h₂ fun t => (hσfix _).2 (hb t)

end FloerAnalysis.LP
