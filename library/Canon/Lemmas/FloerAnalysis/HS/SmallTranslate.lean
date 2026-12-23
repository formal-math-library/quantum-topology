/-
Small translates of an embedded circle on a Riemann surface.
-/
import Canon.Lemmas.FloerAnalysis.HS.CircleBand
import Canon.Lemmas.Manifold.Orientation.Transport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Small translates of a circle

In band coordinates about a circle the graphs of periodic functions are embedded circles near
it; those of small waves are the small translates of the circle.

## Main results

* `FloerAnalysis.graphCurve_spec`: the graph of a periodic function in band coordinates is an
  embedded circle.
* `FloerAnalysis.exists_smul_of_signedArea_eq_zero`: vectors of zero signed area are parallel.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {γ : ℝ → S} {G : ℝ × ℝ → S}

/-- Two complex numbers with zero signed area are proportional, if the first is not zero. -/
theorem exists_smul_of_signedArea_eq_zero {u v : ℂ} (hu : u ≠ 0) (h : signedArea u v = 0) :
    ∃ c : ℝ, v = c • u := by
  have hn : u.re * u.re + u.im * u.im ≠ 0 := by
    rw [← Complex.normSq_apply]; exact Complex.normSq_pos.2 hu |>.ne'
  refine ⟨(u.re * v.re + u.im * v.im) / (u.re * u.re + u.im * u.im), ?_⟩
  unfold signedArea at h
  apply Complex.ext
  · rw [Complex.smul_re, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hn]
    linear_combination -u.im * h
  · rw [Complex.smul_im, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hn]
    linear_combination u.re * h

omit [RiemannSurface S] in
/-- **Graphs in band coordinates are embedded circles.**  If `G` is a band map and `h` a smooth
periodic function with values in `(-1, 1)`, the curve `s ↦ G (s, h s)` is smooth, periodic, has
non-zero velocity and is injective up to the period. -/
theorem graphCurve_spec (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G)
    (hGper : ∀ s t, G (s + 2 * Real.pi, t) = G (s, t))
    (hGloc : ∀ p : ℝ × ℝ, |p.2| < 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G p)
    (hGinj : ∀ p q : ℝ × ℝ, |p.2| < 1 → |q.2| < 1 → G p = G q →
      p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi))
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hhper : Periodic h (2 * Real.pi))
    (hsmall : ∀ s, |h s| < 1) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun s => G (s, h s)) ∧
      Periodic (fun s => G (s, h s)) (2 * Real.pi) ∧
      (∀ s, curveVelocity (fun u => G (u, h u)) s ≠ 0) ∧
      ∀ s t, G (s, h s) = G (t, h t) → ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  refine ⟨hG.comp (ContDiff.contMDiff (contDiff_id.prodMk hh)),
    fun s => by simp only [hhper s, hGper], fun s hs => ?_,
    fun s t hst => (hGinj _ _ (hsmall s) (hsmall t) hst).2⟩
  have hlin : HasFDerivAt (fun u => (u, h u))
      ((ContinuousLinearMap.id ℝ ℝ).prod (fderiv ℝ h s)) s :=
    (hasFDerivAt_id s).prodMk ((hh.differentiable (by simp)) s).hasFDerivAt
  have hc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (G ∘ fun u => (u, h u)) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (s, h s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u => (u, h u)) s (1 : ℝ)) :=
    mfderiv_comp_apply s (hG.mdifferentiableAt (by simp)) hlin.hasMFDerivAt.mdifferentiableAt _
  rw [hlin.hasMFDerivAt.mfderiv] at hc
  set A : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (s, h s) with hA
  have hinjA : Injective A :=
    ((hGloc (s, h s) (hsmall s)).bijective_mfderiv (by simp)).1
  have h0 : A ((1 : ℝ), fderiv ℝ h s 1) = 0 := hc.symm.trans hs
  have := hinjA (h0.trans (map_zero A).symm)
  simpa using congrArg Prod.fst this

end FloerAnalysis

end
