/-
Smooth curves that run through the points of a curve in an annulus.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.SameWord

/-!
# Smooth curves through the points of a plotted set

A curve in the annulus that is read as a word from top to bottom is near each of its points the
image of a smooth curve with non-zero velocity.
-/

open Set Filter PlanarAlgebra
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

/-- Near every point a curve in the annulus that is read from top to bottom is covered by a smooth
curve with non-zero velocity, which is not horizontal at the marked points. -/
theorem IsPlotted.exists_localCurve {j k : ℕ} {T : Set ℂ} {P : List ℂ} {w : List Entry}
    (h : IsPlotted j k T P w) {p : ℂ} (hp : p ∈ T) :
    ∃ γ : ℝ → ℂ, ContDiff ℝ ∞ γ ∧ γ 0 = p ∧
      (∀ ε > 0, ∀ᶠ q in 𝓝 p, q ∈ T → ∃ t, |t| < ε ∧ γ t = q) ∧ deriv γ 0 ≠ 0 ∧
      (p ∈ frontier (annulus j k) → (deriv γ 0).im ≠ 0) := by
  have hre : ∀ ε > 0, ∀ᶠ z in 𝓝 p, |z.re - p.re| < ε := fun ε hε =>
    Complex.continuous_re.continuousAt.eventually (Metric.ball_mem_nhds _ hε)
  have him : ∀ ε > 0, ∀ᶠ z in 𝓝 p, |z.im - p.im| < ε := fun ε hε =>
    Complex.continuous_im.continuousAt.eventually (Metric.ball_mem_nhds _ hε)
  by_cases hpq : ∃ i : Turn w, p = P.getD i.1 0
  · obtain ⟨i, hi⟩ := hpq
    obtain ⟨hf, -, a, ha⟩ := h.exists_isParabolaAt i
    rw [← hi] at hf ha
    have hx : ContDiff ℝ ∞ fun t => p.re + t := contDiff_const.add contDiff_id
    have hy : ContDiff ℝ ∞ fun t => p.im + opening w i * a (p.re + t) ^ 2 :=
      contDiff_const.add (contDiff_const.mul ((ha.1.contDiff.comp hx).pow 2))
    have hd : deriv (fun t => p.re + t) 0 = 1 := by simp
    refine ⟨fun t => ⟨p.re + t, p.im + opening w i * a (p.re + t) ^ 2⟩, contDiff_mk hx hy, ?_,
      fun ε hε => ?_, fun h0 => ?_, fun h0 => absurd h0 hf⟩
    · simp [ha.2.1]
    · filter_upwards [hre ε hε, ha.2.2] with z h1 h2 hz
      refine ⟨z.re - p.re, h1, ?_⟩
      simp only [add_sub_cancel]
      rw [← h2.1 hz]
    · rw [deriv_mk hx hy, hd] at h0
      exact one_ne_zero (congrArg Complex.re h0)
  · obtain ⟨g, hg, hgp, hgT⟩ := h.exists_graph p hp
      (h.notMem_of_forall_ne hp fun i hi => hpq ⟨i, hi⟩)
    have hx : ContDiff ℝ ∞ fun t => p.im + t := contDiff_const.add contDiff_id
    have hd : deriv (fun t => p.im + t) 0 = 1 := by simp
    have h1 := deriv_mk (hg.comp hx) hx 0
    simp only [Function.comp_apply] at h1
    rw [hd] at h1
    refine ⟨fun t => ⟨g (p.im + t), p.im + t⟩, contDiff_mk (hg.comp hx) hx, ?_, fun ε hε => ?_,
      fun h0 => ?_, fun _ h0 => ?_⟩
    · simp [hgp]
    · filter_upwards [him ε hε, hgT] with z h1 h2 hz
      refine ⟨z.im - p.im, h1, ?_⟩
      simp only [add_sub_cancel]
      rw [← (h2.1 hz).2]
    · rw [h1] at h0
      exact one_ne_zero (congrArg Complex.im h0)
    · rw [h1] at h0
      exact one_ne_zero h0

end ComparisonTheorems.AnnularIsotopy
