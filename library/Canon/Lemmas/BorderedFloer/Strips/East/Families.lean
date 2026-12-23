/-
Families of curves at a degeneration to east infinity.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.Matching
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# The zeros near a merged curve

Near a regular curve with merged levels the equation of the curves around it extends smoothly
across the merging parameters, so its zeros are a graph over them.

## Main results

* `BorderedFloer.Strips.East.exists_family`: the zeros are a graph over the parameters.
-/

open Set Filter Metric
open scoped Topology NNReal

noncomputable section

namespace BorderedFloer.Strips.East

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

/-- **The zeros near a regular one are a graph over the parameters.** -/
theorem exists_family {Φ : P × E → F} {x₀ : P} {e₀ : E} (hΦ : ContDiffAt ℝ 1 Φ (x₀, e₀))
    (h₀ : Φ (x₀, e₀) = 0)
    (hD : (fderiv ℝ Φ (x₀, e₀) ∘L .inr ℝ P E).IsInvertible) :
    ∃ g : P → E, g x₀ = e₀ ∧ ContDiffAt ℝ 1 g x₀ ∧ ∃ ρ > (0 : ℝ), ∃ r > (0 : ℝ),
      ContinuousOn g (ball x₀ r) ∧ ∀ x ∈ ball x₀ r, g x ∈ ball e₀ ρ ∧
        ∀ e ∈ ball e₀ ρ, Φ (x, e) = 0 ↔ e = g x := by
  set g := hΦ.implicitFunction one_ne_zero hD
  have hg₀ : g x₀ = e₀ := hΦ.implicitFunction_apply_self one_ne_zero hD
  have hg : ContDiffAt ℝ 1 g x₀ := hΦ.contDiffAt_implicitFunction one_ne_zero hD
  refine ⟨g, hg₀, hg, ?_⟩
  obtain ⟨ρ, hρ, hsub⟩ := Metric.eventually_nhds_iff_ball.1
    (hΦ.eventually_apply_eq_iff_implicitFunction one_ne_zero hD)
  have hev : ∀ᶠ x in 𝓝 x₀, ContinuousAt g x ∧ g x ∈ ball e₀ ρ := by
    refine ((hg.eventually (by simp)).mono fun x hx => hx.continuousAt).and ?_
    exact hg.continuousAt.tendsto.eventually (by rw [hg₀]; exact ball_mem_nhds _ hρ)
  obtain ⟨r, hr, hsub'⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨ρ, hρ, min r ρ, lt_min hr hρ,
    fun x hx => (hsub' x (ball_subset_ball (min_le_left _ _) hx)).1.continuousWithinAt,
    fun x hx => ⟨(hsub' x (ball_subset_ball (min_le_left _ _) hx)).2, fun e he => ?_⟩⟩
  have hmem : (x, e) ∈ ball (x₀, e₀) ρ := by
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball (min_le_right _ _) hx, he⟩
  have key := hsub _ hmem
  rw [h₀] at key
  exact key.trans eq_comm

end BorderedFloer.Strips.East
