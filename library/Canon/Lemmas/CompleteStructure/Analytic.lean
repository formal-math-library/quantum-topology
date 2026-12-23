import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Real analytic maps to hyperbolic 3-space

Two maps to hyperbolic 3-space that are real analytic at a point, in a chart and in the coordinates
`(z, t)`, agree near this point if they agree near some point close to it.

## Main results

* `ComparisonTheorems.CompleteStructure.eventually_eventually_eq_iff`: the identity theorem.
-/

open Hyperbolic Filter Topology

namespace ComparisonTheorems.CompleteStructure

/-- **The identity theorem.** Let `f₁` and `f₂` be maps to hyperbolic 3-space that are real analytic
at the point `x` of the domain of a chart `φ`, in the coordinates `(z, t)`. For all points `x'`
close to `x`, the maps agree near `x'` if and only if they agree near `x`. -/
theorem eventually_eventually_eq_iff {X : Type*} [TopologicalSpace X]
    {φ : OpenPartialHomeomorph X UpperHalfSpace} {x : X} (hx : x ∈ φ.source)
    {f₁ f₂ : X → UpperHalfSpace} {F₁ F₂ : ℂ × ℝ → ℂ × ℝ}
    (hF₁ : AnalyticAt ℝ F₁ ((φ x).z, (φ x).t))
    (h₁ : ∀ᶠ y in 𝓝 x, ((f₁ y).z, (f₁ y).t) = F₁ ((φ y).z, (φ y).t))
    (hF₂ : AnalyticAt ℝ F₂ ((φ x).z, (φ x).t))
    (h₂ : ∀ᶠ y in 𝓝 x, ((f₂ y).z, (f₂ y).t) = F₂ ((φ y).z, (φ y).t)) :
    ∀ᶠ x' in 𝓝 x, (∀ᶠ y in 𝓝 x', f₁ y = f₂ y) ↔ ∀ᶠ y in 𝓝 x, f₁ y = f₂ y := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hF₁.eventually_analyticAt.and hF₂.eventually_analyticAt)
  have hcoe : ∀ p q : UpperHalfSpace, (p.z, p.t) = (q.z, q.t) → p = q := fun p q h =>
    UpperHalfSpace.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  -- a chart followed by the coordinates maps neighbourhoods onto neighbourhoods
  have hmap : ∀ x' ∈ φ.source, map (fun y => ((φ y).z, (φ y).t)) (𝓝 x') =
      𝓝 ((φ x').z, (φ x').t) := fun x' hx' => by
    have h := UpperHalfSpace.isOpenEmbedding_coords.map_nhds_eq (φ x')
    rw [← φ.map_nhds_eq hx', Filter.map_map] at h
    exact h
  have hnear : ∀ᶠ x' in 𝓝 x, ((φ x').z, (φ x').t) ∈ Metric.ball ((φ x).z, (φ x).t) r := by
    have h := Metric.ball_mem_nhds ((φ x).z, (φ x).t) hr
    rw [← hmap x hx] at h
    exact h
  filter_upwards [φ.open_source.mem_nhds hx, hnear, eventually_eventually_nhds.2 h₁,
    eventually_eventually_nhds.2 h₂] with x' hx' hb k₁ k₂
  -- agreement near a point of the ball is agreement of the analytic maps in the ball
  have key : ∀ x'' ∈ φ.source, ((φ x'').z, (φ x'').t) ∈ Metric.ball ((φ x).z, (φ x).t) r →
      (∀ᶠ y in 𝓝 x'', ((f₁ y).z, (f₁ y).t) = F₁ ((φ y).z, (φ y).t)) →
      (∀ᶠ y in 𝓝 x'', ((f₂ y).z, (f₂ y).t) = F₂ ((φ y).z, (φ y).t)) →
      ((∀ᶠ y in 𝓝 x'', f₁ y = f₂ y) ↔ Set.EqOn F₁ F₂ (Metric.ball ((φ x).z, (φ x).t) r)) := by
    intro x'' hs hb' l₁ l₂
    constructor
    · intro h
      refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun v hv => (hball v hv).1)
        (fun v hv => (hball v hv).2) (convex_ball _ r).isPreconnected hb' ?_
      rw [← hmap x'' hs]
      refine Filter.eventually_map.2 ?_
      filter_upwards [h, l₁, l₂] with y h3 h4 h5
      rw [← h4, ← h5, h3]
    · intro h
      have hb'' := Metric.isOpen_ball.mem_nhds hb'
      rw [← hmap x'' hs] at hb''
      filter_upwards [hb'', l₁, l₂] with y h3 h4 h5
      exact hcoe _ _ (by rw [h4, h5]; exact h h3)
  exact (key x' hx' hb k₁ k₂).trans (key x hx (Metric.mem_ball_self hr) h₁ h₂).symm

end ComparisonTheorems.CompleteStructure
