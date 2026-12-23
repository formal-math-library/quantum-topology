/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Transport
import Canon.Lemmas.FurtherNotions.RelativeVanishingCycle.Levels

/-!
# The velocity of parallel transport

The lines of rescaled parallel transport in a family of submanifolds of a Hermitian vector space
are curves in the family whose velocities satisfy an orthogonality relation with the tangent space
of the member.  Where the family is given by an equation that is regular on the member, this
relation determines the velocity: all curves in the family have the same component across the
members, so two velocities that satisfy the relation agree.

## Main results

* `Checks.apply_velocity_eq_zero`: the component of a velocity across the members.
* `Checks.velocity_eq_of_inner_eq_zero`: the velocity of parallel transport is unique.
-/

open Function Set Filter EmbeddedKahler
open scoped InnerProductSpace Topology

namespace Checks

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {F : ℝ → Set E} {G : ℝ × E → W} {G' : ℝ × E →L[ℝ] W} {s σ : ℝ} {y : E}

/-- The velocity of a curve in a family that is given by an equation. -/
theorem apply_velocity_eq_zero (hG : HasFDerivAt G G' (s, y))
    (hF : ∀ᶠ p : ℝ × E in 𝓝 (s, y), p.2 ∈ F p.1 ↔ G p = 0) {I : Set ℝ}
    (hI : UniqueDiffWithinAt ℝ I s) (hs : s ∈ I) {u : ℝ → E} (hu : ∀ r ∈ I, u r ∈ F r)
    (hy : u s = y) {V : E} (hV : HasDerivWithinAt u V I s) : G' (1, V) = 0 := by
  subst hy
  have h1 : HasDerivWithinAt (fun r => (r, u r)) (1, V) I s :=
    (hasDerivWithinAt_id s I).prodMk hV
  have h2 : HasDerivWithinAt (fun r => G (r, u r)) (G' (1, V)) I s :=
    HasFDerivAt.comp_hasDerivWithinAt s hG h1
  have h3 : ∀ᶠ r in 𝓝[I] s, G (r, u r) = 0 := by
    filter_upwards [h1.continuousWithinAt.eventually hF, self_mem_nhdsWithin] with r hr hrI
    exact hr.1 (hu r hrI)
  exact hI.eq_deriv _ h2 ((hasDerivWithinAt_const s I (0 : W)).congr_of_eventuallyEq h3
    (h3.self_of_nhdsWithin hs))

variable [CompleteSpace E] [FiniteDimensional ℝ W]

/-- The tangent space of a member of a family that is given by a regular equation. -/
theorem mem_tangent_member_iff (hG : HasStrictFDerivAt G G' (s, y))
    (hs : Surjective fun v : E => G' (0, v)) (hy : y ∈ F s)
    (hF : ∀ᶠ p : ℝ × E in 𝓝 (s, y), p.2 ∈ F p.1 ↔ G p = 0) {v : E} :
    v ∈ tangent (F s) y ↔ G' (0, v) = 0 := by
  have h1 : HasStrictFDerivAt (fun z => G (s, z)) (G'.comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
    HasStrictFDerivAt.comp y hG ((hasStrictFDerivAt_const s y).prodMk (hasStrictFDerivAt_id y))
  have h2 : ∀ᶠ z in 𝓝 y, z ∈ F s ↔ G (s, z) = 0 :=
    (Continuous.prodMk_right s).continuousAt.eventually hF
  have h3 : G (s, y) = 0 := h2.self_of_nhds.1 hy
  refine (FurtherNotions.VanishingCycle.mem_tangent_iff h1 hs ?_).trans (by simp)
  simpa only [h3] using h2

/-- **The velocity of parallel transport is unique**: two curves in a regular family through the
same point at the same time have the same velocity there if both velocities satisfy the relation
of rescaled parallel transport. -/
theorem velocity_eq_of_inner_eq_zero (hG : HasStrictFDerivAt G G' (s, y))
    (hsurj : Surjective fun v : E => G' (0, v))
    (hF : ∀ᶠ p : ℝ × E in 𝓝 (s, y), p.2 ∈ F p.1 ↔ G p = 0) {I : Set ℝ}
    (hI : UniqueDiffWithinAt ℝ I s) (hs : s ∈ I) {u u' : ℝ → E} (hu : ∀ r ∈ I, u r ∈ F r)
    (hu' : ∀ r ∈ I, u' r ∈ F r) (hy : u s = y) (hy' : u' s = y) {V V' : E}
    (hV : HasDerivWithinAt u V I s) (hV' : HasDerivWithinAt u' V' I s)
    (h : ∀ w ∈ tangent (F s) y, ⟪V + ((σ / 2 : ℝ) : ℂ) • y, w⟫_ℂ = 0)
    (h' : ∀ w ∈ tangent (F s) y, ⟪V' + ((σ / 2 : ℝ) : ℂ) • y, w⟫_ℂ = 0) : V = V' := by
  have h1 := apply_velocity_eq_zero hG.hasFDerivAt hF hI hs hu hy hV
  have h2 := apply_velocity_eq_zero hG.hasFDerivAt hF hI hs hu' hy' hV'
  have h3 : V - V' ∈ tangent (F s) y := by
    refine (mem_tangent_member_iff hG hsurj (hy ▸ hu s hs) hF).2 ?_
    have h4 := congrArg₂ (· - ·) h1 h2
    simpa [← map_sub] using h4
  refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℂ).1 ?_)
  have h4 := congrArg₂ (· - ·) (h _ h3) (h' _ h3)
  simpa [← inner_sub_left] using h4

end Checks
