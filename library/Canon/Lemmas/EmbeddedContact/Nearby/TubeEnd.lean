/-
Ends of framed holomorphic curves in tubes about closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Variation
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Basic

/-!
# Ends in tubes

A framed holomorphic curve tends at each puncture to a closed orbit, with a phase. In a tube about
the orbit the frame of its normal bundle turns with the discs of the tube.

## Main definition

* `EmbeddedContact.IsTubeEnd`: the phase and the frame of an end in a tube.
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- At the puncture `p` the curve `v` tends to the core of the tube `Ψ`: the point with the angle
`t` is near the core at the time `c t + θ`, and there the frame `e` of the normal bundle is `u t` in
the discs of the tube. -/
def IsTubeEnd (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) (v : Parametrisation M)
    (σ : v.Domain → ℤˣ) (e : v.Domain → ℝ × Space) (Ψ : ℝ × ℂ → M) (c θ : ℝ) (u : ℝ → ℂ)
    (p : v.Domain) : Prop :=
  (∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
    ((v.map (v.endPoint p (σ p) (r, t))).2, Ψ (c * t + θ, 0)) ∈ W) ∧
  ∃ (ψ : (x : M) → TangentSpace (𝓡 3) x) (k : v.Domain → ℤ) (b : ℝ → ℂ),
    IsEndFrame α J v σ ψ ∧ IsLineFrame α J ψ v (normalPart α J v) σ k e ∧
    (∀ t, modelDeriv Ψ (t, 0) (0, b t) = ψ (Ψ (t, 0))) ∧
    ∀ t, u t = b (c * t + θ) * exp (2 * Real.pi * k p * t * I)

end EmbeddedContact
