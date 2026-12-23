/-
Holomorphic half-cylinders near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Loops

/-!
# Holomorphic half-cylinders

A neighbourhood of a closed orbit has coordinates `(θ, w)` in `ℝ × ℂ`, where `θ` has period one
and the orbit is `w = 0`.  With the height, divided by the period of the orbit, in front, an almost
complex structure on the product with the line that is invariant under translation becomes a
function `K` of `(θ, w)`, for which `(s, t) ↦ (s, t, 0)`, the cylinder over the orbit, is
holomorphic.  For the `m`-fold cover of the orbit one pulls back under `(a, θ, w) ↦ (m a, m θ, w)`.
Negative ends become positive ones under `(a, θ, w) ↦ (-a, -θ, w)` and `(s, t) ↦ (-s, -t)`.

## Main definitions

* `EmbeddedContact.Ends.IsTubeStructure K`: these structures.
* `EmbeddedContact.Ends.normalTerm K`: the term of order zero in the equation of the curves close to
  the cylinder over the orbit.
* `EmbeddedContact.Ends.IsHalfCylinder K s₀ u`: `u` is a holomorphic half-cylinder close to it.
* `EmbeddedContact.Ends.HasDecay δ f`: exponential decay with all derivatives.
* `EmbeddedContact.Ends.IsSheet u h`: far out the image of `u` is the graph of `h`.
-/

open Complex Filter Topology Asymptotics Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Ends

/-- The function `f` of height and angle is smooth at large heights and decays exponentially with
the rate `δ` as the height tends to infinity, with all derivatives. -/
structure HasDecay {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (δ : ℝ) (f : ℝ × ℝ → F) :
    Prop where
  exists_contDiffOn : ∃ s₀ : ℝ, ContDiffOn ℝ ∞ f {z | s₀ < z.1}
  isBigO (n : ℕ) : iteratedFDeriv ℝ n f =O[comap Prod.fst atTop] fun z => Real.exp (-δ * z.1)

/-- The term of order zero of the equation `∂h/∂s + i ∂h/∂t + S h = 0` for the curves close to the
cylinder over the orbit, to first order. -/
def normalTerm (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (θ : ℝ) : ℂ →L[ℝ] ℂ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))).comp
    (((fderiv ℝ K (θ, 0)).flip (0, 1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))

/-- An almost complex structure on the product of the line with a neighbourhood of a closed orbit,
invariant under translation, for which the cylinder over the orbit is holomorphic. -/
structure IsTubeStructure (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ K
  periodic (θ : ℝ) (w : ℂ) : K (θ + 1, w) = K (θ, w)
  apply_apply (p : ℝ × ℂ) (v : ℝ × ℝ × ℂ) : K p (K p v) = -v
  apply_height (θ : ℝ) : K (θ, 0) (1, 0, 0) = (0, 1, 0)
  apply_normal (θ : ℝ) (h : ℂ) : K (θ, 0) (0, 0, h) = (0, 0, I * h)
  isSymmetricLoop : IsSymmetricLoop (normalTerm K)

/-- The map `u` of the half-cylinder of height above `s₀`, read on its universal cover, is
holomorphic and converges to the cylinder over the orbit. -/
structure IsHalfCylinder (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (s₀ : ℝ)
    (u : ℝ × ℝ → ℝ × ℝ × ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ u {z | s₀ < z.1}
  holomorphic (z : ℝ × ℝ) : s₀ < z.1 → fderiv ℝ u z (1, 0) + K (u z).2 (fderiv ℝ u z (0, 1)) = 0
  map_add_one (s t : ℝ) : s₀ < s → u (s, t + 1) = u (s, t) + (0, 1, 0)
  tendsto : Tendsto (fun z => ((u z).2.1 - z.2, (u z).2.2)) (comap Prod.fst atTop) (𝓝 0)

/-- At large heights the image of the half-cylinder `u` is the graph of `h`, a function of height
and angle. -/
structure IsSheet (u : ℝ × ℝ → ℝ × ℝ × ℂ) (h : ℝ × ℝ → ℂ) : Prop where
  exists_periodic : ∃ σ₀, ∀ σ τ, σ₀ < σ → h (σ, τ + 1) = h (σ, τ)
  eventually_eq : ∀ᶠ z in comap Prod.fst atTop, (u z).2.2 = h ((u z).1, (u z).2.1)
  eventually_exists (s₀ : ℝ) : ∀ᶠ y in comap Prod.fst atTop, ∃ z : ℝ × ℝ, s₀ < z.1 ∧
    u z = (y.1, y.2, h y)

end EmbeddedContact.Ends
