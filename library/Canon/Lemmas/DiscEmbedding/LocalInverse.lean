/-
Smooth self-maps of the model with a left inverse.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Self-maps of the model with a left inverse

A map of `ℂ × ℂ` which is smooth near a point and has there a left inverse differentiable at the
value is a local diffeomorphism at the point: its derivative is injective, hence bijective.

## Main results

* `DiscEmbedding.isLocalDiffeomorphAt_of_leftInverse`: the local diffeomorphism.
-/

open Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- A smooth map of `ℂ × ℂ` with a smooth left inverse near a point is a local diffeomorphism
there. -/
theorem isLocalDiffeomorphAt_of_leftInverse {f g : ℂ × ℂ → ℂ × ℂ} {x : ℂ × ℂ}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (hg : DifferentiableAt ℝ g (f x))
    (he : ∀ᶠ y in 𝓝 x, g (f y) = y) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ f x := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (hf.mono fun y hy => hy.contMDiffAt) ?_
  have h1 := (hg.hasFDerivAt.comp x (hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq he)
  rw [mfderiv_eq_fderiv]
  have hi : Injective (fderiv ℝ f x) := fun a b hab => by
    have := congrArg (fderiv ℝ g (f x)) hab
    rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, h1] at this
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ f x : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ))).1 hi⟩

end DiscEmbedding
