/-
Smooth maps between smooth manifolds, as the maps that pull smooth functions back to smooth
functions.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Smooth maps as morphisms of ringed spaces

* `Manifold.IsSmoothMap I J α`: the continuous map `α : M → N` between smooth manifolds pulls
  every smooth real-valued function on an open subset `V` of `N` back to a smooth function on
  the open subset `α⁻¹(V)` of `M`.

`Sanity.lean` proves that, for a target modelled on a finite-dimensional space, these are the
maps that are `C^∞` in the sense of charts, `ContMDiff I J ∞ α`.
-/

open scoped Manifold ContDiff

namespace Manifold

/-- A continuous map `α : M → N` between smooth manifolds is **smooth** when it is a morphism of
the ringed spaces `(M, O_M) → (N, O_N)` of the manifolds with their sheaves of smooth
real-valued functions: for every open subset `V` of `N` and every function `f : V → ℝ` that is
smooth on `V`, the composite `f ∘ α`, defined on the open subset `α⁻¹(V)` of `M`, is smooth on
`α⁻¹(V)`. Smooth means `C^∞`.

The manifolds are modelled on real normed spaces through the models with corners `I` and `J`;
the smooth manifolds of the source are those modelled on `ℝⁿ`.

See more: standard textbooks -/
def IsSmoothMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] (I : ModelWithCorners ℝ E H)
    (J : ModelWithCorners ℝ E' H') (α : C(M, N)) : Prop :=
  ∀ (V : TopologicalSpace.Opens N) (f : V → ℝ), ContMDiff J 𝓘(ℝ, ℝ) ∞ f →
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x : TopologicalSpace.Opens.comap α V => f ⟨α x, x.2⟩

end Manifold
