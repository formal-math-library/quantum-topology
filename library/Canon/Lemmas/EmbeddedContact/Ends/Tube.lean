/-
Coordinates near a closed orbit for almost complex structures on the product with the line.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Coordinates near a closed orbit

An almost complex structure on the product of the line with a three-manifold `M` that is invariant
under translation is a field `X` of endomorphisms of `ℝ × T M` over `M`.  Its orbits are those of
the vector field to which it turns the direction of the line.

## Main definitions

* `EmbeddedContact.Ends.IsTube X γ T Ψ K`: the map `Ψ` gives coordinates near the closed orbit `γ`
  of period `T`, in which the structure is `K`.
* `EmbeddedContact.Ends.pulledBack c K`: the structure in the coordinates of a cover.
* `EmbeddedContact.Ends.turned σ X`: the structure with the line turned about for negative ends.
* `EmbeddedContact.Ends.IsEndMap X γ T s₀ v`: `v` is a holomorphic half-cylinder that tends to `γ`.
-/

open Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The differential at `p` of the map `(a, q) ↦ (T a, Ψ q)` to the product of the line with the
manifold. -/
def tubeDeriv (T : ℝ) (Ψ : ℝ × ℂ → M) (p : ℝ × ℂ) :
    ℝ × ℝ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  (T • ContinuousLinearMap.id ℝ ℝ).prodMap
    (show ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p)

/-- The map `Ψ` gives coordinates near the closed curve `γ` of period `T`, in which the structure
`X` on the product with the line is `K`.  The curve may run round its image several times. -/
structure IsTube (X : M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3))
    (γ : ℝ → M) (T : ℝ) (Ψ : ℝ × ℂ → M) (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) : Prop where
  isTubeStructure : IsTubeStructure K
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ
  map_add_one (θ : ℝ) (w : ℂ) : Ψ (θ + 1, w) = Ψ (θ, w)
  map_zero (θ : ℝ) : Ψ (θ, 0) = γ (T * θ)
  injective_tubeDeriv (θ : ℝ) : Function.Injective (tubeDeriv T Ψ (θ, 0))
  eventually_comp : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ θ : ℝ,
    (tubeDeriv T Ψ (θ, w)).comp (K (θ, w)) = (X (Ψ (θ, w))).comp (tubeDeriv T Ψ (θ, w))

/-- The structure `K` pulled back under `(a, θ, w) ↦ (c a, c θ, w)`: the coordinates of the cover of
degree `c` of an orbit, and for `c = -1` those in which a negative end becomes a positive one. -/
def pulledBack (c : ℤ) (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (p : ℝ × ℂ) :
    ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ :=
  let E (r : ℝ) := (r • ContinuousLinearMap.id ℝ ℝ).prodMap
    ((r • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℂ))
  (E (c : ℝ)⁻¹).comp ((K (c * p.1, p.2)).comp (E c))

/-- The structure `X` after the line has been turned about if `σ` is minus one. -/
def turned (σ : ℤˣ) (X : M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3))
    (x : M) : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  let F := (((σ : ℤ) : ℝ) • ContinuousLinearMap.id ℝ ℝ).prodMap
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
  F.comp ((X x).comp F)

/-- The differential of a map of the plane to the product of the line with the manifold. -/
def planeDeriv (v : ℝ × ℝ → ℝ × M) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  (fderiv ℝ (fun y => (v y).1) z).prod
    (show ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun y => (v y).2) z)

/-- The map `v` of the half-cylinder of height above `s₀` is holomorphic for `X`, and its component
in the manifold tends to the closed curve `γ` of period `T`, traversed once. -/
structure IsEndMap (X : M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3))
    (γ : ℝ → M) (T s₀ : ℝ) (v : ℝ × ℝ → ℝ × M) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v {z | s₀ < z.1}
  holomorphic (z : ℝ × ℝ) : s₀ < z.1 →
    planeDeriv v z (1, 0) + X (v z).2 (planeDeriv v z (0, 1)) = 0
  map_add_one (s t : ℝ) : s₀ < s → v (s, t + 1) = v (s, t)
  tendsto (W : Set (M × M)) : W ∈ 𝓝ˢ (Set.diagonal M) →
    ∀ᶠ s in atTop, ∀ t, ((v (s, t)).2, γ (T * t)) ∈ W

end EmbeddedContact.Ends
