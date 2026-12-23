/-
Asphericity of knot complements: statement.
-/
import Canon.Knot.Basic
import Canon.Topology.EilenbergMacLane
import Canon.Topology.UniversalCover
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Knot complements are aspherical

The complement of a smooth knot in the 3-sphere is an Eilenberg–MacLane space of type `K(G, 1)`,
with `G` its fundamental group, and its universal cover is homeomorphic to `ℝ³`.
-/

open scoped Manifold
open Metric

namespace Knot

/-- Let `K` be a smooth knot in the 3-sphere and `X = S³ ∖ K` its complement.  For every base
point `x₀`, the space `X` is an Eilenberg–MacLane space of type `K(G, 1)` for `G = π₁(X, x₀)`;
in particular `π_n(X)` is trivial for all `n ≥ 2`.  Moreover `ℝ³` is the total space of a
universal covering of `(X, x₀)`, and the total space of every universal covering of `X` is
homeomorphic to `ℝ³`.

Catalogue: ht-thm-asphericity-of-knot-complements
First proved or stated (we believe): Papakyriakopoulos (1957), On Dehn's lemma and the asphericity of knots; universal cover: Waldhausen (1968), On irreducible 3-manifolds which are sufficiently large. -/
theorem isEilenbergMacLaneOne_complement
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∀ x₀ : ↥(K.carrierᶜ),
        IsEilenbergMacLaneOneB (FundamentalGroup ↥(K.carrierᶜ) x₀) ↥(K.carrierᶜ)) ∧
      (∀ x₀ : ↥(K.carrierᶜ), ∃ (p : EuclideanSpace ℝ (Fin 3) → ↥(K.carrierᶜ))
        (e₀ : EuclideanSpace ℝ (Fin 3)), IsUniversalCovering p e₀ x₀) ∧
      ∀ (E : Type*) [TopologicalSpace E] (p : E → ↥(K.carrierᶜ)) (e₀ : E) (x₀ : ↥(K.carrierᶜ)),
        IsUniversalCovering p e₀ x₀ → Nonempty (E ≃ₜ EuclideanSpace ℝ (Fin 3)) :=
  sorry

end Knot
