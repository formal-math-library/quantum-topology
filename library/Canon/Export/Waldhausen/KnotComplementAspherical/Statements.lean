/-
Knot complements are aspherical: statement.
-/
import Canon.Knot.Basic
import Canon.Topology.EilenbergMacLane
import Canon.Topology.UniversalCover
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Asphericity of knot complements and their universal cover
-/

open scoped Manifold Topology
open Metric

namespace Export

/-- Let `K` be a smooth knot in `S³`. Its complement is a `K(π, 1)` for its fundamental group at
every base point, equivalently it is path-connected with trivial `π_n` for all `n ≥ 2`; and some
universal covering map carries `ℝ³` onto the complement.

Catalogue: qt-thm-w-export-knot-complement-aspherical-proved -/
theorem knot_complement_aspherical
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∀ x : ↥(K.carrierᶜ),
        IsEilenbergMacLaneOneB (FundamentalGroup ↥(K.carrierᶜ) x) ↥(K.carrierᶜ)) ∧
      (PathConnectedSpace ↥(K.carrierᶜ) ∧
        ∀ (n : ℕ), 2 ≤ n → ∀ x : ↥(K.carrierᶜ), Subsingleton (π_ n ↥(K.carrierᶜ) x)) ∧
      ∃ (p : EuclideanSpace ℝ (Fin 3) → ↥(K.carrierᶜ)) (e₀ : EuclideanSpace ℝ (Fin 3))
        (x₀ : ↥(K.carrierᶜ)), IsUniversalCovering p e₀ x₀ ∧ Function.Surjective p :=
  sorry

end Export
