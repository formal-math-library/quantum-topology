/-
Level sets of functions to the circle that a flow turns.
-/
import Canon.Manifold3.Incompressible
import Canon.Other.Proofs.Lemmas.Topology.FlowLevel

/-!
# Level sets of flow-equivariant functions to the circle

A level set of a function to the circle that a flow turns at a non-zero rate is π₁-injective.

## Main results

* `Export.isPi1Injective_preimage_of_flow`
-/

namespace Export

/-- A level set of a map to the circle that a flow turns at the rate `c ≠ 0` is π₁-injective. -/
theorem isPi1Injective_preimage_of_flow {M : Type*} [TopologicalSpace M] {φ : Flow ℝ M}
    {h : C(M, Circle)} {c : ℝ} (hc : c ≠ 0)
    (hφ : ∀ t x, h (φ t x) = Circle.exp (c * t) * h x) (v : Circle) :
    Manifold3.IsPi1Injective (h ⁻¹' {v}) :=
  Canon.FlowLevel.isPi1Injective hc hφ

end Export
