/-
The negative Euler characteristic of a space.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Negative Euler characteristic

The negative Euler characteristic `χ₋(Y)` of a space with finitely many components adds up the
numbers `max (0, -χ)` of its components.

## Main definition

* `AlgebraicTopology.negEulerCharacteristic Y`: the natural number `χ₋(Y)`.
-/

universe u

namespace AlgebraicTopology

/-- The **negative Euler characteristic** `χ₋(Y) = ∑ max (0, -χ(Yᵢ))`, the sum taken over the
connected components `Yᵢ` of `Y`.

See more: fkp-guts-surfaces-colored p.9
Convention: `χ` is `AlgebraicTopology.eulerCharacteristic`; the source's spaces are compact, with finitely many components, and the value is `0` when infinitely many components have negative characteristic. -/
noncomputable def negEulerCharacteristic (Y : Type u) [TopologicalSpace Y] : ℕ :=
  ∑ᶠ c : ConnectedComponents Y,
    (-eulerCharacteristic ↥(ConnectedComponents.mk ⁻¹' {c})).toNat

end AlgebraicTopology
