import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Defs

/-!
# Unwrapping a map to the circle

For a continuous map `f : N → S¹`, the fibre product of `f` with `Circle.exp : ℝ → S¹` is the
infinite cyclic covering of `N` that unwraps `f`.  When `f` is a locally trivial bundle, this
covering is a product of the line with a fibre of `f`, and the generator of the deck group acts
by a homeomorphism of the fibre, the monodromy.

* `Topology.CircleBundle.Unwrapped f`: the fibre product of `f` with `Circle.exp`.
* `Topology.CircleBundle.IsUnwrapping f x₀ Φ h`: `Φ` identifies the fibre product with the
  product of the line and the fibre through `x₀`, and `h` is the monodromy.
-/

namespace Topology.CircleBundle

variable {N : Type*} [TopologicalSpace N] (f : C(N, Circle))

/-- The fibre product of `f : N → S¹` with `Circle.exp : ℝ → S¹`: the infinite cyclic covering of
`N` that unwraps `f`. -/
abbrev Unwrapped : Type _ := {p : N × ℝ // f p.1 = Circle.exp p.2}

/-- The homeomorphism `Φ` identifies the unwrapped space of `f` with `ℝ × f⁻¹(f x₀)` over the line,
restricts to the identity of the fibre over `arg (f x₀)`, and carries the up shift
`(x, r) ↦ (x, r + 2π)` to `(r, y) ↦ (r + 2π, h y)`: the map `f` is the mapping torus of the
homeomorphism `h` of its fibre, the monodromy. -/
structure IsUnwrapping (x₀ : N) (Φ : Unwrapped f ≃ₜ ℝ × ↥(f ⁻¹' {f x₀}))
    (h : ↥(f ⁻¹' {f x₀}) ≃ₜ ↥(f ⁻¹' {f x₀})) : Prop where
  fst_apply : ∀ p, (Φ p).1 = p.1.2
  symm_arg : ∀ y : ↥(f ⁻¹' {f x₀}), ((Φ.symm (Complex.arg (f x₀ : ℂ), y)).1.1 : N) = y
  shift : ∀ p q : Unwrapped f, q.1.1 = p.1.1 → q.1.2 = p.1.2 + 2 * Real.pi →
    Φ q = ((Φ p).1 + 2 * Real.pi, h (Φ p).2)

end Topology.CircleBundle
