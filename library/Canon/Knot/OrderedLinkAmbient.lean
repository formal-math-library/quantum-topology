/-
Ambient isotopy of ordered oriented links given by closed curves.
-/
import Canon.Topology.Isotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Hom.Basic

/-!
# Ambient isotopy of ordered oriented links

## Main definition

* `Knot.OrderedLinkAmbientIsotopic γ γ'`: a homeomorphism isotopic to the identity carries each
  component of `γ` onto the component of `γ'` with the same number, directions included.
-/

namespace Knot

/-- Two ordered oriented links `γ`, `γ'` in a space `M`, each given by `m` closed curves
`ℝ → M` of period `2π`, are *ambient isotopic as ordered oriented links* if a homeomorphism `g`
of `M` isotopic to the identity maps the `i`-th component of `γ` onto the `i`-th component of
`γ'` with its direction: `g (γ i t) = γ' i (θ i t)` for increasing bijections `θ i` of the line
that commute with the translation by `2π`.

See more: hass-lagarias-pippenger-complexity p.7
Convention: components are numbered and oriented; curves that differ by an increasing change of parameter commuting with the translation by 2π give the same oriented circle; `M` is any space. -/
def OrderedLinkAmbientIsotopic {M : Type*} [TopologicalSpace M] {m : ℕ}
    (γ γ' : Fin m → ℝ → M) : Prop :=
  ∃ (g : M ≃ₜ M) (θ : Fin m → ℝ ≃o ℝ), (Homeomorph.refl M).IsotopicB g ∧
    (∀ i t, θ i (t + 2 * Real.pi) = θ i t + 2 * Real.pi) ∧
    ∀ i t, g (γ i t) = γ' i (θ i t)

end Knot
