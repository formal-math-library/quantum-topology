import Canon.FiniteGauge.PrincipalBundle

/-!
# Gauge transformations of a principal bundle with discrete structure group

A gauge transformation of a principal `Γ`-bundle `P` over `X` is a morphism of `Γ`-bundles from
`P` to itself: a map of the total space that commutes with the action of `Γ` and induces the
identity of the base.

* `FiniteGauge.PrincipalBundleB.IsGaugeTransformation P φ`: the map `φ` of the total space of
  `P` is a gauge transformation of `P`.
-/

universe u v

namespace FiniteGauge.PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- The map `φ` of the total space of the principal `Γ`-bundle `P` to itself is a *gauge
transformation* of `P`, also called an automorphism of `P`: a morphism of `Γ`-bundles from `P`
to itself. That is, `φ` is continuous, it commutes with the right action of `Γ`,
`φ (p · g) = φ p · g`, and the map that it induces on the base is the identity: `φ p` and `p`
have the same projection.
See more: freed-quinn-finite-gauge-group p.4
Convention: bundles are topological, as in `FiniteGauge.PrincipalBundleB`, and `φ` is continuous where the source says smooth; the right action of `g` is the action of `op g`. -/
def IsGaugeTransformation (P : PrincipalBundleB Γ X) (φ : P.TotalSpace → P.TotalSpace) : Prop :=
  Continuous φ ∧ (∀ (g : Γᵐᵒᵖ) (p : P.TotalSpace), φ (g • p) = g • φ p) ∧
    ∀ p : P.TotalSpace, P.proj (φ p) = P.proj p

end FiniteGauge.PrincipalBundleB
