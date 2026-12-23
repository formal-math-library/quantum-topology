import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The moduli space of flat connections, through holonomies

A flat connection with structure group `G` on a space `X` is determined by its holonomy, a
homomorphism from the fundamental group of `X` to `G`, and a gauge transformation conjugates the
holonomy by an element of `G`. The moduli space of flat connections is therefore the set of the
homomorphisms `π₁(X) → G` up to conjugation, `FlatConnection.HolonomyModuli X x G`.
-/

namespace FlatConnection

variable (X : Type*) [TopologicalSpace X] (x : X) (G : Type*) [Group G]

/-- The holonomy `ρ'` is the conjugate of the holonomy `ρ` by an element of `G`. -/
def HolonomyModuli.Rel (ρ ρ' : FundamentalGroup X x →* G) : Prop :=
  ∃ g : G, ∀ γ : FundamentalGroup X x, ρ' γ = g * ρ γ * g⁻¹

/-- The moduli space `Hom(π₁(X), G) / conjugation` of flat `G`-connections on `X`: the set of the
holonomy homomorphisms `ρ : π₁(X, x) → G`, where `ρ` and `ρ'` are identified exactly when some
`g ∈ G` satisfies `ρ' γ = g * ρ γ * g⁻¹` for every `γ`. The point of a holonomy `ρ` is
`Quot.mk _ ρ`.

See more: gukov-a-polynomial p.12
See more: gukov-a-polynomial p.11
Convention: defined for any topological space `X` with a base point `x`, which carries the fundamental group, and any group `G`; the source takes a surface bounding a compact 3-manifold and a complex gauge group. -/
def HolonomyModuli : Type _ :=
  Quot (HolonomyModuli.Rel X x G)

end FlatConnection
