import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# The classes of representations counted by invariants of Casson's type

For a splitting of a space into two pieces and a group `G`, the invariants of Casson's type count
the conjugacy classes of representations in `G` of the group of the common part that come from
both pieces.

## Main definitions

* `Casson.commonRepresentationClasses G H₁ H₂ x₀`: the intersection `R₁ ∩ R₂` of the two loci.
-/

namespace Casson

/-- Two representations of `Γ` in `G` are conjugate by an element of `G`. -/
def commonRepresentationClasses.IsConjugate {Γ G : Type*} [Group Γ] [Group G]
    (ρ σ : Γ →* G) : Prop :=
  ∃ g : G, (MulAut.conj g).toMonoidHom.comp ρ = σ

/-- The set `R₁ ∩ R₂` whose points the invariant of Cappell, Lee and Miller counts, for a group
`G` (for instance `SU(n)`) and a splitting of a space into `H₁` and `H₂` with base point `x₀` on
`Σ = H₁ ∩ H₂`: the classes, up to conjugation in `G`, of the representations of the fundamental
group of `Σ` that extend both to the fundamental group of `H₁` and to that of `H₂`. For a
Heegaard splitting of a 3-manifold these are the classes of the representations of its
fundamental group.

See more: ohtsuki-problems-invariants p.143
See more: ohtsuki-problems-invariants p.143
Convention: the set alone, for any two pieces of a space; the perturbation, the orientations and the correction terms that turn it into a number, which the sources leave to the paper of Cappell, Lee and Miller, are not part of it, nor is any topology on the classes. -/
def commonRepresentationClasses (G : Type*) [Group G] {X : Type*} [TopologicalSpace X]
    (H₁ H₂ : Set X) (x₀ : ↥(H₁ ∩ H₂)) :
    Set (Quot (commonRepresentationClasses.IsConjugate
      (Γ := FundamentalGroup ↥(H₁ ∩ H₂) x₀) (G := G))) :=
  {c | ∃ (ρ₁ : FundamentalGroup ↥H₁ (Set.inclusion Set.inter_subset_left x₀) →* G)
      (ρ₂ : FundamentalGroup ↥H₂ (Set.inclusion Set.inter_subset_right x₀) →* G),
    ρ₁.comp (FundamentalGroup.map
        ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion _⟩ x₀) =
      ρ₂.comp (FundamentalGroup.map
        ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion _⟩ x₀) ∧
    c = Quot.mk _ (ρ₁.comp (FundamentalGroup.map
        ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion _⟩ x₀))}

end Casson
