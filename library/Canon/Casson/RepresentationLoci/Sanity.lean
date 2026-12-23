import Canon.Casson.RepresentationLoci

/-!
# Tests for the classes of representations counted by invariants of Casson's type

The class of the trivial representation is always common, a class that is common is the class of
the restriction of a representation of each piece, and for the trivial group there is one class.
-/

namespace Casson.RepresentationLociSanity

variable (G : Type*) [Group G] {X : Type*} [TopologicalSpace X] (H₁ H₂ : Set X)
  (x₀ : ↥(H₁ ∩ H₂))

/-- The class of the trivial representation is common to the two loci. -/
theorem mk_one_mem :
    Quot.mk _ (1 : FundamentalGroup ↥(H₁ ∩ H₂) x₀ →* G) ∈
      commonRepresentationClasses G H₁ H₂ x₀ :=
  ⟨1, 1, by simp, by simp⟩

/-- A common class is the class of a representation that kills what dies in either piece. -/
theorem exists_kills_of_mem {c} (hc : c ∈ commonRepresentationClasses G H₁ H₂ x₀) :
    ∃ ρ : FundamentalGroup ↥(H₁ ∩ H₂) x₀ →* G, c = Quot.mk _ ρ ∧
      ∀ γ, FundamentalGroup.map
          ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion _⟩ x₀ γ = 1 → ρ γ = 1 := by
  obtain ⟨ρ₁, ρ₂, h, rfl⟩ := hc
  refine ⟨_, rfl, fun γ hγ => ?_⟩
  rw [h, MonoidHom.comp_apply]
  exact (congrArg ρ₂ hγ).trans (map_one ρ₂)

/-- For a group with one element there is exactly one common class. -/
theorem subsingleton [Subsingleton G] :
    (commonRepresentationClasses G H₁ H₂ x₀).Subsingleton := by
  rintro c ⟨ρ₁, ρ₂, h, rfl⟩ c' ⟨σ₁, σ₂, h', rfl⟩
  exact congrArg _ (MonoidHom.ext fun γ => Subsingleton.elim _ _)

end Casson.RepresentationLociSanity
