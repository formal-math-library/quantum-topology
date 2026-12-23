import Canon.AlgebraicTopology.ModelCategory.Equivariant.FamilyPair

namespace FamilyPair.Widening.IsAdjacentOverZ

/-- `(all closed subgroups, P_ℤ)` is an adjacent pair of families of the integers (the larger family
first, as the source writes it): both are
closed under conjugation and passage to closed subgroups, and the difference is `{ℤ}`, the
conjugacy class of `ℤ`. -/
theorem isAdjacent_properFamily_univ_int :
    ClosedSubgroup.IsAdjacent (ClosedSubgroup.properFamily (Multiplicative ℤ)) Set.univ := by
  have key : ∀ {H : Subgroup (Multiplicative ℤ)} (g : Multiplicative ℤ),
      ⊤ ≤ H.map (MulAut.conj g).toMonoidHom → ⊤ ≤ H := by
    intro H g h x _
    have hx := h (Subgroup.mem_top ((MulAut.conj g) x))
    rw [Subgroup.mem_map_equiv] at hx
    simpa [mul_assoc] using hx
  refine ⟨fun H hH K g hK hKtop => hH (key g (hKtop.trans hK)), fun _ _ _ _ _ => trivial,
    Set.subset_univ _, ⟨⊤, isClosed_univ⟩, ⟨trivial, fun h => h le_rfl⟩,
    fun K => ⟨fun ⟨_, hK⟩ => ⟨1, ?_⟩, fun ⟨g, hg⟩ => ⟨trivial,
      fun h => h (hg.trans (Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective)).ge⟩⟩⟩
  exact (top_le_iff.1 (not_not.1 hK)).trans
    (Subgroup.map_top_of_surjective _ (MulAut.conj 1).surjective).symm

/-- The integers are not a compact Lie group: a compact discrete group is finite. This is the
source's standing assumption on `G`, negated at the group used here. -/
theorem not_isCompactLieGroup_int : ¬ IsCompactLieGroup (Multiplicative ℤ) := fun h => by
  have := h.1
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  have : Infinite (Multiplicative ℤ) := inferInstanceAs (Infinite ℤ)
  exact not_finite (Multiplicative ℤ)

/-- For every topological group, both members of an adjacent pair are closed under passage to
closed subgroups of conjugates of their members: the definition is not wider than the source in
its sets of subgroups, which are families. -/
theorem isFamily_of_isAdjacent {G : Type*} [Group G] [TopologicalSpace G]
    {𝒞 𝒞' : Set (ClosedSubgroup G)} (h : ClosedSubgroup.IsAdjacent 𝒞 𝒞') :
    (∀ H ∈ 𝒞, ∀ K : ClosedSubgroup G, ∀ g : G,
        K.toSubgroup ≤ H.toSubgroup.map (MulAut.conj g).toMonoidHom → K ∈ 𝒞) ∧
      ∀ H ∈ 𝒞', ∀ K : ClosedSubgroup G, ∀ g : G,
        K.toSubgroup ≤ H.toSubgroup.map (MulAut.conj g).toMonoidHom → K ∈ 𝒞' :=
  ⟨h.1, h.2.1⟩

end FamilyPair.Widening.IsAdjacentOverZ
