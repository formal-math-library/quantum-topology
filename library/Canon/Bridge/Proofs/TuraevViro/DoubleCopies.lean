/-
Doubles made of two copies.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.Node
import Canon.Other.Proofs.Lemmas.Manifold.Double.Existence
import Canon.Other.Proofs.Lemmas.Manifold.DoubleSwap

/-!
# Doubles made of two copies

* `Canon.exists_isDouble_of_copies`: a closed connected oriented 3-manifold made of two copies of
  an oriented manifold glued along the boundary by the identity is its double, in one of its
  orientations.
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace Canon

/-- A closed connected oriented 3-manifold made of two copies of an oriented manifold glued along
the boundary by the identity is a double, of the manifold or of its reverse. -/
theorem exists_isDouble_of_copies {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : ManifoldOrientation (𝓡∂ 3) M) (hne : ((𝓡∂ 3).boundary M).Nonempty)
    [ConnectedSpace M] (N : ClosedOrientedManifold 3) {g₁ g₂ : M → N.carrier}
    (h₁ : IsClosedEmbedding g₁) (h₂ : IsClosedEmbedding g₂)
    (hun : range g₁ ∪ range g₂ = univ)
    (heq : ∀ x y, g₁ x = g₂ y ↔ x = y ∧ x ∈ (𝓡∂ 3).boundary M) :
    ∃ (o' : ManifoldOrientation (𝓡∂ 3) M) (D : ClosedOrientedManifold 3),
      IsDouble o' D.orientation ∧ AreOrientedHomeomorphic D.orientation N.orientation := by
  obtain ⟨D, i, j, hD⟩ := exists_isDouble M o
  have hij : ∀ x y, i x = j y ↔ x = y ∧ x ∈ (𝓡∂ 3).boundary M := fun x y => by
    refine ⟨fun h => ?_, fun ⟨h, hx⟩ => h ▸ hD.eq_on_boundary x hx⟩
    obtain ⟨z, hz, hzx⟩ : i x ∈ i '' (𝓡∂ 3).boundary M :=
      hD.inter_eq ▸ ⟨mem_range_self x, y, h.symm⟩
    obtain rfl := hD.isClosedEmbedding_left.injective hzx
    exact ⟨hD.isClosedEmbedding_right.injective ((hD.eq_on_boundary z hz).symm.trans h), hz⟩
  classical
  have hsplit : ∀ z, (∃ x, i x = z) ∨ ∃ y, j y = z := fun z => by
    simpa [hD.union_eq] using (mem_union z (range i) (range j)).1 (hD.union_eq ▸ mem_univ z)
  let Φ : D.carrier → N.carrier := fun z =>
    if h : ∃ x, i x = z then g₁ h.choose else g₂ ((hsplit z).resolve_left h).choose
  have hΦi : ∀ x, Φ (i x) = g₁ x := fun x => by
    have h : ∃ x', i x' = i x := ⟨x, rfl⟩
    simp only [Φ, dif_pos h, hD.isClosedEmbedding_left.injective h.choose_spec]
  have hΦj : ∀ y, Φ (j y) = g₂ y := fun y => by
    by_cases h : ∃ x, i x = j y
    · simp only [Φ, dif_pos h]
      exact (heq _ _).2 ((hij _ _).1 h.choose_spec)
    · simp only [Φ, dif_neg h]
      exact congrArg g₂ (hD.isClosedEmbedding_right.injective
        ((hsplit (j y)).resolve_left h).choose_spec)
  have hinj : Function.Injective Φ := fun z z' he => by
    rcases hsplit z with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases hsplit z' with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
      simp only [hΦi, hΦj] at he
    · rw [h₁.injective he]
    · exact (hij _ _).2 ((heq _ _).1 he)
    · exact ((hij _ _).2 ((heq _ _).1 he.symm)).symm
    · rw [h₂.injective he]
  have hsurj : Function.Surjective Φ := fun w => by
    rcases hun ▸ mem_univ w with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨i x, hΦi x⟩
    · exact ⟨j x, hΦj x⟩
  have hcont : Continuous Φ := by
    refine continuousOn_univ.1 (hD.union_eq ▸ ContinuousOn.union_of_isClosed ?_ ?_
      hD.isClosedEmbedding_left.isClosed_range hD.isClosedEmbedding_right.isClosed_range)
    · rw [continuousOn_iff_continuous_domRestrict,
        hD.isClosedEmbedding_left.isEmbedding.toHomeomorph.isQuotientMap.continuous_iff]
      exact h₁.continuous.congr fun x => (hΦi x).symm
    · rw [continuousOn_iff_continuous_domRestrict,
        hD.isClosedEmbedding_right.isEmbedding.toHomeomorph.isQuotientMap.continuous_iff]
      exact h₂.continuous.congr fun x => (hΦj x).symm
  let Ψ : D.carrier ≃ₜ N.carrier :=
    hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hinj, hsurj⟩)
  have hDc : ConnectedSpace D.carrier := IsDouble.connectedSpace ⟨i, j, hD⟩ hne
  have : ConnectedSpace N.carrier := Ψ.surjective.connectedSpace Ψ.continuous
  rcases isTopologicallyOrientationPreserving_or_neg_of_homeomorph (M := D) (N := N) Ψ with h | h
  · exact ⟨o, D, ⟨i, j, hD⟩, ⟨Ψ, h⟩⟩
  · refine ⟨-o, ⟨D.carrier, -D.orientation⟩, ⟨i, j, ?_⟩, ⟨Ψ, ?_⟩⟩
    · exact ⟨hD.isClosedEmbedding_left, hD.isClosedEmbedding_right,
        hD.preserving.neg_neg_orientations, hD.reversing.neg_neg_orientations,
        hD.union_eq, hD.inter_eq, hD.eq_on_boundary⟩
    · simpa using h.neg_neg_orientations

end Canon

end
