/-
The graph of tagged flips is the dual graph of the tagged arc complex.
-/
import Canon.MarkedSurface.TaggedArc.Associated.Proofs
import Canon.MarkedSurface.TaggedArc.Complex

/-!
# The dual graph of the tagged arc complex

On a bordered surface with marked points the tagged arc complex is a pseudomanifold: its maximal
simplices, the tagged triangulations, have the same number of vertices, and a simplex with one
vertex less lies in exactly two of them.  The graph of tagged flips is the dual graph of this
complex, so every tagged arc of a tagged triangulation has exactly one flip.

## Main results

* `Checks.DualGraph.exists_iso_taggedFlipGraph`: the graph of tagged flips is the dual graph.
* `Checks.DualGraph.finite_and_ncard_eq`, `Checks.DualGraph.ncard_cofaces`: the complex is a
  pseudomanifold.
-/

open MarkedSurface Set
open scoped Manifold ContDiff

namespace Checks.DualGraph

/-- The dual graph of a simplicial complex: its maximal simplices, two of which are joined when
they differ and have a set with one vertex less than each in common. -/
def dualGraph {α : Type*} (K : AbstractSimplicialComplex α) :
    SimpleGraph {s : Finset α // Maximal (· ∈ K) s} where
  Adj s t := s ≠ t ∧ ∃ f ⊆ s.1, f ⊆ t.1 ∧ f.card + 1 = s.1.card ∧ f.card + 1 = t.1.card
  symm := ⟨fun _ _ ⟨h, f, h1, h2, h3, h4⟩ => ⟨h.symm, f, h2, h1, h4, h3⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Two finite sets differ and have a common subset with one element less than each exactly when
each has one element outside the other. -/
theorem exists_common_iff {α : Type*} (s t : Finset α) :
    (s ≠ t ∧ ∃ f ⊆ s, f ⊆ t ∧ f.card + 1 = s.card ∧ f.card + 1 = t.card) ↔
      ((s : Set α) \ t).ncard = 1 ∧ ((t : Set α) \ s).ncard = 1 := by
  classical
  rw [← Finset.coe_sdiff, ← Finset.coe_sdiff, ncard_coe_finset, ncard_coe_finset]
  have h1 := Finset.card_sdiff_add_card_inter s t
  have h2 := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at h2
  constructor
  · rintro ⟨hne, f, hs, ht, h3, h4⟩
    have h5 := Finset.card_le_card (Finset.subset_inter hs ht)
    have h6 : (s \ t).card ≠ 0 := fun h => hne (Finset.eq_of_subset_of_card_le
      (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h)) (h4.symm.trans h3).le)
    omega
  · intro h
    refine ⟨fun e => ?_, s ∩ t, Finset.inter_subset_left, Finset.inter_subset_right, ?_, ?_⟩
    · subst e
      simp at h
    all_goals omega

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {M : Finset S}

/-- Compatibility of tagged arcs is symmetric. -/
theorem compatible_symm {α β : TaggedArc (𝓡∂ 2) M} (h : α.Compatible β) : β.Compatible α := by
  refine ⟨h.1.imp Eq.symm fun ⟨C, C', h1, h2, h3⟩ => ⟨C', C, h2, h1, inter_comm C C' ▸ h3⟩,
    fun hne x hx hx' => (h.2.1 hne.symm x hx' hx).symm, fun he => ?_⟩
  obtain ⟨x, hx, hx'⟩ := h.2.2 he.symm
  exact ⟨x, he ▸ hx, hx'.symm⟩

/-- The maximal simplices of the tagged arc complex are the finite tagged triangulations. -/
theorem maximal_iff [Nonempty (TaggedArc (𝓡∂ 2) M)] (s : Finset (TaggedArc (𝓡∂ 2) M)) :
    Maximal (· ∈ taggedArcComplex (𝓡∂ 2) M) s ↔
      IsTaggedTriangulation (s : Set (TaggedArc (𝓡∂ 2) M)) := by
  classical
  constructor
  · rintro ⟨hs, hmax⟩
    refine ⟨hs.2, fun α hα => ?_⟩
    refine hmax (y := insert α s) ⟨Finset.insert_nonempty α s, ?_⟩ (Finset.subset_insert α s)
      (Finset.mem_insert_self α s)
    rw [Finset.coe_insert]
    exact hs.2.insert fun β hβ _ => ⟨hα β hβ, compatible_symm (hα β hβ)⟩
  · intro h
    have hne : s.Nonempty := by
      by_contra hs
      obtain ⟨α⟩ := ‹Nonempty (TaggedArc (𝓡∂ 2) M)›
      rw [Finset.not_nonempty_iff_eq_empty] at hs
      simpa [hs] using h.2 α fun β hβ => by simp [hs] at hβ
    refine ⟨⟨hne, h.1⟩, fun t ht hst α hα => ?_⟩
    by_contra hαs
    exact hαs (h.2 α fun β hβ => ht.2 hα (hst hβ) fun e => hαs (e ▸ hβ))

variable [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {T T' : Set (TaggedArc (𝓡∂ 2) M)}

/-- The tagged triangulations of a bordered surface are finite and have the same number of tagged
arcs. -/
theorem finite_and_ncard_eq (hS : IsBordered o M) (hT : IsTaggedTriangulation T)
    (hT' : IsTaggedTriangulation T') : T.Finite ∧ T.ncard = T'.ncard := by
  classical
  rcases T'.eq_empty_or_nonempty with rfl | ⟨α, hα⟩
  · obtain rfl : T = ∅ := eq_empty_of_forall_notMem fun β _ => hT'.2 β fun _ h => h.elim
    exact ⟨finite_empty, rfl⟩
  · obtain ⟨⟨-, h⟩, -⟩ := taggedFlip_signedAdjacency_eq_matrixMutation_proved hS
      ((↑) : T' → TaggedArc (𝓡∂ 2) M) Subtype.val_injective (by rwa [Subtype.range_coe]) ⟨α, hα⟩
    rw [← Nat.card_coe_set_eq T']
    exact h T hT

/-- **The tagged arc complex is a pseudomanifold.**  A tagged triangulation of a bordered surface
without one of its tagged arcs lies in exactly two tagged triangulations. -/
theorem ncard_cofaces (hS : IsBordered o M) (hT : IsTaggedTriangulation T)
    {α : TaggedArc (𝓡∂ 2) M} (hα : α ∈ T) :
    {U | IsTaggedTriangulation U ∧ T \ {α} ⊆ U}.ncard = 2 := by
  classical
  obtain ⟨-, -, ⟨γ, ⟨hγ, hU⟩, huniq⟩, -⟩ := taggedFlip_signedAdjacency_eq_matrixMutation_proved hS
    ((↑) : T → TaggedArc (𝓡∂ 2) M) Subtype.val_injective (by rwa [Subtype.range_coe]) ⟨α, hα⟩
  have hr (β) : range (Function.update ((↑) : T → TaggedArc (𝓡∂ 2) M) ⟨α, hα⟩ β) =
      insert β (T \ {α}) := by
    rw [ArcSystem.range_update_eq Subtype.val_injective, Subtype.range_coe]
  rw [hr] at hU
  have hfin := (finite_and_ncard_eq hS hT hT).1
  have hcard := ncard_sdiff_singleton_add_one hα hfin
  have hγT : γ ∉ T := fun h => by
    have := (finite_and_ncard_eq hS hU hT).2
    rw [insert_eq_of_mem (show γ ∈ T \ {α} from ⟨h, hγ⟩)] at this
    omega
  have key : {U | IsTaggedTriangulation U ∧ T \ {α} ⊆ U} = {T, insert γ (T \ {α})} := by
    ext U
    refine ⟨fun ⟨hU', hsub⟩ => ?_, ?_⟩
    · obtain ⟨hfin', hU''⟩ := finite_and_ncard_eq hS hU' hT
      have h1 := ncard_sdiff_add_ncard_of_subset hsub hfin'
      obtain ⟨β, hβ⟩ := ncard_eq_one.1 (by omega : (U \ (T \ {α})).ncard = 1)
      have hβU : U = insert β (T \ {α}) := by
        rw [insert_eq, ← hβ, sdiff_union_of_subset hsub]
      by_cases h : β = α
      · exact Or.inl (by rw [hβU, h, insert_sdiff_singleton, insert_eq_of_mem hα])
      · exact Or.inr (by rw [mem_singleton_iff, hβU, huniq β ⟨h, by rwa [hr, ← hβU]⟩])
    · rintro (rfl | rfl)
      exacts [⟨hT, sdiff_subset⟩, ⟨hU, subset_insert _ _⟩]
  rw [key]
  exact ncard_pair fun h => hγT (h.symm.subset (mem_insert _ _))

/-- **The graph of tagged flips is the dual graph of the tagged arc complex.**  On a bordered
surface the maximal simplices are the tagged triangulations, and two of them are joined by a flip
exactly when they have a simplex of codimension one in common. -/
theorem exists_iso_taggedFlipGraph (hS : IsBordered o M) [Nonempty (TaggedArc (𝓡∂ 2) M)] :
    ∃ e : dualGraph (taggedArcComplex (𝓡∂ 2) M) ≃g taggedFlipGraph (𝓡∂ 2) M,
      ∀ s, (e s).1 = (s.1 : Set (TaggedArc (𝓡∂ 2) M)) := by
  refine ⟨⟨⟨fun s => ⟨s.1, (maximal_iff s.1).1 s.2⟩,
    fun T => ⟨(finite_and_ncard_eq hS T.2 T.2).1.toFinset, ?_⟩, fun s => ?_, fun T => ?_⟩, ?_⟩,
    fun _ => rfl⟩
  · rw [maximal_iff, Finite.coe_toFinset]
    exact T.2
  · exact Subtype.ext (Finset.coe_injective (Finite.coe_toFinset _))
  · exact Subtype.ext (Finite.coe_toFinset _)
  · intro s t
    exact (exists_common_iff s.1 t.1).symm.trans
      (and_congr_left fun _ => not_congr Subtype.ext_iff.symm)

end Checks.DualGraph
