/-
The rank of a set of edges as the size of its largest forests.
-/
import Canon.Lemmas.Graph.TreeRank

/-!
# The rank function of a multigraph

In a finite multigraph the rank `r(A) = |V(G)| - κ(A)` of a set of edges,
ellis-monaghan-merino-tutte p. 3, is the largest size of a forest contained in `A`, and the nullity
`n(A) = |A| - r(A)` is the least number of edges whose removal leaves a forest: `r` is the rank
function of the cycle matroid.

## Main results

* `Checks.GraphRank.isGreatest_rank`
* `Checks.GraphRank.isLeast_nullity`
-/

namespace Checks.GraphRank

open Graph

variable {α β : Type*} {G : Graph α β}

/-- A finite set of edges spans a forest exactly when its rank is its number of elements. -/
theorem isAcyclic_restrict_iff (hV : V(G).Finite) {F : Set β} (hF : F.Finite) (hE : F ⊆ E(G)) :
    (G.restrict F).IsAcyclic ↔ G.rank F = F.ncard := by
  have h := isAcyclic_restrict_iff_rank_eq_card hV (S := hF.toFinset) (by rwa [hF.coe_toFinset])
  rwa [hF.coe_toFinset, ← Set.ncard_eq_toFinset_card F hF] at h

/-- Every finite set of edges contains a forest of the same rank. -/
theorem exists_isAcyclic_restrict (hV : V(G).Finite) {A : Set β} (hA : A.Finite)
    (hE : A ⊆ E(G)) : ∃ F ⊆ A, (G.restrict F).IsAcyclic ∧ G.rank F = G.rank A := by
  induction hn : A.ncard using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases h : (G.restrict A).IsAcyclic
    · exact ⟨A, subset_rfl, h, rfl⟩
    · simp only [IsAcyclic, not_forall] at h
      obtain ⟨e, he, hb⟩ := h
      have heA : e ∈ A := he.2
      have h1 := rank_insert_le hV (A \ {e}) e
      have h2 := rank_le_rank_of_subset (G := G) hV (Set.sdiff_subset (s := A) (t := {e}))
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem heA] at h1
      have h3 : G.rank A ≠ G.rank (A \ {e}) + 1 := fun h3 =>
        hb ((isBridge_restrict_iff_rank hV heA (hE heA)).2 h3)
      obtain ⟨F, hFA, hF, hr⟩ := ih _ (hn ▸ Set.ncard_sdiff_singleton_lt_of_mem heA hA)
        (A := A \ {e}) hA.sdiff (Set.sdiff_subset.trans hE) rfl
      exact ⟨F, hFA.trans Set.sdiff_subset, hF, by omega⟩

/-- **The rank of a set of edges is the largest size of a forest in it.** -/
theorem isGreatest_rank (hV : V(G).Finite) (hE : E(G).Finite) (A : Set β) :
    IsGreatest {n | ∃ F ⊆ E(G) ∩ A, (G.restrict F).IsAcyclic ∧ F.ncard = n} (G.rank A) := by
  have hA : (E(G) ∩ A).Finite := hE.subset Set.inter_subset_left
  constructor
  · obtain ⟨F, hFA, hF, hr⟩ := exists_isAcyclic_restrict hV hA Set.inter_subset_left
    refine ⟨F, hFA, hF, ?_⟩
    rw [← (isAcyclic_restrict_iff hV (hA.subset hFA) (hFA.trans Set.inter_subset_left)).1 hF, hr,
      rank_edgeSet_inter]
  · rintro _ ⟨F, hFA, hF, rfl⟩
    rw [← (isAcyclic_restrict_iff hV (hA.subset hFA) (hFA.trans Set.inter_subset_left)).1 hF]
    exact rank_le_rank_of_subset hV (hFA.trans Set.inter_subset_right)

/-- **The nullity of a set of edges is the least number of its edges whose removal leaves a
forest.** -/
theorem isLeast_nullity (hV : V(G).Finite) (hE : E(G).Finite) (A : Set β) :
    IsLeast {n | ∃ R ⊆ E(G) ∩ A, (G.restrict ((E(G) ∩ A) \ R)).IsAcyclic ∧ R.ncard = n}
      (G.nullity A) := by
  have hA : (E(G) ∩ A).Finite := hE.subset Set.inter_subset_left
  obtain ⟨⟨F, hFA, hF, hn⟩, hmax⟩ := isGreatest_rank hV hE A
  constructor
  · refine ⟨(E(G) ∩ A) \ F, Set.sdiff_subset, ?_, ?_⟩
    · rwa [Set.sdiff_sdiff_cancel_left hFA]
    · rw [nullity, ← hn, Set.ncard_sdiff hFA (hA.subset hFA)]
  · rintro _ ⟨R, hRA, hR, rfl⟩
    have h := hmax ⟨(E(G) ∩ A) \ R, Set.sdiff_subset, hR, rfl⟩
    rw [Set.ncard_sdiff hRA (hA.subset hRA)] at h
    rw [nullity]
    omega

end Checks.GraphRank
