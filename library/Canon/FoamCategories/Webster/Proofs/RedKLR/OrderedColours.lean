import Canon.FoamCategories.Webster.Proofs.RedKLR.ColourEmbedding

/-!
# Colour sequences with the red labels in increasing order

A colour sequence of the content of a row is that of a triple exactly when its red labels increase,
so a part of such a sequence, with labels renamed in their order, is again one of a triple.

## Main statements

* `FloerLinks.Webster.RedKLR.exists_embedSeq_eq`: increasing red labels give a triple.
* `FloerLinks.Webster.RedKLR.pairwise_getRight_of_sublist`: parts keep the order.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u

open Canon Canon.Stendhal
open scoped Classical

variable {I : Type u}

/-- The red labels of a line. -/
theorem filterMap_getRight_colours : ∀ (m : ℕ) (L : List (Option I)),
    (colours m L).filterMap Sum.getRight? = List.range' m (redCount L)
  | _, [] => by simp [colours, redCount]
  | m, none :: L => by
    simp [colours, redCount, filterMap_getRight_colours (m + 1) L, List.range'_succ]
  | m, some i :: L => by
    rw [colours, List.filterMap_cons_none rfl, filterMap_getRight_colours m L, redCount]

/-- A list of colours whose red labels count up from `m` is that of a line. -/
theorem colours_map_getLeft : ∀ (m n : ℕ) (L : List (I ⊕ ℕ)),
    L.filterMap Sum.getRight? = List.range' m n → colours m (L.map Sum.getLeft?) = L
  | _, _, [], _ => rfl
  | m, n, Sum.inl i :: L, h => by
    rw [List.filterMap_cons_none rfl] at h
    simp [colours, colours_map_getLeft m n L h]
  | m, n, Sum.inr c :: L, h => by
    rw [List.filterMap_cons_some (show Sum.getRight? (Sum.inr c : I ⊕ ℕ) = some c from rfl)] at h
    obtain _ | n := n
    · simp at h
    obtain ⟨rfl, h⟩ : c = m ∧ L.filterMap Sum.getRight? = List.range' (m + 1) n := by
      simpa [List.range'_succ] using h
    simp [colours, colours_map_getLeft (c + 1) n L h]

variable {μ : I →₀ ℕ} {n : ℕ}

/-- A sequence with increasing red labels is that of a triple. -/
theorem exists_toSeq_eq (v : Canon.KLR.Seq (redContent μ n))
    (h : (v.1.filterMap Sum.getRight?).Pairwise (· < ·)) : ∃ z : Triple μ n, z.toSeq = v := by
  have hperm : (v.1.filterMap Sum.getRight?).Perm (List.range n) := by
    refine Multiset.coe_eq_coe.1 ?_
    rw [← Multiset.filterMap_coe, v.2, toMultiset_redContent, Multiset.filterMap_add]
    simp only [Multiset.filterMap_map, Function.comp_def, Sum.getRight?_inl, Sum.getRight?_inr]
    rw [Multiset.filterMap_some]
    refine (congrArg (· + _) (Multiset.eq_zero_of_forall_notMem fun b hb => ?_)).trans (zero_add _)
    simp [Multiset.mem_filterMap] at hb
  have hrange : v.1.filterMap Sum.getRight? = List.range' 0 n := by
    rw [← List.range_eq_range']
    exact hperm.eq_of_pairwise (fun _ _ _ _ hab hba => absurd hba (lt_asymm hab)) h
      List.pairwise_lt_range
  refine ⟨⟨v.1.map Sum.getLeft?, ?_⟩, Canon.KLR.Seq.ext (colours_map_getLeft 0 n v.1 hrange)⟩
  rw [← Multiset.map_coe, v.2, toMultiset_redContent, Multiset.map_add, Multiset.map_map,
    Multiset.map_map]
  simp [Function.comp_def, Multiset.map_const', Finsupp.toMultiset_apply]

/-- A sequence of renamed colours with increasing red labels is that of a triple. -/
theorem exists_embedSeq_eq {f : ℕ ↪ ℕ} (hf : StrictMono f)
    (v : Canon.KLR.Seq (embedContent f μ n))
    (h : (v.1.filterMap Sum.getRight?).Pairwise (· < ·)) :
    ∃ z : Triple μ n, embedSeq f μ z = v := by
  obtain ⟨v, rfl⟩ := (Canon.KLR.seqEquiv (strandColour I f) rfl).surjective v
  have hv : (Canon.KLR.seqEquiv (strandColour I f) rfl v).1.filterMap Sum.getRight? =
      (v.1.filterMap Sum.getRight?).map f := by
    rw [Canon.KLR.seqEquiv_val, List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun c _ => ?_
    rcases c with i | c <;> rfl
  rw [hv, List.pairwise_map] at h
  obtain ⟨z, rfl⟩ := exists_toSeq_eq v (h.imp fun hab => hf.lt_iff_lt.1 hab)
  exact ⟨z, rfl⟩

/-- A part of a sequence of a triple has increasing red labels. -/
theorem pairwise_getRight_of_sublist {L : List (I ⊕ ℕ)} (w : Triple μ n)
    (h : L.Sublist w.toSeq.1) : (L.filterMap Sum.getRight?).Pairwise (· < ·) := by
  refine List.Pairwise.sublist (h.filterMap _) ?_
  show ((colours 0 w.1).filterMap Sum.getRight?).Pairwise (· < ·)
  rw [filterMap_getRight_colours]
  exact List.pairwise_lt_range'

end FloerLinks.Webster.RedKLR

end
