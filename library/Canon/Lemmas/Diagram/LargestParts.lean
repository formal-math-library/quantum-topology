/-
The largest parts of a prime diagram with at most six ends.
-/
import Canon.Lemmas.Diagram.TenCrossings

/-!
# The largest parts with at most six ends

Let `S` be a part of a prime diagram with at most six ends and less than half of the crossings, and
let no such part be larger.  Let `B` be a largest part with at most six ends that lies outside `S`
and is not all that lies there.  Both have six ends, since a part with four ends can take in a
neighbour, and no part with at most six ends lies strictly between one of them and the outside of
the other.

## Main definition

* `Diagram.PD.IsLargestPair`: the sets `S` and `B`.

## Main results

* `Diagram.PD.IsPrime.exists_isLargestPair`: the second one exists.
* `Diagram.PD.IsLargestPair.eq_compl_left`, `Diagram.PD.IsLargestPair.eq_compl_right`: nothing lies
  between one of them and the outside of the other.
* `Diagram.PD.IsLargestPair.numTo_left_le`, `Diagram.PD.IsLargestPair.numTo_right_le`: no crossing
  between them is joined to one of them by two arcs.
-/

namespace Diagram

namespace PD

variable {D : PD} {S B X : Set D.Crossing} {c : D.Crossing}

/-- Two disjoint parts `S` and `B` with six ends, of which `S` has less than half of the crossings.
Of each part with at most six ends and the rest one has at most as many crossings as `S`, and if the
part lies outside `S`, then it has at most as many as `B` or is all that lies outside `S`. -/
structure IsLargestPair (D : PD) (S B : Set D.Crossing) : Prop where
  /-- A disc cuts out the first part. -/
  left : D.IsDiscPart S
  /-- A disc cuts out the second part. -/
  right : D.IsDiscPart B
  /-- The parts have no crossing in common. -/
  disjoint : Disjoint S B
  /-- Six arcs lead out of the first part. -/
  numOut_left : D.numOut S = 6
  /-- Six arcs lead out of the second part. -/
  numOut_right : D.numOut B = 6
  /-- The first part has less than half of the crossings. -/
  ncard_add_one_lt : S.ncard + 1 < Sᶜ.ncard
  /-- The second part is not larger than the first. -/
  ncard_right_le : B.ncard ≤ S.ncard
  /-- The first part is the largest one. -/
  ncard_le_left (X : Set D.Crossing) : D.numOut X ≤ 6 → X.ncard ≤ S.ncard ∨ Xᶜ.ncard ≤ S.ncard
  /-- The second part is the largest one outside the first. -/
  ncard_le_right (X : Set D.Crossing) : Disjoint S X → X ≠ Sᶜ → D.numOut X ≤ 6 →
    X.ncard ≤ B.ncard

namespace IsLargestPair

/-- No part with at most six ends lies between the first part and the outside of the second. -/
theorem eq_compl_right (h : D.IsLargestPair S B) (hX : S ⊂ X) (hXB : Disjoint X B)
    (h6 : D.numOut X ≤ 6) : X = Bᶜ := by
  have h1 := (h.ncard_le_left X h6).resolve_left (Set.ncard_lt_ncard hX (Set.toFinite _)).not_ge
  have h2 := h.ncard_le_right Xᶜ (Set.disjoint_compl_right_iff_subset.2 hX.1)
    (fun h => hX.ne (compl_injective h).symm) (by rwa [numOut_compl])
  rw [Set.eq_of_subset_of_ncard_le (Set.subset_compl_iff_disjoint_left.2 hXB) h2, compl_compl]

/-- No part with at most six ends lies between the second part and the outside of the first. -/
theorem eq_compl_left (h : D.IsLargestPair S B) (hX : B ⊂ X) (hXS : Disjoint X S)
    (h6 : D.numOut X ≤ 6) : X = Sᶜ := by
  by_contra hne
  exact (Set.ncard_lt_ncard hX (Set.toFinite _)).not_ge (h.ncard_le_right X hXS.symm hne h6)

/-- No crossing outside the first part is joined to it by two arcs. -/
theorem numTo_left_le (h : D.IsLargestPair S B) (hP : D.IsPrime) (hc : c ∉ S) :
    D.numTo c S ≤ 1 := by
  obtain ⟨x, hx⟩ := h.left.nonempty
  have h1 := numOut_insert hc (hP.edge_fst_ne_self (ne_of_mem_of_not_mem hx hc) c)
  have h2 := Set.ncard_insert_of_notMem hc
  have h3 := Set.ncard_add_ncard_compl S
  have h4 := Set.ncard_add_ncard_compl (insert c S)
  have h5 := h.ncard_add_one_lt
  have h6 := h.numOut_left
  by_contra h7
  have h8 := h.ncard_le_left (insert c S) (by omega)
  lia

/-- No crossing outside both parts is joined to the second one by two arcs. -/
theorem numTo_right_le (h : D.IsLargestPair S B) (hP : D.IsPrime) (hc : c ∉ S) (hc' : c ∉ B) :
    D.numTo c B ≤ 1 := by
  obtain ⟨x, hx⟩ := h.left.nonempty
  have h1 := numOut_insert hc' (hP.edge_fst_ne_self (ne_of_mem_of_not_mem hx hc) c)
  have h2 := Set.ncard_insert_of_notMem hc'
  have h3 := h.ncard_add_one_lt
  have h4 := h.ncard_right_le
  have h5 := h.numOut_right
  by_contra h6
  rw [h.eq_compl_left (Set.ssubset_insert hc')
    (Set.disjoint_insert_left.2 ⟨hc, h.disjoint.symm⟩) (by lia)] at h2
  omega

end IsLargestPair

/-- **Outside a largest part there is a second one.** -/
theorem IsPrime.exists_isLargestPair (hP : D.IsPrime) (hSn : S.Nonempty) (hS6 : D.numOut S ≤ 6)
    (hlt : S.ncard + 1 < Sᶜ.ncard)
    (hSle : ∀ X, D.numOut X ≤ 6 → X.ncard ≤ S.ncard ∨ Xᶜ.ncard ≤ S.ncard) :
    ∃ B, D.IsLargestPair S B := by
  have hcard (X : Set D.Crossing) : X.ncard + Xᶜ.ncard = D.numCrossings := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hSc := hcard S
  have hSn' : Sᶜ.Nonempty := (Set.ncard_pos (Set.toFinite _)).1 (by lia)
  have hS0 := (Set.ncard_pos (Set.toFinite _)).2 hSn
  have hloop := hP.edge_fst_ne_self (x := ⟨0, by lia⟩) (y := ⟨1, by lia⟩) (by simp)
  have hins {X : Set D.Crossing} {c : D.Crossing} (h4 : D.numOut X = 4) (hc : c ∉ X)
      (hi : ∃ i, (D.edge (c, i)).1 ∈ X) : D.numOut (insert c X) ≤ 6 := by
    have h2 := numOut_insert hc (hloop c)
    have h3 := numTo_pos_iff.2 hi
    lia
  have hfour {X : Set D.Crossing} (hX : X.Nonempty) (hX' : Xᶜ.Nonempty) (h6 : D.numOut X ≤ 6)
      (h4 : D.numOut X ≠ 4) : D.numOut X = 6 := by
    obtain ⟨k, hk⟩ := D.even_numOut X
    have h2 := hP.four_le_numOut hX hX'
    lia
  have hSd := hP.isDiscPart_of_numOut_lt hSn (by omega)
  have hS4 : D.numOut S ≠ 4 := fun h4 => by
    obtain ⟨c, hc, hi, -⟩ := hP.exists_next_crossing hSd hSn'
    have h2 := Set.ncard_insert_of_notMem hc
    have h3 := hSle _ (hins h4 hc hi)
    have h5 := hcard (insert c S)
    lia
  obtain ⟨B, ⟨hBS, hBne, hB6⟩, hB⟩ := Set.exists_max_image {X : Set D.Crossing | Disjoint S X ∧
    X ≠ Sᶜ ∧ D.numOut X ≤ 6} Set.ncard (Set.toFinite _)
    ⟨∅, Set.disjoint_empty S, hSn'.ne_empty.symm, by simp [numOut]⟩
  obtain ⟨c, hc⟩ := hSn'
  have hB1 := hB {c} ⟨Set.disjoint_singleton_right.2 hc, fun h => by
    rw [← h, Set.ncard_singleton] at hlt
    lia, by rw [numOut_singleton (hloop c)]; lia⟩
  rw [Set.ncard_singleton] at hB1
  have hBn : B.Nonempty := (Set.ncard_pos (Set.toFinite _)).1 hB1
  have hBsub : B ⊆ Sᶜ := Set.subset_compl_iff_disjoint_left.2 hBS
  have hBle : B.ncard ≤ S.ncard := (hSle B hB6).resolve_right fun h => hBne (by
    rw [Set.eq_of_subset_of_ncard_le (Set.subset_compl_comm.1 hBsub) h, compl_compl])
  have hB4 : D.numOut B ≠ 4 := fun h4 => by
    obtain ⟨d, hd, hdS, hdB⟩ := (hSd.compl ⟨c, hc⟩).exists_arc hBsub hBn
      (Set.sdiff_nonempty.2 fun h => hBne (hBsub.antisymm h))
    have h2 := Set.ncard_insert_of_notMem hdB
    have h3 := hB (insert (D.edge d).1 B) ⟨Set.disjoint_insert_right.2 ⟨hdS, hBS⟩, fun h => by
      rw [h] at h2
      lia, hins h4 hdB ⟨(D.edge d).2, by rwa [Prod.mk.eta, D.edge_edge]⟩⟩
    lia
  have hBc : Bᶜ.Nonempty := hSn.mono (Set.subset_compl_comm.1 hBsub)
  exact ⟨B, hSd, hP.isDiscPart_of_numOut_lt hBn (by lia), hBS, hfour hSn ⟨c, hc⟩ hS6 hS4,
    hfour hBn hBc hB6 hB4, hlt, hBle, hSle, fun X h h' h6 => hB X ⟨h, h', h6⟩⟩

end PD

end Diagram
