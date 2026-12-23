/-
Parts of a diagram with all that lies in a hole, and closed curves.
-/
import Canon.Lemmas.Diagram.KnotDarts
import Canon.Lemmas.Diagram.TurnedRim

/-!
# What a sketch says without a further step

A sketch of a diagram may show that the diagram is not allowed, although no union of the known
pieces has too few ends.  All that lies in one of the holes may be added to such a union, even if
nobody knows how many crossings these are.  And some known arcs may make up a closed curve, while
the diagram is one of a knot.

## Main results

* `RefinedNotions.Sketch.IsDrawn.exists_hole`: the arcs that lead out of a union of pieces and all that
  lies in a hole.
* `RefinedNotions.Sketch.IsDrawn.false_of_curve`: in a diagram of a knot no curve is closed beside the
  first piece.
-/

open Diagram

namespace RefinedNotions.Sketch

variable {D : PD} {s : Sketch} {V : ℕ → Set D.Crossing} {φ : ℕ → D.Dart} {l : List ℕ} {k n w : ℕ}

/-- **A union of pieces and all that lies in a hole.**  The crossings `C` lie in the hole with the
ends `l`.  The arcs that lead out of the pieces with the bits `U` and `C` leave these pieces at an
end that is not one of the hole, or they lead from `C` to one of the other pieces. -/
theorem IsDrawn.exists_hole (h : s.IsDrawn D V φ) (hD : D.numPieces ≤ 1) (hl : l ∈ s.holes) :
    ∃ C : Set D.Crossing, Disjoint {c | ∃ v < s.pieces.length, c ∈ V v} C ∧ ∀ U,
      D.numOut (unionOf s.pieces.length V U ∪ C) +
        2 * (s.inner U + l.countP fun q => U.testBit (q / 16)) ≤
          Piece.total Piece.ends s.pieces U + l.length := by
  classical
  by_cases hl0 : l = []
  · exact ⟨∅, Set.disjoint_empty _, fun U => by simpa [hl0] using h.numOut_le U⟩
  have hlh : ∀ q ∈ l, q ∈ s.holes.flatten := fun q hq => List.mem_flatten_of_mem hl hq
  have hlc : ∀ q ∈ l, q ∈ s.codes := fun q hq => List.mem_append_right _ (hlh q hq)
  obtain ⟨C, hC, -, hC1, hC2⟩ := (h.hasHoles.perm ((List.perm_cons_erase hl).map _)).fill hD (by
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil l hl0
    exact ⟨(φ q).1, q / 16, h.div_lt (hlc q hq), h.fst_mem q (hlh q hq)⟩)
  refine ⟨C, hC, fun U => ?_⟩
  set Y := unionOf s.pieces.length V U ∪ C with hY
  set A := s.arcs.filter fun e => U.testBit (e.1 / 16) && U.testBit (e.2 / 16) with hA
  set E := A.map Prod.fst ++ A.map Prod.snd ++ l.filter fun q => U.testBit (q / 16) with hE
  set F := l.filter fun q => !U.testBit (q / 16) with hF
  have hmem : ∀ e ∈ A, e ∈ s.arcs ∧ U.testBit (e.1 / 16) = true ∧ U.testBit (e.2 / 16) = true :=
    fun e he => by simpa [hA] using he
  have hEn : E.Nodup := by
    refine h.nodup.sublist ?_
    refine ((List.filter_sublist.map _).append (List.filter_sublist.map _)).append ?_
    exact List.filter_sublist.trans (List.sublist_flatten_of_mem hl)
  have hcode : ∀ q ∈ s.codes, U.testBit (q / 16) = true → q ∈ endCodes s.pieces U 0 := by
    intro q hq hU
    obtain ⟨p, hp, hp'⟩ := h.isCode q hq
    exact mem_endCodes (Nat.zero_le _) hp hp' hU
  have hEQ : E.toFinset ⊆ (endCodes s.pieces U 0).toFinset := by
    intro q hq
    rw [List.mem_toFinset] at hq ⊢
    rcases List.mem_append.1 hq with hq | hq
    · rcases List.mem_append.1 hq with hq | hq <;> obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq <;>
        obtain ⟨h1, h2, h3⟩ := hmem e he
      · exact hcode _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h1))) h2
      · exact hcode _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h1))) h3
    · exact hcode q (hlc q (List.mem_filter.1 hq).1) (List.mem_filter.1 hq).2
  have hout : ∀ d : D.Dart, (D.edge d).1 ∉ Y → D.edge d ∈ l.map φ →
      ∃ q ∈ F, D.edge (φ q) = d ∧ U.testBit (q / 16) = false := by
    intro d hd h1
    obtain ⟨q, hq, hqd⟩ := List.mem_map.1 h1
    have h2 : U.testBit (q / 16) = false := by
      rw [← Bool.not_eq_true]
      intro h2
      refine hd (Or.inl ⟨q / 16, h.div_lt (hlc q hq), h2, ?_⟩)
      rw [← hqd]
      exact h.fst_mem q (hlh q hq)
    exact ⟨q, List.mem_filter.2 ⟨hq, by rw [h2]; rfl⟩, by rw [hqd, D.edge_edge], h2⟩
  have hsub : {d : D.Dart | d.1 ∈ Y ∧ (D.edge d).1 ∉ Y} ⊆
      (fun q => if U.testBit (q / 16) then φ q else D.edge (φ q)) ''
        (((endCodes s.pieces U 0).toFinset \ E.toFinset) ∪ F.toFinset : Finset ℕ) := by
    rintro d ⟨hd, hd'⟩
    have key : D.edge d ∈ l.map φ → d ∈ (fun q => if U.testBit (q / 16) then φ q else
        D.edge (φ q)) '' (((endCodes s.pieces U 0).toFinset \ E.toFinset) ∪ F.toFinset :
          Finset ℕ) := fun h1 => by
      obtain ⟨q, hq, hqd, hU⟩ := hout d hd' h1
      exact ⟨q, Finset.mem_coe.2 (Finset.mem_union_right _ (List.mem_toFinset.2 hq)), by
        dsimp only
        rw [hU, if_neg (by simp), hqd]⟩
    have hdC : (D.edge d).1 ∉ C := fun h1 => hd' (Or.inr h1)
    rcases hd with hd | hd
    · obtain ⟨q, ⟨p, hp, hp'⟩, hU, rfl, hq⟩ := h.exists_code U d hd fun h1 => hd' (Or.inl h1)
      by_cases hql : q ∈ l
      · exact key (hC2 _ (List.mem_map_of_mem hql) hdC)
      refine ⟨q, Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨List.mem_toFinset.2
        (mem_endCodes (Nat.zero_le _) hp hp' hU), fun h1 => ?_⟩)), if_pos hU⟩
      rcases List.mem_append.1 (List.mem_toFinset.1 h1) with h1 | h1
      · rcases List.mem_append.1 h1 with h1 | h1 <;> obtain ⟨e, he, h2⟩ := List.mem_map.1 h1 <;>
          obtain ⟨h3, h4, h5⟩ := hmem e he
        · exact (hq e h3 h4 h5).1 h2
        · exact (hq e h3 h4 h5).2 h2
      · exact hql (List.mem_filter.1 h1).1
    · exact key (hC1 d hd hdC)
  have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  rw [Set.ncard_coe_finset] at h1
  have h2 := Finset.card_union_le ((endCodes s.pieces U 0).toFinset \ E.toFinset) F.toFinset
  have h3 := List.toFinset_card_le F
  have h4 := List.toFinset_card_le (endCodes s.pieces U 0)
  have h5 := Finset.card_le_card hEQ
  have h6 : s.inner U = A.length := List.countP_eq_length_filter
  have h7 : (l.countP fun q => U.testBit (q / 16)) + F.length = l.length := by
    rw [hF, ← List.countP_eq_length_filter]
    have := List.length_eq_countP_add_countP (fun q => U.testBit (q / 16)) (l := l)
    simpa using this.symm
  have h8 : E.toFinset.card = A.length + A.length + l.countP fun q => U.testBit (q / 16) := by
    rw [List.toFinset_card_of_nodup hEn, hE, List.length_append, List.length_append,
      List.length_map, List.length_map, List.countP_eq_length_filter]
  rw [Finset.card_sdiff_of_subset hEQ] at h2
  rw [length_endCodes] at h4
  rw [PD.numOut, h6]
  omega

/-- **A closed curve of known arcs.**  If some ends of single crossings contain with each end the
opposite one and the other end of its arc, then the diagram is not one of a knot, since there are
other ends. -/
theorem IsDrawn.false_of_curve (h : s.IsDrawn D V φ) (hP : D.IsPrime) (hD : D.numComponentsB = 1)
    (hs : s.pieces = ⟨n, w, false⟩ :: List.replicate k ⟨4, 1, true⟩)
    (hX : D.IsRim (V 0) ((List.range n).map φ)) (hn : n ≠ 0) {C : Set ℕ} (hC : C.Nonempty)
    (hC' : ∀ q ∈ C, s.IsCode q ∧ 16 ≤ q ∧ furtherEnd 2 q ∈ C ∧
      ∃ x ∈ C, (q, x) ∈ s.arcs ∨ (x, q) ∈ s.arcs) : False := by
  have h1 := PD.eq_univ_of_numComponents_eq_one hD (S := φ '' C) (hC.image φ) ?_ ?_
  · obtain ⟨q, hq, hq'⟩ := h1.ge (Set.mem_univ (φ 0))
    obtain ⟨h2, h3, -⟩ := hC' q hq
    have h4 := h.eq_of_eq hP hs hX hn h2 ⟨⟨n, w, false⟩, by rw [hs]; rfl, by dsimp only; omega⟩ hq'
    omega
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨-, -, -, x, hx, hqx⟩ := hC' q hq
    refine ⟨x, hx, ?_⟩
    rcases hqx with h2 | h2
    · exact (h.edge_eq _ h2).symm
    · rw [← h.edge_eq _ h2, D.edge_edge]
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h2, h3, h4, -⟩ := hC' q hq
    exact ⟨_, h4, (h.furtherEnd_eq (j := 2) hs h2 h3).2⟩

end RefinedNotions.Sketch
