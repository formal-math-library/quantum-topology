/-
Parts of a prime diagram with eight ends that are as large as possible.
-/
import Canon.Lemmas.Diagram.EightEnds

/-!
# The largest part with eight ends

Let every part of a prime diagram with at most six ends be small, or let its complement be so.  Then
a part with four ends is smaller still, since it can take in a neighbour, and a part with eight ends
that is not connected consists of two parts with four ends.  So the largest part with eight ends and
at most half of the crossings is cut out by a disc, unless it is very small.

## Main definition

* `Diagram.PD.endLimit`: how many ends are too few for a number of crossings.

## Main results

* `Diagram.PD.IsPrime.exists_box`: the part at which a search for large parts with eight ends
  begins.
-/

namespace Diagram

namespace PD

variable {D : PD} {X : Set D.Crossing}

/-- The crossings of a part and those of its complement. -/
theorem ncard_add_ncard_compl (X : Set D.Crossing) : X.ncard + Xᶜ.ncard = D.numCrossings := by
  rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- If parts with six ends are small, then parts with four ends are smaller still. -/
theorem IsPrime.ncard_lt_of_numOut_le_four (hD : D.IsPrime) {a : ℕ}
    (h6 : ∀ X : Set D.Crossing, D.numOut X ≤ 6 → X.ncard ≤ a ∨ Xᶜ.ncard ≤ a) (ha : 0 < a)
    (hn : 2 * a + 1 < D.numCrossings) (h : D.numOut X ≤ 4) : X.ncard < a ∨ Xᶜ.ncard < a := by
  wlog hX : X.ncard ≤ a generalizing X
  · have h1 := this (X := Xᶜ) (by rwa [numOut_compl]) ((h6 X (by omega)).resolve_left hX)
    rwa [compl_compl, or_comm] at h1
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact Or.inl (by simpa using ha)
  have h1 := ncard_add_ncard_compl X
  obtain ⟨c, hc, hi, -⟩ := hD.exists_next_crossing
    (hD.isDiscPart_of_numOut_lt ⟨x, hx⟩ (by omega)) ((Set.ncard_pos (Set.toFinite _)).1 (by omega))
  have h2 := numOut_insert hc (hD.edge_fst_ne_self (fun h : c = x => hc (h ▸ hx)) c)
  have h3 : 0 < D.numTo c X := numTo_pos_iff.2 hi
  have h4 := h6 (insert c X) (by omega)
  have h5 := Set.ncard_insert_of_notMem hc (Set.toFinite _)
  have h6 := ncard_add_ncard_compl (insert c X)
  omega

/-- If parts with four ends are small, then so is a part with eight ends that is not connected. -/
theorem IsPrime.ncard_le_of_not_preconnected (hD : D.IsPrime) {b : ℕ}
    (h4 : ∀ X : Set D.Crossing, D.numOut X ≤ 4 → X.ncard ≤ b ∨ Xᶜ.ncard ≤ b) (h : D.numOut X ≤ 8)
    (hX : ¬((SimpleGraph.fromRel D.Adj).induce X).Preconnected) :
    X.ncard ≤ 2 * b ∨ Xᶜ.ncard < b := by
  simp only [SimpleGraph.preconnected_iff_closed, not_forall] at hX
  obtain ⟨K, hK, ⟨x, hx⟩, hcl, hKX⟩ := hX
  obtain ⟨y, hyX, hyK⟩ : (X \ K).Nonempty := Set.sdiff_nonempty.2 fun h => hKX (hK.antisymm h)
  have h1 := numOut_union (D := D) (S := K) (K := X \ K) (fun d hd hd' => hd'.2 (hcl _ hd _ hd'.1
    ((SimpleGraph.fromRel_adj _ _ _).2 ⟨fun e => hd'.2 (e ▸ hd), Or.inl ⟨d.2, rfl⟩⟩)))
    Set.disjoint_sdiff_right
  rw [Set.union_sdiff_cancel hK] at h1
  have h2 := hD.four_le_numOut ⟨x, hx⟩ ⟨y, hyK⟩
  have h3 := hD.four_le_numOut (S := X \ K) ⟨y, hyX, hyK⟩ ⟨x, fun h => h.2 hx⟩
  have h5 := h4 K (by omega)
  have h6 := h4 (X \ K) (by omega)
  have h7 := Set.ncard_sdiff_add_ncard_of_subset hK
  have h8 := ncard_add_ncard_compl X
  have h9 := ncard_add_ncard_compl K
  have h10 := ncard_add_ncard_compl (X \ K)
  have h11 := (Set.ncard_pos (Set.toFinite K)).2 ⟨x, hx⟩
  have h12 := (Set.ncard_pos (Set.toFinite (X \ K))).2 ⟨y, hyX, hyK⟩
  omega

/-- A part with `c` crossings has more ends than this number if fewer than `b` crossings may have
four ends, at most `4` crossings six ends, and at most `s` crossings eight ends. -/
def endLimit (b s c : ℕ) : ℕ := if c < b then 2 else if c < 5 then 4 else if c ≤ s then 6 else 8

/-- **Where the search begins.** -/
theorem IsPrime.exists_box (hD : D.IsPrime) (hn : 14 ≤ D.numCrossings)
    (h6 : ∀ X : Set D.Crossing, D.numOut X ≤ 6 → X.ncard ≤ 4 ∨ Xᶜ.ncard ≤ 4)
    (h8 : ∀ X : Set D.Crossing, D.numOut X ≤ 8 → X.ncard ≤ Xᶜ.ncard → X.ncard + 1 < Xᶜ.ncard) :
    ∃ (X : Set D.Crossing) (b s : ℕ), D.IsDiscPart X ∧ 2 * s + 2 ≤ D.numCrossings ∧
      (D.numOut X = 8 ∧ X.ncard = s ∧ (b = 3 ∧ (s = 5 ∨ s = 6) ∨ b = 4 ∧ 7 ≤ s) ∨
        D.numOut X = 4 ∧ (X.ncard = 1 ∧ b = 3 ∧ s = 4 ∨ X.ncard = 3 ∧ b = 4 ∧ s = 6)) ∧
      ∀ Y : Set D.Crossing, Y.Nonempty → Yᶜ.Nonempty →
        endLimit b s Y.ncard < D.numOut Y ∨ endLimit b s Yᶜ.ncard < D.numOut Y := by
  classical
  have h4 : ∀ X : Set D.Crossing, D.numOut X ≤ 4 → X.ncard ≤ 3 ∨ Xᶜ.ncard ≤ 3 := fun X hX => by
    have := hD.ncard_lt_of_numOut_le_four h6 (by norm_num) (by omega) hX
    omega
  -- the rule follows from its three parts
  have key {b s : ℕ} (hb : b = 3 ∨ b = 4)
      (h4 : ∀ X : Set D.Crossing, D.numOut X ≤ 4 → X.ncard < b ∨ Xᶜ.ncard < b)
      (hs : ∀ X : Set D.Crossing, D.numOut X ≤ 8 → X.ncard ≤ Xᶜ.ncard → X.ncard ≤ s)
      (Y : Set D.Crossing) (hY : Y.Nonempty) (hY' : Yᶜ.Nonempty) :
      endLimit b s Y.ncard < D.numOut Y ∨ endLimit b s Yᶜ.ncard < D.numOut Y := by
    wlog hle : Y.ncard ≤ Yᶜ.ncard generalizing Y
    · have h1 := this Yᶜ hY' (by rwa [compl_compl]) (by rw [compl_compl]; omega)
      rwa [compl_compl, numOut_compl, or_comm] at h1
    have h1 := hD.four_le_numOut hY hY'
    obtain ⟨k, hk⟩ := D.even_numOut Y
    have h2 := h4 Y
    have h3 := h6 Y
    have h5 := hs Y
    have h7 := ncard_add_ncard_compl Y
    refine Or.inl ?_
    unfold endLimit
    split_ifs <;> omega
  -- the largest part with eight ends
  let p : ℕ → Prop := fun s => ∃ X : Set D.Crossing, D.numOut X ≤ 8 ∧ X.ncard ≤ Xᶜ.ncard ∧
    X.ncard = s
  have hp : p 0 := ⟨∅, by simp [numOut], by simp, by simp⟩
  obtain ⟨X, hX, hX', hs⟩ := Nat.findGreatest_spec (Nat.zero_le D.numCrossings) hp
  have hmax : ∀ Y : Set D.Crossing, D.numOut Y ≤ 8 → Y.ncard ≤ Yᶜ.ncard → Y.ncard ≤ X.ncard :=
    fun Y hY hY' => hs ▸ Nat.le_findGreatest (by have := ncard_add_ncard_compl Y; omega)
      ⟨Y, hY, hY', rfl⟩
  have hn' := ncard_add_ncard_compl X
  have h8' := h8 X hX hX'
  -- it is cut out by a disc if it has more than twice as many crossings as a part with four ends
  have hdisc {b : ℕ} (h4 : ∀ X : Set D.Crossing, D.numOut X ≤ 4 → X.ncard ≤ b ∨ Xᶜ.ncard ≤ b)
      (hb : 2 * b < X.ncard) : D.IsDiscPart X := by
    refine ⟨(Set.ncard_pos (Set.toFinite _)).1 (by omega), ?_, ?_⟩ <;> by_contra hcon
    · have := hD.ncard_le_of_not_preconnected h4 hX hcon
      omega
    · have := hD.ncard_le_of_not_preconnected h4 (by rwa [numOut_compl]) hcon
      rw [compl_compl] at this
      omega
  have hX8 : 5 ≤ X.ncard → D.numOut X = 8 := fun h => by
    obtain ⟨k, hk⟩ := D.even_numOut X
    have := h6 X
    omega
  rcases lt_or_ge 6 X.ncard with h | h
  · exact ⟨X, 4, _, hdisc h4 (by omega), by omega, Or.inl ⟨hX8 (by omega), rfl, by omega⟩,
      key (by omega) (fun X hX => by have := h4 X hX; omega) hmax⟩
  by_cases hT : ∃ T : Set D.Crossing, D.numOut T = 4 ∧ T.ncard = 3
  · obtain ⟨T, hT, hT3⟩ := hT
    exact ⟨T, 4, 6, hD.isDiscPart_of_numOut_lt ((Set.ncard_pos (Set.toFinite _)).1 (by omega))
      (by omega), by omega, by omega, key (by omega) (fun X hX => by have := h4 X hX; omega)
        fun Y hY hY' => (hmax Y hY hY').trans h⟩
  have h3 : ∀ X : Set D.Crossing, D.numOut X ≤ 4 → X.ncard ≤ 2 ∨ Xᶜ.ncard ≤ 2 := by
    have h5 : ∀ X : Set D.Crossing, D.numOut X ≤ 4 → X.ncard ≠ 3 := fun X hX h5 => by
      have h7 := ncard_add_ncard_compl X
      exact hT ⟨X, hX.antisymm (hD.four_le_numOut ((Set.ncard_pos (Set.toFinite _)).1 (by omega))
        ((Set.ncard_pos (Set.toFinite _)).1 (by omega))), h5⟩
    intro X hX
    have h7 := h4 X hX
    have h9 := h5 X hX
    have h10 := h5 Xᶜ (by rwa [numOut_compl])
    omega
  rcases lt_or_ge 4 X.ncard with h' | h'
  · exact ⟨X, 3, _, hdisc h3 (by omega), by omega, Or.inl ⟨hX8 (by omega), rfl, by omega⟩,
      key (by omega) (fun X hX => by have := h3 X hX; omega) hmax⟩
  · have hloop := hD.edge_fst_ne_self (x := ⟨0, by omega⟩) (y := ⟨1, by omega⟩) (by simp)
    exact ⟨{⟨0, by omega⟩}, 3, 4, hD.isDiscPart_singleton _, by omega, Or.inr ⟨numOut_singleton
      (hloop _), by simp⟩, key (by omega) (fun X hX => by have := h3 X hX; omega)
        fun Y hY hY' => (hmax Y hY hY').trans h'⟩

end PD

end Diagram
