/-
The degenerations of all fillings of a circle.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Decompose
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.GlueNormal
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Pairs

/-!
# The degenerations of all fillings of a circle

Summed over the fillings of a circle the degenerations of the glued lists are those that come from
the items, and those of the annulus, away from its marked point and around it.

* `ChainFactorization.mem_itemSlots_of_mem_stableSlots`: a slot with room is a slot.
* `ChainFactorization.IsSplitGlue.fillSum_pairTerm_off`: a node off the circle gives nothing.
* `ChainFactorization.IsSplitGlue.fillSum_itemSum_splitValue`: the statement.
-/

universe u v w

namespace ChainFactorization

open CellItem

variable {L : Type u} {W CI OI OO : Type} {K : Type v} [CommRing K] {M : Type w} [AddCommGroup M]
  [Module K M] {d : ℤ} {F : List (CellItem L W CI OI OO) → M} {e : W} {first : ℕ × Option L}
  {rest : List (ℕ × Option L)} {ci : CI} {s : ℕ} {R : List (CellItem L W CI OI OO)} {C : List ℕ}

/-- A slot with room is a slot. -/
theorem mem_itemSlots_of_mem_stableSlots {x : ℕ} (hx : x ∈ stableSlots R) : x ∈ itemSlots R := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  obtain ⟨i, hi, hzi⟩ := List.mem_flatMap.1 hz
  exact CellItem.mem_itemSlots.2 ⟨i, (List.mem_filter.1 hi).1, List.mem_map_of_mem hzi⟩

/-- The node that takes along a slot off the circle whose opposite is off it gives nothing. -/
theorem IsSplitGlue.fillSum_pairTerm_off (h : IsSplitGlue e first rest ci s R C) {x : ℕ}
    (hx : x ∈ itemSlots R) (hxC : x ∉ C) (hxC' : oppositeEnd R x ∉ C) :
    fillSum (hasRoom R) C rest (pairTerm K d F s first R x) = 0 := by
  have hpC : (nextSlot R).symm x ∉ C := fun hc => hxC' (by
    have := h.circle.apply_mem hc
    rwa [h.step_prev hx] at this)
  refine fillSum_eq_zero fun bl hbl => ?_
  obtain ⟨hk, -, -⟩ := mem_fillings.1 hbl
  obtain ⟨-, h1, -⟩ := h.not_key hk
  rw [← hk] at hxC hpC
  rw [pairTerm, openSum, blockOf_eq_nil hpC, wordSum, openBlocks_of_notMem hpC, openSum,
    blockOf_eq_nil hxC, wordSum, openBlocks_of_notMem hxC, classValue, pairDisc,
    List.flatMap_cons, List.flatMap_singleton,
    IsCircleInsertion.expandSlot_of_notMem (z := (x, braneAfter R x)) hxC,
    IsCircleInsertion.expandSlot_of_notMem (z := (1, braneBefore R x)) h1]
  simp

open Classical in
/-- **The degenerations of all fillings**: those of the items and those of the annulus. -/
theorem IsSplitGlue.fillSum_itemSum_splitValue (h : IsSplitGlue e first rest ci s R C)
    (hF : IsLocalInvariant (K := K) d F)
    (hren : ∀ (f : Equiv.Perm ℕ) (l), F (l.map (mapSlots f)) = F l)
    (hunit : ∀ x ∈ stableSlots R, x ≠ s → oppositeEnd R x ∉ stableSlots R →
      (x ∈ C ∨ oppositeEnd R x ∈ C) →
      fillSum (hasRoom R) C rest (pairTerm K d F s first R x) = 0)
    (hmark : s ∉ stableSlots R → cutSum (fun P B Q => if WrapCond P B Q then
        fillSum (hasRoom R) C B (fun bl =>
          normalValue K d F (insertCircle s (0, lastBrane P) bl
            (R ++ [.disc (Q ++ P ++ [(1, lastBrane (P ++ B))]), .edge 0 1]))) else 0)
        (first :: rest) = 0) :
    fillSum (hasRoom R) C rest
        (fun bl => itemSum (splitValue K d F) [] (insertCircle s first bl R)) =
      fillSum (hasRoom R) C rest (fun bl => itemSum (regularTerm K d F s first bl) [] R) +
        cutSum (fun P B Q => if CutCond (fun _ => True) P B Q then
          fillSum (hasRoom R) C (P ++ (0, lastBrane B) :: Q).tail (fun bl =>
            normalValue K d F (insertCircle s first bl
              (R ++ [.disc (B ++ [(1, lastBrane P)]), .edge 0 1]))) else 0) (first :: rest) +
        cutSum (fun P B Q => if WrapCond P B Q then
          fillSum (hasRoom R) C B (fun bl =>
            normalValue K d F (insertCircle s (0, lastBrane P) bl
              (R ++ [.disc (Q ++ P ++ [(1, lastBrane (P ++ B))]), .edge 0 1]))) else 0)
          (first :: rest) := by
  rw [fillSum_congr fun bl hbl => itemSum_splitValue_insertCircle h hbl hF hren, fillSum_add,
    fillSum_add, fillSum_nodeTerm h hF]
  congr 1
  have h₀ := fillSum_pairTerm_eq_zero h hF hren fun x hx hxs hx' => by
    by_cases hC : x ∈ C ∨ oppositeEnd R x ∈ C
    · exact hunit x hx hxs hx' hC
    · exact h.fillSum_pairTerm_off (mem_itemSlots_of_mem_stableSlots hx)
        (fun e => hC (.inl e)) fun e => hC (.inr e)
  rw [← sum_map_fillSum] at h₀ ⊢
  by_cases hs : s ∈ stableSlots R
  · obtain ⟨A, B, hAB⟩ := List.append_of_mem hs
    have hn := h.nodup_stableSlots
    rw [hAB, List.nodup_middle, List.nodup_cons] at hn
    have hfil : (stableSlots R).filter (fun x => decide (x ≠ s)) = A ++ B := by
      rw [hAB, List.filter_append, List.filter_cons_of_neg (by simp), ← List.filter_append,
        List.filter_eq_self]
      exact fun x hx => decide_eq_true fun (e : x = s) => hn.1 (e ▸ hx)
    rw [hfil, List.map_append, List.sum_append] at h₀
    rw [← fillSum_pairTerm_mark h hF hs, hAB, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons, add_left_comm, h₀, add_zero]
  · have hfil : (stableSlots R).filter (fun x => decide (x ≠ s)) = stableSlots R :=
      List.filter_eq_self.2 fun x hx => decide_eq_true fun (e : x = s) => hs (e ▸ hx)
    rw [hfil] at h₀
    rw [hmark hs, h₀]

end ChainFactorization
