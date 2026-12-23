import Canon.Bridge.Proofs.Diagram.ClosureLinkPresentation

/-!
# The bottom tangle above the arcs of a link diagram

If a sliced diagram of a link with `n` components starts with `n` arcs of different colours, side
by side, the part above the arcs is a diagram of a bottom tangle: a piece of strand has an even
number of ends, so it joins the two ends of one arc, and there is no closed piece, which would be a
component more.

## Main results

* `Checks.BottomTangle.exists_bottomTangleDiagram`
-/

open Canon Canon.SlicedTangle Canon.BottomTangleDiagram

namespace Checks.BottomTangle

universe u v

variable {κ : Type u} {α : Type v} {n : ℕ}

/-- Traces of two words, one above the other, form one of both. -/
theorem traces_append : ∀ {w w' : List (Slice κ (NoCoupon κ))} {S T U C C' : List α},
    Traces w S T C → Traces w' T U C' → Traces (w ++ w') S U (C ++ C')
  | [], _, _, _, _, _, _, h, h' => by
    obtain ⟨rfl, rfl⟩ := h
    exact h'
  | ⟨_, .crossing _ _ _, _⟩ :: _, _, _, _, _, _, _, ⟨h, h₁⟩, h' => ⟨h, traces_append h₁ h'⟩
  | ⟨_, .cup _, _⟩ :: _, _, _, _, _, _, _, ⟨h, c, C₁, hC, h₁⟩, h' =>
    ⟨h, c, _, by rw [hC, List.cons_append], traces_append h₁ h'⟩
  | ⟨_, .cap _, _⟩ :: _, _, _, _, _, _, _, ⟨h, c, hc, h₁⟩, h' => ⟨h, c, hc, traces_append h₁ h'⟩
  | ⟨_, .coupon box, _⟩ :: _, _, _, _, _, _, _, _, _ => nomatch box

/-- A trace changes the number of ends of each colour by an even number. -/
theorem sum_map_eq_of_traces (χ : α → ZMod 2) : ∀ {w : List (Slice κ (NoCoupon κ))}
    {S T C : List α}, Traces w S T C → (S.map χ).sum = (T.map χ).sum
  | [], _, _, _, h => by rw [h.1]
  | ⟨l, .crossing _ _ _, r⟩ :: w, S, T, C, ⟨_, h⟩ => by
    have hS : S = S.take l.length ++ ((S.drop l.length).take 2 ++ S.drop (l.length + 2)) := by
      rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
    rw [← sum_map_eq_of_traces χ h]
    conv_lhs => rw [hS]
    simp only [List.map_append, List.map_reverse, List.sum_append, List.sum_reverse, add_assoc]
  | ⟨l, .cup _, r⟩ :: w, S, T, C, ⟨_, c, C', _, h⟩ => by
    rw [← sum_map_eq_of_traces χ h]
    conv_lhs => rw [← List.take_append_drop l.length S]
    simp [← add_assoc, CharTwo.add_self_eq_zero]
  | ⟨l, .cap _, r⟩ :: w, S, T, C, ⟨_, c, hc, h⟩ => by
    have hS : S = S.take l.length ++ ((S.drop l.length).take 2 ++ S.drop (l.length + 2)) := by
      rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
    rw [← sum_map_eq_of_traces χ h]
    conv_lhs => rw [hS, hc]
    simp [← add_assoc, CharTwo.add_self_eq_zero]
  | ⟨_, .coupon box, _⟩ :: _, _, _, _, _ => nomatch box

/-- A bottom tangle with `n` components has `2 * n` ends. -/
theorem length_bottomEnds (n : ℕ) : (bottomEnds n).length = 2 * n := by
  simp [List.length_flatten, mul_comm]

/-- The number of the arc at an end. -/
abbrev arcAt (j : Fin (bottomEnds n).length) : Fin n :=
  ⟨j / 2, by have := j.isLt; have := length_bottomEnds n; omega⟩

/-- The colours of the arcs, listed end by end. -/
theorem pairColours_eq_ofFn (c : Fin n → α) :
    pairColours c = List.ofFn fun j : Fin (bottomEnds n).length => c (arcAt j) := by
  refine List.ext_getElem (by rw [List.length_ofFn, length_pairColours]) fun j hj hj' => ?_
  rw [length_pairColours, length_bottomEnds] at hj
  rw [getElem_pairColours _ _ _ (by omega), List.getElem_ofFn]

/-- The colours of the ends of the arcs. -/
theorem map_fst_pairEnds : ∀ {n : ℕ} (c : Fin n → κ), (pairEnds c).map Prod.fst = pairColours c
  | 0, _ => rfl
  | _ + 1, c => congrArg (c 0 :: c 0 :: ·) (map_fst_pairEnds fun i => c i.succ)

/-- The part of a link diagram above arcs of all colours is a diagram of a bottom tangle if the link
has as many components as there are arcs. -/
theorem exists_bottomTangleDiagram {v : List (Slice (Fin n) (NoCoupon (Fin n)))}
    (hv : IsPath (pairEnds _root_.id) v [])
    (hn : (⟨_, (isPath_colouredArcs _root_.id 0).append hv⟩ :
      SlicedTangle (Fin n) (NoCoupon (Fin n)) [] []).linkDiagram.numComponents = n) :
    ∃ T : BottomTangleDiagram n, T.diagram.slices = v.map (Slice.colourStrands fun _ => ()) := by
  classical
  let w : List (Slice Unit (NoCoupon Unit)) := v.map (Slice.colourStrands fun _ => ())
  have hw : IsPath (bottomEnds n) w [] := by
    have h := hv.colourStrands (Coupon := NoCoupon Unit) fun _ => ()
    rwa [← withColours_pairColours, map_withColours (length_pairColours _)] at h
  let q := StrandTrace.initial (bottomEnds n)
  let x := (q.addWord w hw).bottom
  -- the pieces have the colours of their ends
  obtain ⟨g, hg⟩ : ∃ g : Fin (q.addWord w hw).numPieces → Fin n, ∀ j, g (x j) = arcAt j := by
    obtain ⟨C, hC, -⟩ := exists_traces (w := v) hv rfl
    rw [map_fst_pairEnds, pairColours_eq_ofFn] at hC
    obtain ⟨g, -, hg, -⟩ := ((traces_colourStrands fun _ => ()).2 hC).exists_pieceColours hw q arcAt
    exact ⟨g, hg⟩
  have hlen := length_bottomEnds n
  let l : Fin n → Fin (bottomEnds n).length := fun i => ⟨2 * i, by have := i.isLt; omega⟩
  let r : Fin n → Fin (bottomEnds n).length := fun i => ⟨2 * i + 1, by have := i.isLt; omega⟩
  have hlr : ∀ j, j = l (arcAt j) ∨ j = r (arcAt j) := fun j => by
    simp only [l, r, Fin.ext_iff]
    omega
  have hr : ∀ i, arcAt (r i) = i := fun i => Fin.ext (by simp only [r]; omega)
  -- a piece has an even number of ends
  have hpair : ∀ i, x (l i) = x (r i) := fun i => by
    by_contra hne
    obtain ⟨f, C, hC, hf, -⟩ := exists_traces_pieces hw q _root_.id
    have h := sum_map_eq_of_traces (fun z => if z = x (r i) then (1 : ZMod 2) else 0) hC
    rw [List.map_ofFn, List.sum_ofFn, Finset.sum_eq_single (r i)] at h
    · exact one_ne_zero ((if_pos (hf (r i)).symm).symm.trans h)
    · intro j _ hj
      refine if_neg fun he => ?_
      have hj' : x j = x (r i) := (hf j).trans he
      have hi : arcAt j = i := by rw [← hg, hj', hg, hr]
      rcases hlr j with h | h
      · exact hne (by rw [← hj', h, hi])
      · exact hj (by rw [h, hi])
    · simp
  -- there is no closed piece
  have hsurj : ∀ z, ∃ i, x (r i) = z := fun z => by
    by_contra! hz
    have hzx : ∀ j, x j ≠ z := fun j => by
      rcases hlr j with h | h
      · rw [h, hpair]; exact hz _
      · rw [h]; exact hz _
    obtain ⟨f, C, hC, hf, hcov⟩ :=
      exists_traces_pieces hw q fun y => if y = z then none else some (g y)
    have hfe : ∀ j, f j = some (arcAt j) := fun j =>
      (hf j).symm.trans ((if_neg (hzx j)).trans (congrArg some (hg j)))
    have hnone : none ∈ C := by
      rcases hcov z with ⟨j, hj⟩ | h
      · rw [hfe, if_pos rfl] at hj
        exact absurd hj (by simp)
      · rwa [if_pos rfl] at h
    have hC' : Traces v (pairColours some) [] C := by
      refine (traces_colourStrands fun _ => ()).1 ?_
      rw [pairColours_eq_ofFn]
      convert hC using 2
      · exact funext fun j => (hfe j).symm
      · rfl
    obtain ⟨C₀, hC₀, hcol⟩ := exists_traces (w := colouredArcs (_root_.id : Fin n → Fin n) 0)
      (isPath_colouredArcs (some : Fin n → Option (Fin n)) 0)
      (by rw [recolour, recolour, colourStrands_colouredArcs, colourStrands_colouredArcs]; rfl)
    rw [map_fst_pairEnds] at hC₀
    obtain ⟨g', -, -, -, hg'⟩ := (traces_append hC₀ hC').exists_pieceColours
      ((isPath_colouredArcs _root_.id 0).append hv) (StrandTrace.initial []) Fin.elim0
    have hg's : Function.Surjective g' := by
      rintro (_ | i)
      · exact hg' _ (List.mem_append_right _ hnone)
      · obtain ⟨y, hy, a, ha, e⟩ := exists_mem_colouredArcs (some : Fin n → Option (Fin n)) 0 i
        exact hg' _ (List.mem_append_left _ (e ▸ hcol y hy a ha))
    have h := (Fintype.card_le_of_surjective g' hg's).trans_eq (Fintype.card_fin _)
    have h' := numComponents_le ⟨_, (isPath_colouredArcs _root_.id 0).append hv⟩
    rw [Fintype.card_option, Fintype.card_fin] at h
    exact absurd ((h.trans h').trans_eq hn) (by omega)
  exact ⟨⟨⟨w, hw⟩, ⟨fun i j h => by rw [← hr i, ← hg, ← hr j, ← hg]; exact congrArg g h, hsurj⟩,
    hpair⟩, rfl⟩

end Checks.BottomTangle
