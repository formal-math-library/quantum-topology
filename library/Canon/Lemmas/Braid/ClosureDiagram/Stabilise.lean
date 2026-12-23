import Canon.Lemmas.Braid.ClosureDiagram.Tail

/-!
# One more strand and one more crossing at the end of a braid word

Let `w` be a braid word on `n` strands, and let `i` be the index of the last generator on
`n + 1` strands. The closure diagram of the word on `n + 1` strands that consists of the letters
of `w` followed by the letter `(i, b)` is the closure diagram of `w` with a curl added: the new
strand crosses the last strand of `w` once and returns to its own end.

## Main results

* `Braid.succWord`: the letters of a word, read as letters on one more strand.
* `Braid.Stabilise.edge_last_zero`: the arc of the curl.
* `Braid.Stabilise.erasesVia`: erasing the new crossing gives the closure diagram of `w`.
* `Braid.Stabilise.addsCurl`, `Braid.Stabilise.addsOrientedCurl`,
  `Braid.Stabilise.isOrientedMove`: the closure diagram of the longer word is that of `w` with a
  curl added, without and with the directions of the strands.
-/

namespace Braid

open Diagram

variable {n : ℕ}

/-- The letters of a braid word on `n` strands, read as letters on `n + 1` strands: every letter
keeps its index and its exponent sign. -/
def succWord (w : List (Fin (n - 1) × Bool)) : List (Fin (n + 1 - 1) × Bool) :=
  w.map fun a => (⟨a.1.val, by have := a.1.isLt; omega⟩, a.2)

/-- The word `succWord w` has as many letters as `w`. -/
theorem length_succWord (w : List (Fin (n - 1) × Bool)) : (succWord w).length = w.length :=
  List.length_map _

/-- A letter of `succWord w` has the index and the exponent sign of the letter of `w` at the
same place. -/
theorem getElem_succWord (w : List (Fin (n - 1) × Bool)) (k : ℕ) (hk : k < w.length) :
    (((succWord w)[k]'(by rw [length_succWord]; exact hk)).1.val = (w[k]).1.val) ∧
      ((succWord w)[k]'(by rw [length_succWord]; exact hk)).2 = (w[k]).2 := by
  unfold succWord
  rw [List.getElem_map]
  exact ⟨rfl, rfl⟩

namespace Stabilise

variable (w : List (Fin (n - 1) × Bool)) (i : Fin (n + 1 - 1)) (b : Bool)

/-- The word `succWord w ++ [(i, b)]` has one letter more than `w`. -/
theorem length_append : (succWord w ++ [(i, b)]).length = w.length + 1 := by
  rw [List.length_append, length_succWord]
  rfl

/-- The crossing of the last letter of the word `succWord w ++ [(i, b)]`. -/
def last : Fin (succWord w ++ [(i, b)]).length :=
  ⟨w.length, by rw [length_append]; exact Nat.lt_succ_self _⟩

/-- The last letter has the index `w.length`. -/
theorem last_val : (last w i b).val = w.length :=
  rfl

/-- The last letter of the word `succWord w ++ [(i, b)]` is `(i, b)`. -/
theorem get_last : (succWord w ++ [(i, b)]).get (last w i b) = (i, b) := by
  rw [List.get_eq_getElem]
  simp only [last_val]
  rw [List.getElem_append_right (by rw [length_succWord])]
  simp only [length_succWord, Nat.sub_self, List.getElem_cons_zero]

/-- The word `w` is the beginning of the word `succWord w ++ [(i, b)]` on one more strand. -/
theorem isWordPrefix : IsWordPrefix w (succWord w ++ [(i, b)]) := by
  have hle : w.length ≤ (succWord w ++ [(i, b)]).length := by
    rw [length_append]
    exact Nat.le_succ _
  have hget : ∀ j : Fin w.length, (succWord w ++ [(i, b)]).get (Fin.castLE hle j) =
      (succWord w)[j.val]'(by rw [length_succWord]; exact j.isLt) := by
    intro j
    rw [List.get_eq_getElem]
    simp only [Fin.val_castLE]
    rw [List.getElem_append_left]
  exact ⟨hle, fun j => by rw [hget, (getElem_succWord w j.val j.isLt).1, List.get_eq_getElem],
    fun j => by rw [hget, (getElem_succWord w j.val j.isLt).2, List.get_eq_getElem]⟩

/-- The letters after those of `w` are the last letter. -/
theorem eq_last (m : Fin (succWord w ++ [(i, b)]).length) (hm : w.length ≤ m.val) :
    m = last w i b := by
  have hlt := lt_of_lt_of_eq m.isLt (length_append w i b)
  exact Fin.ext (by rw [last_val]; omega)

/-- The last letter crosses at the strand positions `i` and `i + 1`. -/
theorem touches_last (p : ℕ) :
    Touches (succWord w ++ [(i, b)]) p (last w i b) ↔ p = i.val ∨ p = i.val + 1 := by
  unfold Touches
  rw [get_last]

/-- A letter of `w` is not the last letter of `succWord w ++ [(i, b)]`. -/
theorem head_ne_last (x : Fin w.length) : (isWordPrefix w i b).head x ≠ last w i b :=
  fun h => absurd (congrArg Fin.val h) (by
    rw [IsWordPrefix.head_val, last_val]
    exact ne_of_lt x.isLt)

/-- The last crossing is the only crossing of a letter after those of `w`. -/
theorem mem_singleton_iff (m : Fin (succWord w ++ [(i, b)]).length) :
    m ∈ [last w i b] ↔ w.length ≤ m.val := by
  constructor
  · intro hm
    rw [List.mem_singleton.1 hm]
    exact le_rfl
  · intro hm
    exact List.mem_singleton.2 (eq_last w i b m hm)

variable {w i b}

/-- No letter of `w` crosses at the position of the new strand. -/
theorem not_touches_succ (hi : i.val + 1 = n) (j : Fin w.length) :
    ¬ Touches w (i.val + 1) j := by
  have := (w.get j).1.isLt
  unfold Touches
  omega

/-- The arc of the curl: the new strand leaves the last crossing downwards on the right, runs
around the closure and comes back to the same crossing from above on the right. -/
theorem edge_last_zero (hi : i.val + 1 = n) :
    closureEdge (succWord w ++ [(i, b)]) (last w i b, 0) = (last w i b, 1) := by
  have h := closureEdge_of_val_le (W := succWord w ++ [(i, b)]) (p := i.val + 1)
    (m := last w i b) (m' := last w i b) ((touches_last w i b _).2 (Or.inr rfl))
    ((touches_last w i b _).2 (Or.inr rfl)) le_rfl
    (fun m'' h1 => by
      have := lt_of_lt_of_eq m''.isLt (length_append w i b)
      rw [last_val] at h1
      omega)
    (fun m'' h1 hq => by
      rw [last_val] at h1
      rw [(isWordPrefix w i b).eq_head_of_lt h1] at hq
      exact not_touches_succ hi _ ((isWordPrefix w i b).touches_head.1 hq))
  rwa [dartAt_right_below (by rw [get_last]; simp),
    dartAt_right_above (by rw [get_last]; simp)] at h

/-- The arc of the curl, followed from its upper end. -/
theorem edge_last_one (hi : i.val + 1 = n) :
    closureEdge (succWord w ++ [(i, b)]) (last w i b, 1) = (last w i b, 0) :=
  closureEdge_symm (edge_last_zero hi)

/-- If no letter of `w` crosses at the last strand position of `w`, an arc joins the last
crossing to itself around the closure on the left. -/
theorem edge_last_three_closed (hw : ∀ j : Fin w.length, ¬ Touches w i.val j) :
    closureEdge (succWord w ++ [(i, b)]) (last w i b, 3) = (last w i b, 2) := by
  have h := closureEdge_of_val_le (W := succWord w ++ [(i, b)]) (p := i.val)
    (m := last w i b) (m' := last w i b) ((touches_last w i b _).2 (Or.inl rfl))
    ((touches_last w i b _).2 (Or.inl rfl)) le_rfl
    (fun m'' h1 => by
      have := lt_of_lt_of_eq m''.isLt (length_append w i b)
      rw [last_val] at h1
      omega)
    (fun m'' h1 hq => by
      rw [last_val] at h1
      rw [(isWordPrefix w i b).eq_head_of_lt h1] at hq
      exact hw _ ((isWordPrefix w i b).touches_head.1 hq))
  rwa [dartAt_left_below (by rw [get_last]), dartAt_left_above (by rw [get_last])] at h

section Touched

variable {p : ℕ} {j k : Fin w.length} (hj : Touches w p j)
  (hjk : IsCyclicNext (Touches w p) j k) (hkj : k ≤ j)

include hj hjk hkj

/-- At the last strand position of `w`, the arc from the last letter of `w` ends above the last
crossing. -/
theorem edge_head (hp : p = i.val) :
    closureEdge (succWord w ++ [(i, b)]) ((isWordPrefix w i b).head j, dartAt w j p true) =
      (last w i b, 2) := by
  have h := (isWordPrefix w i b).closureEdge_head_last hj hjk hkj (m := last w i b) le_rfl
    ((touches_last w i b p).2 (Or.inl hp))
    (fun m' h1 h2 => by rw [last_val] at h2; omega)
  rwa [dartAt_left_above (by rw [get_last]; exact hp)] at h

omit hj in
/-- At the last strand position of `w`, the arc from the last crossing ends above the first
letter of `w`. -/
theorem edge_last_three (hp : p = i.val) :
    closureEdge (succWord w ++ [(i, b)]) (last w i b, 3) =
      ((isWordPrefix w i b).head k, dartAt w k p false) := by
  have h := (isWordPrefix w i b).closureEdge_tail_last hjk hkj (m := last w i b)
    le_rfl ((touches_last w i b p).2 (Or.inl hp))
    (fun m' h1 => by
      have := lt_of_lt_of_eq m'.isLt (length_append w i b)
      rw [last_val] at h1
      omega)
  rwa [dartAt_left_below (by rw [get_last]; exact hp)] at h

end Touched

variable (w i b)

/-- Passing straight through the last crossing, along the curl, leads from the last letter of
`w` at a strand position to the first one, and back. -/
theorem exits (hi : i.val + 1 = n) (p : ℕ)
    (j k : Fin w.length) (hj : Touches w p j) (hjk : IsCyclicNext (Touches w p) j k)
    (hkj : k ≤ j)
    (htail : ∃ m : Fin (succWord w ++ [(i, b)]).length, w.length ≤ m.val ∧
      Touches (succWord w ++ [(i, b)]) p m) :
    (closureDiagram (succWord w ++ [(i, b)])).Exits [last w i b]
        (closureEdge (succWord w ++ [(i, b)]) ((isWordPrefix w i b).head j, dartAt w j p true))
        ((isWordPrefix w i b).head k, dartAt w k p false) ∧
      (closureDiagram (succWord w ++ [(i, b)])).Exits [last w i b]
        (closureEdge (succWord w ++ [(i, b)]) ((isWordPrefix w i b).head k, dartAt w k p false))
        ((isWordPrefix w i b).head j, dartAt w j p true) := by
  have hl : last w i b ∈ [last w i b] := List.mem_singleton_self _
  have hhead : ∀ x : Fin w.length, (isWordPrefix w i b).head x ∉ [last w i b] := fun x hx =>
    head_ne_last w i b x (List.mem_singleton.1 hx)
  obtain ⟨m, hm, hpm⟩ := htail
  rw [eq_last w i b m hm] at hpm
  have hp : p = i.val := by
    rcases (touches_last w i b p).1 hpm with hp | hp
    · exact hp
    · exact absurd (hp ▸ hj) (not_touches_succ hi j)
  constructor
  · rw [edge_head hj hjk hkj hp]
    refine PD.Exits.step hl ?_
    change (closureDiagram (succWord w ++ [(i, b)])).Exits [last w i b]
      (closureEdge (succWord w ++ [(i, b)]) (last w i b, 0)) _
    rw [edge_last_zero hi]
    refine PD.Exits.step hl ?_
    change (closureDiagram (succWord w ++ [(i, b)])).Exits [last w i b]
      (closureEdge (succWord w ++ [(i, b)]) (last w i b, 3)) _
    rw [edge_last_three hjk hkj hp]
    exact PD.Exits.done (hhead k)
  · rw [closureEdge_symm (edge_last_three hjk hkj hp)]
    refine PD.Exits.step hl ?_
    change (closureDiagram (succWord w ++ [(i, b)])).Exits [last w i b]
      (closureEdge (succWord w ++ [(i, b)]) (last w i b, 1)) _
    rw [edge_last_one hi]
    refine PD.Exits.step hl ?_
    change (closureDiagram (succWord w ++ [(i, b)])).Exits [last w i b]
      (closureEdge (succWord w ++ [(i, b)]) (last w i b, 2)) _
    rw [closureEdge_symm (edge_head hj hjk hkj hp)]
    exact PD.Exits.done (hhead j)

/-- The components without crossings of the closure of `w` are those of the closure of the
longer word and the last strand of `w`, if no letter of `w` crosses there. -/
theorem loops_eq (hi : i.val + 1 = n) : (closureDiagram w).loops =
    (closureDiagram (succWord w ++ [(i, b)])).loops +
      (if ∀ j : Fin w.length, ¬ Touches w i.val j then 1 else 0) := by
  have hW : ∀ q : ℕ, (∀ m : Fin (succWord w ++ [(i, b)]).length,
      ¬ Touches (succWord w ++ [(i, b)]) q m) ↔
        ((∀ j : Fin w.length, ¬ Touches w q j) ∧ ¬ (q = i.val ∨ q = i.val + 1)) := by
    intro q
    constructor
    · intro h
      exact ⟨fun j hj => h _ ((isWordPrefix w i b).touches_head.2 hj),
        fun hq => h _ ((touches_last w i b q).2 hq)⟩
    · rintro ⟨h1, h2⟩ m hm
      by_cases hlt : m.val < w.length
      · rw [(isWordPrefix w i b).eq_head_of_lt hlt] at hm
        exact h1 _ ((isWordPrefix w i b).touches_head.1 hm)
      · rw [eq_last w i b m (not_lt.1 hlt)] at hm
        exact h2 ((touches_last w i b q).1 hm)
  rw [loops_closureDiagram_eq_card_filter, loops_closureDiagram_eq_card_filter,
    ← card_filter_and_eq (fun q => ∀ j : Fin w.length, ¬ Touches w q j) (by omega : i.val < n),
    ← card_filter_and_not_add (fun q => ∀ j : Fin w.length, ¬ Touches w q j)
      (fun q => q = i.val)]
  congr 1
  refine (card_filter_val_eq
    (fun q => ∀ m : Fin (succWord w ++ [(i, b)]).length, ¬ Touches (succWord w ++ [(i, b)]) q m)
    (fun q => (∀ j : Fin w.length, ¬ Touches w q j) ∧ ¬ q = i.val) fun q => ?_).symm
  rw [hW]
  constructor
  · rintro ⟨hq, hU, hne⟩
    exact ⟨by omega, hU, fun h => hne (Or.inl h)⟩
  · rintro ⟨hq, hU, hne⟩
    exact ⟨by omega, hU, by omega⟩

/-- The strand that closes up when the last crossing is erased is the last strand of `w`, if no
letter of `w` crosses there. -/
theorem closedStrands_last (hi : i.val + 1 = n) :
    (closureDiagram (succWord w ++ [(i, b)])).closedStrands [last w i b] =
      if ∀ j : Fin w.length, ¬ Touches w i.val j then 1 else 0 := by
  have q1 : closureEdge (succWord w ++ [(i, b)]) (last w i b, 0) = (last w i b, 2) ↔ False := by
    rw [edge_last_zero hi, iff_false]
    exact PD.dart_ne_of_snd_ne (D := closureDiagram (succWord w ++ [(i, b)])) (by decide)
  have q2 : detach (closureEdge (succWord w ++ [(i, b)])) (last w i b, 0) (last w i b, 2)
      (last w i b, 1) = (last w i b, 3) ↔ ∀ j : Fin w.length, ¬ Touches w i.val j := by
    refine (PD.detach_closes_iff (D := closureDiagram (succWord w ++ [(i, b)]))
      (g := closureEdge (succWord w ++ [(i, b)])) (closureEdge_closureEdge _)
      (closureEdge_ne _) (last w i b)).trans ?_
    constructor
    · intro h
      by_contra hex
      obtain ⟨j, k, hj, hjk, hkj⟩ := exists_last_first (Touches w i.val)
        (by
          by_contra hnone
          exact hex fun j hj => hnone ⟨j, hj⟩)
      have h3 := edge_last_three (b := b) hjk hkj rfl
      have h2 : closureEdge (succWord w ++ [(i, b)]) (last w i b, 2) = (last w i b, 3) := by
        rcases h with h | ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd ((edge_last_one hi).symm.trans h)
            (PD.dart_ne_of_snd_ne (D := closureDiagram (succWord w ++ [(i, b)])) (by decide))
        · exact h
        · exact absurd ((edge_last_one hi).symm.trans h)
            (PD.dart_ne_of_snd_ne (D := closureDiagram (succWord w ++ [(i, b)])) (by decide))
      exact head_ne_last w i b k (congrArg Prod.fst (h3.symm.trans (closureEdge_symm h2)))
    · intro hw
      exact Or.inr (Or.inl ⟨edge_last_one hi, closureEdge_symm (edge_last_three_closed hw)⟩)
  have e1 := PD.closedStrands_singleton (closureDiagram (succWord w ++ [(i, b)])) (last w i b)
    q1 q2
  rw [e1, if_neg not_false, Nat.zero_add]

/-- The closure diagram of `w` is the closure diagram of `succWord w ++ [(i, b)]` with the
crossing of the last letter erased. -/
theorem erasesVia (hi : i.val + 1 = n) :
    (closureDiagram (succWord w ++ [(i, b)])).ErasesVia [last w i b] (closureDiagram w)
      (isWordPrefix w i b).head fun _ => 0 :=
  (isWordPrefix w i b).erasesVia (List.nodup_singleton _) (mem_singleton_iff w i b)
    (exits w i b hi)
    ((loops_eq w i b hi).trans (congrArg _ (closedStrands_last w i b hi).symm))

/-- At the last crossing, the strand through the dart `0` passes over exactly if the letter is
the inverse of a generator. -/
theorem isOver_last_zero :
    (closureDiagram (succWord w ++ [(i, b)])).isOver (last w i b, 0) = !b := by
  change (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) ==
    ((succWord w ++ [(i, b)]).get (last w i b)).2) = !b
  rw [get_last]
  cases b <;> rfl

/-- **Stabilisation is a first Reidemeister move.** The closure diagram of the word
`succWord w ++ [(i, b)]` on `n + 1` strands, where `i` is the index of the last generator, is
the closure diagram of `w` with a curl added; the curl is positive exactly if `b` is true. -/
theorem addsCurl (hi : i.val + 1 = n) :
    PD.AddsCurl b (closureDiagram w) (closureDiagram (succWord w ++ [(i, b)])) :=
  ⟨(last w i b, 0), edge_last_zero hi, isOver_last_zero w i b, (isWordPrefix w i b).head,
    fun _ => 0, erasesVia w i b hi⟩

/-- **Stabilisation adds an oriented curl.** With the strands directed down the braid, the
closure diagram of `succWord w ++ [(i, b)]` is the closure diagram of `w` with a curl added
whose loop is passed counterclockwise; the strand passes over at its first passage through the
new crossing exactly if `b` is false. -/
theorem addsOrientedCurl (hi : i.val + 1 = n) :
    PD.AddsOrientedCurl true (!b) ⟨closureDiagram w, closureOrientation w⟩
      ⟨closureDiagram (succWord w ++ [(i, b)]), closureOrientation (succWord w ++ [(i, b)])⟩ :=
  ⟨(last w i b, 0), edge_last_zero hi, rfl, isOver_last_zero w i b, (isWordPrefix w i b).head,
    fun _ => 0, erasesVia w i b hi, fun x i' => by
      change decide (i' + 0 = 0 ∨ i' + 0 = 3) = decide (i' = 0 ∨ i' = 3)
      rw [add_zero]⟩

/-- **Stabilisation is an oriented first Reidemeister move**, of the form in which the loop of
the curl is passed counterclockwise and the strand passes over at its first passage through the
new crossing exactly if `b` is false. -/
theorem isOrientedMove (hi : i.val + 1 = n) :
    PD.IsOrientedMove (.inl (true, !b)) ⟨closureDiagram w, closureOrientation w⟩
      ⟨closureDiagram (succWord w ++ [(i, b)]), closureOrientation (succWord w ++ [(i, b)])⟩ :=
  addsOrientedCurl w i b hi

end Stabilise

end Braid
