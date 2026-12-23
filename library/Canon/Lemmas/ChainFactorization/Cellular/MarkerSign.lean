/-
A potential for the Koszul signs of moves of markers.
-/
import Canon.Lemmas.ChainFactorization.Cellular.InsertComm
import Mathlib.Data.ZMod.Basic

/-!
# A potential for the signs of moving markers

An item is read as its markers followed by a line of the complementary degree.  For a list of such
letters `markerParity` counts the inversions of the markers in the order of their slots, and for
each line its degree times the markers on its right.  Moving markers past letters changes it by
the Koszul exponent of the move, so the exponent of a sequence of moves is the difference of the
potentials at its two ends and does not depend on the moves.

## Main results

* `ChainFactorization.markerParity_move`: moving a block of markers.
* `ChainFactorization.cast_insertAfter_fst`: the exponent of an insertion.
* `ChainFactorization.markerParity_remove`: removing a marker and the line of an annulus.
* `ChainFactorization.markerParity_rename`: renaming one marker.
-/

universe u

namespace ChainFactorization

/-- The letters of an item: a marker for each slot, then a line of the remaining degree. -/
def CellItem.letters {L : Type u} {W CI OI OO : Type} (d : ℤ) (x : CellItem L W CI OI OO) :
    List (ℕ ⊕ ℤ) :=
  x.word.map (fun z => Sum.inl z.1) ++ [Sum.inr (x.degree d - x.word.length)]

/-- The letters of a list of items. -/
def itemLetters {L : Type u} {W CI OI OO : Type} (d : ℤ) (g : List (CellItem L W CI OI OO)) :
    List (ℕ ⊕ ℤ) :=
  g.flatMap (CellItem.letters d)

/-- The markers of a list of letters. -/
def markersOf (X : List (ℕ ⊕ ℤ)) : List ℕ := X.filterMap Sum.getLeft?

/-- The sum of the degrees of the lines of a list of letters. -/
def linesDegree : List (ℕ ⊕ ℤ) → ZMod 2
  | [] => 0
  | .inl _ :: X => linesDegree X
  | .inr k :: X => (k : ZMod 2) + linesDegree X

/-- The parity of a list of letters: inversions of markers, and each line against the markers on
its right. -/
def markerParity : List (ℕ ⊕ ℤ) → ZMod 2
  | [] => 0
  | .inl m :: X => ((markersOf X).countP (· < m) : ℕ) + markerParity X
  | .inr k :: X => (k : ZMod 2) * (markersOf X).length + markerParity X

/-- The number of entries below `m`, mod `2`. -/
def countBelow (m : ℕ) (s : List ℕ) : ZMod 2 := (s.countP (· < m) : ℕ)

/-- The number of entries above `m`, mod `2`. -/
def countAbove (m : ℕ) (s : List ℕ) : ZMod 2 := (s.countP (m < ·) : ℕ)

@[simp] theorem countBelow_append (m : ℕ) (s t : List ℕ) :
    countBelow m (s ++ t) = countBelow m s + countBelow m t := by
  simp [countBelow]

@[simp] theorem countAbove_append (m : ℕ) (s t : List ℕ) :
    countAbove m (s ++ t) = countAbove m s + countAbove m t := by
  simp [countAbove]

theorem countBelow_perm {m : ℕ} {s t : List ℕ} (h : s.Perm t) :
    countBelow m s = countBelow m t := by
  rw [countBelow, countBelow, h.countP_eq]

theorem countAbove_perm {m : ℕ} {s t : List ℕ} (h : s.Perm t) :
    countAbove m s = countAbove m t := by
  rw [countAbove, countAbove, h.countP_eq]

/-- Below and above make up all entries other than `m`. -/
theorem countBelow_add_countAbove {m : ℕ} {s : List ℕ} (h : m ∉ s) :
    countBelow m s + countAbove m s = (s.length : ZMod 2) := by
  induction s with
  | nil => simp [countBelow, countAbove]
  | cons a s ih =>
    simp only [List.mem_cons, not_or] at h
    have ih := ih h.2
    simp only [countBelow, countAbove, List.countP_cons, List.length_cons] at ih ⊢
    rcases Nat.lt_or_gt_of_ne (Ne.symm h.1) with ha | ha <;>
    · simp [ha, ha.not_gt, ← ih]
      ring

@[simp] theorem markersOf_append (X Y : List (ℕ ⊕ ℤ)) :
    markersOf (X ++ Y) = markersOf X ++ markersOf Y :=
  List.filterMap_append

@[simp] theorem linesDegree_append (X Y : List (ℕ ⊕ ℤ)) :
    linesDegree (X ++ Y) = linesDegree X + linesDegree Y := by
  induction X with
  | nil => simp [linesDegree]
  | cons a X ih => cases a <;> simp [linesDegree, ih, add_assoc]

@[simp] theorem markersOf_map_inl (B : List ℕ) : markersOf (B.map Sum.inl) = B := by
  induction B <;> simp_all [markersOf]

@[simp] theorem linesDegree_map_inl (B : List ℕ) : linesDegree (B.map Sum.inl) = 0 := by
  induction B <;> simp_all [linesDegree]

private theorem two_eq_zero : (2 : ZMod 2) = 0 := rfl

private theorem map_inl_fst {A : Type*} (w : List (ℕ × A)) :
    (w.map fun z => (Sum.inl z.1 : ℕ ⊕ ℤ)) = (w.map Prod.fst).map Sum.inl := by
  simp

/-- Moving one marker to the right past some letters. -/
theorem markerParity_move_one (A C D : List (ℕ ⊕ ℤ)) {m : ℕ} (h : m ∉ markersOf C) :
    markerParity (A ++ .inl m :: (C ++ D)) =
      markerParity (A ++ (C ++ .inl m :: D)) + ((markersOf C).length + linesDegree C) := by
  induction A with
  | nil =>
    induction C with
    | nil => simp [linesDegree, markersOf]
    | cons a C ih =>
      cases a with
      | inl a =>
        simp only [markersOf, List.filterMap_cons, Sum.getLeft?, List.mem_cons, not_or] at h
        have ih := ih h.2
        simp only [List.nil_append, List.cons_append, markerParity, linesDegree, markersOf,
          List.filterMap_cons, List.filterMap_append, Sum.getLeft?, List.countP_cons,
          List.countP_append, List.length_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero] at ih ⊢
        rcases Nat.lt_or_gt_of_ne h.1 with ha | ha
        · simp only [ha, ha.not_gt, decide_true, decide_false, if_true, if_false,
            Bool.false_eq_true]
          linear_combination ih - two_eq_zero
        · simp only [ha, ha.not_gt, decide_true, decide_false, if_true, if_false,
            Bool.false_eq_true]
          linear_combination ih
      | inr k =>
        simp only [markersOf, List.filterMap_cons, Sum.getLeft?] at h
        have ih := ih h
        simp only [List.nil_append, List.cons_append, markerParity, linesDegree, markersOf,
          List.filterMap_cons, List.filterMap_append, Sum.getLeft?, List.countP_append,
          List.length_cons, List.length_append, Nat.cast_add, Nat.cast_one] at ih ⊢
        linear_combination ih - (k : ZMod 2) * two_eq_zero
  | cons a A ih =>
    cases a <;>
    · simp only [List.cons_append, markerParity, ih, markersOf, List.filterMap_append,
        List.filterMap_cons, Sum.getLeft?, List.countP_append, List.countP_cons,
        List.length_append, List.length_cons]
      push_cast
      ring

/-- **Moving a block of markers past some letters** changes the parity by the product of their
degrees. -/
theorem markerParity_move (A C D : List (ℕ ⊕ ℤ)) {B : List ℕ}
    (h : ∀ m ∈ B, m ∉ markersOf C) :
    markerParity (A ++ (B.map Sum.inl ++ (C ++ D))) =
      markerParity (A ++ (C ++ (B.map Sum.inl ++ D))) +
        (B.length : ZMod 2) * ((markersOf C).length + linesDegree C) := by
  induction B generalizing A with
  | nil => simp
  | cons m B ih =>
    have e := ih (A ++ [.inl m]) fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.append_assoc, List.singleton_append] at e
    rw [List.map_cons, List.cons_append, e,
      markerParity_move_one A C (B.map Sum.inl ++ D) (h m List.mem_cons_self),
      List.cons_append, List.length_cons]
    push_cast
    ring

/-- Removing a marker that is followed by an odd line. -/
theorem markerParity_remove (X Y : List (ℕ ⊕ ℤ)) {m : ℕ} {k : ℤ} (hk : (k : ZMod 2) = 1)
    (hm : m ∉ markersOf Y) :
    markerParity (X ++ .inl m :: .inr k :: Y) = markerParity (X ++ Y) +
      (countAbove m (markersOf (X ++ Y)) + linesDegree X) := by
  induction X with
  | nil =>
    have := countBelow_add_countAbove hm
    simp only [countBelow, countAbove] at this
    simp only [List.nil_append, markerParity, linesDegree, countAbove, markersOf,
      List.filterMap_cons, Sum.getLeft?, hk] at this ⊢
    linear_combination (norm := (ring_nf; simp [two_eq_zero])) this
  | cons a X ih =>
    cases a <;>
    · simp only [List.cons_append, markerParity, linesDegree, countAbove, markersOf,
        List.filterMap_append, List.filterMap_cons, Sum.getLeft?, List.countP_append,
        List.countP_cons, List.length_append, List.length_cons, ih]
      push_cast
      (try split_ifs) <;> ring

/-- Renaming the marker `s` to `m` in its place. -/
theorem markerParity_rename (X Y : List (ℕ ⊕ ℤ)) {s m : ℕ} (hs : s ∉ markersOf (X ++ Y))
    (hm : m ∉ markersOf (X ++ Y)) :
    markerParity (X ++ .inl m :: Y) = markerParity (X ++ .inl s :: Y) +
      (countBelow m (markersOf (X ++ Y)) + countBelow s (markersOf (X ++ Y))) := by
  induction X with
  | nil =>
    simp only [List.nil_append, markerParity, countBelow]
    linear_combination -((List.countP (fun x => decide (x < s)) (markersOf Y) : ℕ) : ZMod 2) *
      two_eq_zero
  | cons a X ih =>
    cases a with
    | inr k =>
      simp only [markersOf, List.cons_append, List.filterMap_cons, Sum.getLeft?] at hs hm ih ⊢
      simp only [markerParity, ih hs hm, markersOf, List.filterMap_append, List.filterMap_cons,
        Sum.getLeft?, List.length_append, List.length_cons]
      push_cast
      ring
    | inl a =>
      simp only [markersOf, List.cons_append, List.filterMap_cons, Sum.getLeft?, List.mem_cons,
        not_or] at hs hm ih ⊢
      simp only [markerParity, ih hs.2 hm.2, markersOf, List.filterMap_append,
        List.filterMap_cons, Sum.getLeft?, List.countP_append, List.countP_cons, countBelow]
      push_cast
      rcases Nat.lt_or_gt_of_ne hs.1 with h₁ | h₁ <;>
        rcases Nat.lt_or_gt_of_ne hm.1 with h₂ | h₂ <;>
        simp [h₁, h₂, h₁.not_gt, h₂.not_gt] <;>
        linear_combination (norm := (ring_nf <;> simp [two_eq_zero]))

variable {L : Type u} {W CI OI OO : Type} (d : ℤ)

/-- The markers of an item are its slots. -/
@[simp] theorem markersOf_letters (x : CellItem L W CI OI OO) :
    markersOf (x.letters d) = x.word.map Prod.fst := by
  rw [CellItem.letters, markersOf_append, map_inl_fst, markersOf_map_inl]
  simp [markersOf]

/-- The markers of a list of items are their slots. -/
theorem markersOf_itemLetters (g : List (CellItem L W CI OI OO)) :
    markersOf (itemLetters d g) = g.flatMap fun x => x.word.map Prod.fst := by
  induction g with
  | nil => rfl
  | cons x g ih =>
    simp only [itemLetters, List.flatMap_cons, markersOf_append, markersOf_letters] at ih ⊢
    rw [ih]

/-- The degree of the letters of items is their degree. -/
theorem degree_itemLetters (g : List (CellItem L W CI OI OO)) :
    ((markersOf (itemLetters d g)).length : ZMod 2) + linesDegree (itemLetters d g) =
      (itemsDegree d g : ZMod 2) := by
  induction g with
  | nil => simp [itemLetters, itemsDegree, markersOf, linesDegree]
  | cons x g ih =>
    simp only [itemLetters, List.flatMap_cons, itemsDegree, List.map_cons, List.sum_cons,
      markersOf_append, markersOf_letters, linesDegree_append, List.length_append,
      List.length_map, Nat.cast_add, Int.cast_add] at ih ⊢
    rw [CellItem.letters, linesDegree_append, map_inl_fst, linesDegree_map_inl]
    simp only [linesDegree, Int.cast_sub, Int.cast_natCast]
    linear_combination ih

/-- Putting the same letters in front of two lists with the same markers adds the same parity. -/
theorem markerParity_append_perm (A : List (ℕ ⊕ ℤ)) {P Q : List (ℕ ⊕ ℤ)}
    (h : (markersOf P).Perm (markersOf Q)) :
    markerParity (A ++ P) + markerParity Q = markerParity (A ++ Q) + markerParity P := by
  induction A with
  | nil => simp [add_comm]
  | cons a A ih =>
    have hA : (markersOf (A ++ P)).Perm (markersOf (A ++ Q)) := by
      simpa using h.append_left (markersOf A)
    cases a <;>
      simp only [List.cons_append, markerParity, hA.countP_eq, hA.length_eq] <;>
      linear_combination ih

/-- The slots after an insertion are those before and those inserted. -/
theorem slots_insertAfter {x : ℕ} (B : List (ℕ × Option L))
    {g : List (CellItem L W CI OI OO)} (hx : IsStableSlot g x) :
    ((insertAfter d x B g).2.flatMap fun y => y.word.map Prod.fst).Perm
      (B.map Prod.fst ++ g.flatMap fun y => y.word.map Prod.fst) := by
  induction g with
  | nil =>
    obtain ⟨⟨y, hy, -⟩, -⟩ := hx
    cases hy
  | cons y g ih =>
    by_cases hy : x ∈ y.word.map Prod.fst
    · obtain ⟨a, l, c, hw, ha⟩ := exists_split hy
      rw [insertAfter_cons_split d B g hw ha, List.flatMap_cons, List.flatMap_cons,
        CellItem.word_modifyWord (by rw [hw]; simp), hw, ← List.append_assoc]
      refine List.Perm.append_right _ ?_
      rw [← List.map_append]
      refine List.Perm.map _ ?_
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        (List.perm_append_comm (l₁ := a ++ [(x, l)]) (l₂ := B)).append_right c
    · obtain ⟨⟨w, hw, hxw⟩, hst⟩ := hx
      rcases List.mem_cons.1 hw with rfl | hw
      · exact absurd hxw hy
      rw [insertAfter_cons_of_notMem d B g hy, List.flatMap_cons, List.flatMap_cons]
      have hg : IsStableSlot g x := ⟨⟨w, hw, hxw⟩, fun w hw => hst w (List.mem_cons_of_mem _ hw)⟩
      refine ((ih hg).append_left _).trans
        ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _

/-- **The exponent of an insertion** is the change of the parity from the block in front to the
block in its place. -/
theorem cast_insertAfter_fst {x : ℕ} (B : List (ℕ × Option L))
    {g : List (CellItem L W CI OI OO)} (hx : IsStableSlot g x)
    (hB : ∀ b ∈ B, b.1 ∉ g.flatMap fun y => y.word.map Prod.fst) :
    ((insertAfter d x B g).1 : ZMod 2) =
      markerParity ((B.map fun b => Sum.inl b.1) ++ itemLetters d g) +
        markerParity (itemLetters d (insertAfter d x B g).2) := by
  have hB' : ∀ {g' : List (ℕ ⊕ ℤ)}, (∀ b ∈ B, b.1 ∉ markersOf g') → ∀ m ∈ B.map Prod.fst,
      m ∉ markersOf g' := fun h m hm => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
    exact h b hb
  induction g with
  | nil =>
    obtain ⟨⟨y, hy, -⟩, -⟩ := hx
    cases hy
  | cons y g ih =>
    rw [List.flatMap_cons] at hB
    by_cases hy : x ∈ y.word.map Prod.fst
    · obtain ⟨a, l, c, hw, ha⟩ := exists_split hy
      rw [insertAfter_cons_split d B g hw ha]
      have hwne : y.word ≠ [] := by rw [hw]; simp
      have hdeg : (y.modifyWord fun _ => a ++ (x, l) :: (B ++ c)).degree d -
          ((y.modifyWord fun _ => a ++ (x, l) :: (B ++ c)).word.length : ℕ) =
          y.degree d - (y.word.length : ℕ) := by
        have e := y.degree_modifyWord_of_isStable d
          (f := fun w => w.take (a.length + 1) ++ B ++ w.drop (a.length + 1)) (k := B.length)
          (fun w => by simp only [List.length_append, List.length_take, List.length_drop]; omega)
          (hx.2 y List.mem_cons_self hy)
        rw [y.modifyWord_eq_const fun w => w.take (a.length + 1) ++ B ++ w.drop (a.length + 1), hw,
          show a ++ (x, l) :: c = (a ++ [(x, l)]) ++ c by simp,
          List.take_left' (by simp), List.drop_left' (by simp)] at e
        simp only [List.append_assoc, List.cons_append, List.nil_append] at e
        rw [e, CellItem.word_modifyWord hwne, hw]
        simp
        ring
      simp only [itemLetters, List.flatMap_cons, CellItem.letters]
      rw [hdeg, CellItem.word_modifyWord hwne, hw]
      have hC : ∀ m ∈ B.map Prod.fst,
          m ∉ markersOf ((a ++ [(x, l)]).map fun z => (Sum.inl z.1 : ℕ ⊕ ℤ)) := by
        rw [map_inl_fst, markersOf_map_inl]
        intro m hm hma
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
        refine hB b hb (List.mem_append_left _ ?_)
        rw [hw, show a ++ (x, l) :: c = (a ++ [(x, l)]) ++ c by simp, List.map_append]
        exact List.mem_append_left _ hma
      have e := markerParity_move [] ((a ++ [(x, l)]).map fun z => Sum.inl z.1)
        ((c.map fun z => Sum.inl z.1) ++
          .inr (y.degree d - ((a ++ (x, l) :: c).length : ℕ)) :: itemLetters d g) hC
      rw [map_inl_fst (a ++ [(x, l)]), markersOf_map_inl, linesDegree_map_inl,
        List.map_map, List.map_map] at e
      simp only [List.nil_append, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append, Function.comp_def, itemLetters, List.length_map, List.length_append,
        List.length_cons, List.length_nil, add_zero] at e ⊢
      rw [e]
      push_cast
      linear_combination (norm := (ring_nf; simp [two_eq_zero]))
    · have hst : IsStableSlot g x := by
        obtain ⟨⟨w, hw, hxw⟩, hst⟩ := hx
        rcases List.mem_cons.1 hw with rfl | hw
        · exact absurd hxw hy
        · exact ⟨⟨w, hw, hxw⟩, fun w hw => hst w (List.mem_cons_of_mem _ hw)⟩
      have hC := hB' (g' := y.letters d) fun b hb h => hB b hb
        (List.mem_append_left _ (by rwa [markersOf_letters] at h))
      rw [insertAfter_cons_of_notMem d B g hy]
      have e₁ := ih hst fun b hb h => hB b hb (List.mem_append_right _ h)
      have e₂ := markerParity_move [] (y.letters d) (itemLetters d g) hC
      have e₃ := markerParity_append_perm (y.letters d)
        (P := (B.map fun b => Sum.inl b.1) ++ itemLetters d g)
        (Q := itemLetters d (insertAfter d x B g).2) (by
          rw [markersOf_append, map_inl_fst, markersOf_map_inl,
            markersOf_itemLetters, markersOf_itemLetters]
          exact (slots_insertAfter d B hst).symm)
      have hdeg := degree_itemLetters d [y]
      simp only [itemLetters, List.flatMap_cons, List.flatMap_nil, List.append_nil, itemsDegree,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hdeg
      simp only [itemLetters, List.flatMap_cons, List.map_map, Function.comp_def, List.nil_append,
        List.length_map] at e₁ e₂ e₃ ⊢
      push_cast
      rw [e₁, e₂, ← hdeg]
      linear_combination (norm := (ring_nf; simp [two_eq_zero])) e₃

end ChainFactorization
