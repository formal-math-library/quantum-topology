/-
Insertions of blocks of markers at different slots.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueDegree
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination

/-!
# Insertions in one of two lists

An insertion of a block after a slot acts on the list holding that slot, and passes a list in front
of it at the cost of the length of the block times the degree of that list.

* `ChainFactorization.insertAfter_append_left`, `insertAfter_append_right`: one of two lists.
-/

universe u

namespace ChainFactorization

variable {L : Type u} {W CI OI OO : Type}

namespace CellItem

theorem modifyWord_eq_const (x : CellItem L W CI OI OO)
    (f : List (ℕ × Option L) → List (ℕ × Option L)) :
    x.modifyWord f = x.modifyWord fun _ => f x.word := by
  cases x <;> rfl

theorem modifyWord_modifyWord (x : CellItem L W CI OI OO)
    (f g : List (ℕ × Option L) → List (ℕ × Option L)) :
    (x.modifyWord f).modifyWord g = x.modifyWord (g ∘ f) := by
  cases x <;> rfl

theorem word_modifyWord {x : CellItem L W CI OI OO} (h : x.word ≠ [])
    (f : List (ℕ × Option L) → List (ℕ × Option L)) : (x.modifyWord f).word = f x.word := by
  cases x <;> simp_all [word, modifyWord]

end CellItem

/-- The slots of a word that contain `x`, split at its first occurrence. -/
theorem exists_split {w : List (ℕ × Option L)} {x : ℕ} (h : x ∈ w.map Prod.fst) :
    ∃ a l c, w = a ++ (x, l) :: c ∧ x ∉ a.map Prod.fst := by
  induction w with
  | nil => simp at h
  | cons p w ih =>
    by_cases hp : p.1 = x
    · exact ⟨[], p.2, w, by subst hp; simp, by simp⟩
    · simp only [List.map_cons, List.mem_cons, Ne.symm hp, false_or] at h
      obtain ⟨a, l, c, rfl, ha⟩ := ih h
      refine ⟨p :: a, l, c, rfl, ?_⟩
      rw [List.map_cons, List.mem_cons, not_or]
      exact ⟨Ne.symm hp, ha⟩

variable (d : ℤ)

theorem insertAfter_cons_of_notMem {x : ℕ} (B : List (ℕ × Option L)) {y : CellItem L W CI OI OO}
    (g : List (CellItem L W CI OI OO)) (h : x ∉ y.word.map Prod.fst) :
    insertAfter d x B (y :: g) =
      ((B.length : ℤ) * y.degree d + (insertAfter d x B g).1, y :: (insertAfter d x B g).2) := by
  have hi : y.word.findIdx? (fun z => z.1 = x) = none := by
    by_contra hne
    exact h (findIdx?_slot_isSome.1 (Option.isSome_iff_ne_none.2 hne))
  conv_lhs => unfold insertAfter
  rw [hi]

theorem insertAfter_cons_split {x : ℕ} (B : List (ℕ × Option L)) {y : CellItem L W CI OI OO}
    (g : List (CellItem L W CI OI OO)) {a c : List (ℕ × Option L)} {l : Option L}
    (hy : y.word = a ++ (x, l) :: c) (ha : x ∉ a.map Prod.fst) :
    insertAfter d x B (y :: g) = ((B.length : ℤ) * (a.length + 1),
      y.modifyWord (fun _ => a ++ (x, l) :: (B ++ c)) :: g) := by
  have hi : y.word.findIdx? (fun z => z.1 = x) = some a.length := by
    rw [hy, List.findIdx?_append, List.findIdx?_eq_none_iff.2 fun z hz => ?_]
    · simp [List.findIdx?_cons]
    · simp only [decide_eq_false_iff_not]
      exact fun e => ha (List.mem_map.2 ⟨z, hz, e⟩)
  have hw : y.word.take (a.length + 1) ++ B ++ y.word.drop (a.length + 1) =
      a ++ (x, l) :: (B ++ c) := by
    rw [hy, show a ++ (x, l) :: c = (a ++ [(x, l)]) ++ c by simp,
      List.take_left' (by simp), List.drop_left' (by simp)]
    simp
  conv_lhs => unfold insertAfter
  rw [hi]
  simp only
  rw [CellItem.modifyWord_eq_const, hw]

theorem insertAfter_append_left {x : ℕ} (B : List (ℕ × Option L))
    {g g' : List (CellItem L W CI OI OO)} (h : ∃ y ∈ g, x ∈ y.word.map Prod.fst) :
    insertAfter d x B (g ++ g') =
      ((insertAfter d x B g).1, (insertAfter d x B g).2 ++ g') := by
  induction g with
  | nil => simp at h
  | cons y g ih =>
    by_cases hy : x ∈ y.word.map Prod.fst
    · obtain ⟨a, l, c, hw, ha⟩ := exists_split hy
      rw [List.cons_append, insertAfter_cons_split d B _ hw ha, insertAfter_cons_split d B _ hw ha]
      rfl
    · obtain ⟨z, hz, hxz⟩ := h
      rcases List.mem_cons.1 hz with rfl | hz
      · exact absurd hxz hy
      rw [List.cons_append, insertAfter_cons_of_notMem d B _ hy,
        insertAfter_cons_of_notMem d B _ hy, ih ⟨z, hz, hxz⟩]
      rfl

theorem insertAfter_append_right {x : ℕ} (B : List (ℕ × Option L))
    {g g' : List (CellItem L W CI OI OO)} (h : ∀ y ∈ g, x ∉ y.word.map Prod.fst) :
    insertAfter d x B (g ++ g') = ((B.length : ℤ) * itemsDegree d g + (insertAfter d x B g').1,
      g ++ (insertAfter d x B g').2) := by
  induction g with
  | nil => simp [itemsDegree]
  | cons y g ih =>
    rw [List.cons_append, insertAfter_cons_of_notMem d B _ (h y List.mem_cons_self),
      ih fun z hz => h z (List.mem_cons_of_mem _ hz)]
    simp [itemsDegree]
    ring

end ChainFactorization
