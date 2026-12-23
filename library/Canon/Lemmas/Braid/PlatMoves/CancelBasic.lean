import Canon.Lemmas.Braid.PlatWalk

/-!
# A letter and its inverse in a braid word: the two crossings in the plat closure

Let `u ++ (i, b) :: (i, !b) :: v` be a braid word on `2n` strands in which a letter is followed by
its inverse. This file names the crossings of the two letters in the plat closure of the word,
and the crossing that a letter of the shorter word `u ++ v` becomes; it computes the letters of
the long word, the ends of the two crossings as half-edges of the picture, and the two arcs that
join the two crossings.

## Main definitions and statements

* `Braid.PlatModel.Cancel.upper`, `Braid.PlatModel.Cancel.lower`: the crossings of the two
  letters.
* `Braid.PlatModel.Cancel.skip`: the crossing of the long word that a crossing of `u ++ v`
  becomes.
* `Braid.PlatModel.Cancel.edge_upper_zero`, `Braid.PlatModel.Cancel.edge_lower_two`: the two
  crossings are joined by two arcs, which bound a face with two sides.
-/

namespace Braid

namespace PlatModel

namespace Cancel

variable {n : ℕ} (u v : List (Fin (2 * n - 1) × Bool)) (i : Fin (2 * n - 1)) (b : Bool)

/-- The word `u ++ (i, b) :: (i, !b) :: v` has two letters more than the word `u ++ v`. -/
theorem length_long : (u ++ (i, b) :: (i, !b) :: v).length = (u ++ v).length + 2 := by
  simp only [List.length_append, List.length_cons]
  omega

/-- The crossing of the first of the two letters. -/
def upper : Fin (u ++ (i, b) :: (i, !b) :: v).length :=
  ⟨u.length, by rw [length_long, List.length_append]; omega⟩

/-- The crossing of the second of the two letters. -/
def lower : Fin (u ++ (i, b) :: (i, !b) :: v).length :=
  ⟨u.length + 1, by rw [length_long, List.length_append]; omega⟩

/-- The crossing of the long word that a crossing of the short word becomes. -/
def skip (x : Fin (u ++ v).length) : Fin (u ++ (i, b) :: (i, !b) :: v).length :=
  if x.val < u.length then ⟨x.val, by rw [length_long]; omega⟩
  else ⟨x.val + 2, by rw [length_long]; omega⟩

/-- The level of the crossing of the long word that the crossing `x` of the short word becomes: the
level of `x` if that is less than the length of `u`, and two more otherwise. -/
theorem skip_val (x : Fin (u ++ v).length) :
    (skip u v i b x).val = if x.val < u.length then x.val else x.val + 2 := by
  unfold skip
  split_ifs <;> rfl

/-- The letter of the long word at the upper crossing is `(i, b)`. -/
theorem get_upper : (u ++ (i, b) :: (i, !b) :: v).get (upper u v i b) = (i, b) := by
  simp [upper]

/-- The letter of the long word at the lower crossing is `(i, !b)`. -/
theorem get_lower : (u ++ (i, b) :: (i, !b) :: v).get (lower u v i b) = (i, !b) := by
  simp [lower]

/-- The letter of the long word at the crossing that `x` becomes is the letter of the short word at
`x`. -/
theorem get_skip (x : Fin (u ++ v).length) :
    (u ++ (i, b) :: (i, !b) :: v).get (skip u v i b x) = (u ++ v).get x := by
  have hx : x.val < u.length + v.length := lt_of_lt_of_eq x.isLt List.length_append
  simp only [List.get_eq_getElem, skip_val]
  split_ifs with h
  · rw [List.getElem_append_left h, List.getElem_append_left h]
  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    have e : x.val + 2 - u.length = (x.val - u.length) + 1 + 1 := by omega
    simp only [e, List.getElem_cons_succ]

/-- At a level `l` less than the length of `u`, the long word and the short word cross the same
positions. -/
theorem touches_lt {l : ℕ} (hl : l < u.length) (p : ℕ) :
    platTouches (u ++ (i, b) :: (i, !b) :: v) l p = platTouches (u ++ v) l p := by
  rw [platTouches_append, if_pos hl, platTouches_append, if_pos hl]

/-- At the level `u.length` of the first of the two letters, the long word crosses exactly the
positions `i` and `i + 1`. -/
theorem touches_upper (p : ℕ) :
    platTouches (u ++ (i, b) :: (i, !b) :: v) u.length p = (p == i.val || p == i.val + 1) := by
  rw [platTouches_append, if_neg (lt_irrefl _), Nat.sub_self, platTouches_cons_zero]

/-- At the level `u.length + 1` of the second of the two letters, the long word crosses exactly the
positions `i` and `i + 1`. -/
theorem touches_lower (p : ℕ) :
    platTouches (u ++ (i, b) :: (i, !b) :: v) (u.length + 1) p =
      (p == i.val || p == i.val + 1) := by
  rw [platTouches_append, if_neg (by omega), Nat.add_sub_cancel_left, platTouches_cons_succ,
    platTouches_cons_zero]

/-- For `l` at least the length of `u`, the long word crosses at level `l + 2` the positions that
the short word crosses at level `l`. -/
theorem touches_ge {l : ℕ} (hl : u.length ≤ l) (p : ℕ) :
    platTouches (u ++ (i, b) :: (i, !b) :: v) (l + 2) p = platTouches (u ++ v) l p := by
  have e : l + 2 - u.length = (l - u.length) + 1 + 1 := by omega
  rw [platTouches_append, if_neg (by omega), platTouches_append, if_neg (by omega), e,
    platTouches_cons_succ, platTouches_cons_succ]

/-- The upper crossing is at level `u.length`. -/
theorem upper_val : (upper u v i b).val = u.length := rfl

/-- The lower crossing is at level `u.length + 1`. -/
theorem lower_val : (lower u v i b).val = u.length + 1 := rfl

/-- The upper crossing is a member of the list of the two crossings. -/
theorem upper_mem : upper u v i b ∈ [upper u v i b, lower u v i b] := List.mem_cons_self

/-- The lower crossing is a member of the list of the two crossings. -/
theorem lower_mem : lower u v i b ∈ [upper u v i b, lower u v i b] :=
  List.mem_cons_of_mem _ List.mem_cons_self

/-- The four ends of the upper crossing, as half-edges. -/
theorem platDart_upper :
    platDart (u ++ (i, b) :: (i, !b) :: v) (upper u v i b, 0) = (u.length + 1, i.val + 1, false) ∧
    platDart (u ++ (i, b) :: (i, !b) :: v) (upper u v i b, 1) = (u.length, i.val + 1, true) ∧
    platDart (u ++ (i, b) :: (i, !b) :: v) (upper u v i b, 2) = (u.length, i.val, true) ∧
    platDart (u ++ (i, b) :: (i, !b) :: v) (upper u v i b, 3) = (u.length + 1, i.val, false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [platDart_zero, get_upper, upper_val]
  · rw [platDart_one, get_upper, upper_val]
  · rw [platDart_two, get_upper, upper_val]
  · rw [platDart_three, get_upper, upper_val]

/-- The four ends of the lower crossing, as half-edges. -/
theorem platDart_lower :
    platDart (u ++ (i, b) :: (i, !b) :: v) (lower u v i b, 0) =
      (u.length + 2, i.val + 1, false) ∧
    platDart (u ++ (i, b) :: (i, !b) :: v) (lower u v i b, 1) = (u.length + 1, i.val + 1, true) ∧
    platDart (u ++ (i, b) :: (i, !b) :: v) (lower u v i b, 2) = (u.length + 1, i.val, true) ∧
    platDart (u ++ (i, b) :: (i, !b) :: v) (lower u v i b, 3) =
      (u.length + 2, i.val, false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [platDart_zero, get_lower, lower_val]
  · rw [platDart_one, get_lower, lower_val]
  · rw [platDart_two, get_lower, lower_val]
  · rw [platDart_three, get_lower, lower_val]

/-- The arc at the lower right end of the upper crossing ends at the upper right end of the
lower crossing. -/
theorem edge_upper_zero :
    (platClosure n (u ++ (i, b) :: (i, !b) :: v)).edge (upper u v i b, 0) =
      (lower u v i b, 1) := by
  have e : platFlip (platDart (u ++ (i, b) :: (i, !b) :: v) (upper u v i b, 0)) =
      platDart (u ++ (i, b) :: (i, !b) :: v) (lower u v i b, 1) := by
    rw [(platDart_upper u v i b).1, (platDart_lower u v i b).2.1]; rfl
  have hr : Reach (u ++ (i, b) :: (i, !b) :: v)
      (platFlip (platDart (u ++ (i, b) :: (i, !b) :: v) (upper u v i b, 0)))
      (platDart (u ++ (i, b) :: (i, !b) :: v) (lower u v i b, 1)) := by
    rw [e]
    exact Reach.refl (platDart_spec _ _).2.1
  exact edge_eq_of_reach hr

/-- The arc at the upper left end of the lower crossing ends at the lower left end of the upper
crossing. -/
theorem edge_lower_two :
    (platClosure n (u ++ (i, b) :: (i, !b) :: v)).edge (lower u v i b, 2) =
      (upper u v i b, 3) := by
  have e : platFlip (platDart (u ++ (i, b) :: (i, !b) :: v) (lower u v i b, 2)) =
      platDart (u ++ (i, b) :: (i, !b) :: v) (upper u v i b, 3) := by
    rw [(platDart_lower u v i b).2.2.1, (platDart_upper u v i b).2.2.2]; rfl
  have hr : Reach (u ++ (i, b) :: (i, !b) :: v)
      (platFlip (platDart (u ++ (i, b) :: (i, !b) :: v) (lower u v i b, 2)))
      (platDart (u ++ (i, b) :: (i, !b) :: v) (upper u v i b, 3)) := by
    rw [e]
    exact Reach.refl (platDart_spec _ _).2.1
  exact edge_eq_of_reach hr

end Cancel

end PlatModel

end Braid
