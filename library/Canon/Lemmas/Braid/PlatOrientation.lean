import Canon.Braid.Plat
import Canon.Lemmas.Braid.PlatWalk

/-!
# An orientation of the plat closure of a braid word with trivial permutation

A braid word permutes the positions of its strands (`Braid.platPerm`). If the strands come back
to their positions, each component of the plat closure runs down a strand that starts at an even
position, through a cup, up the strand that starts at the next position and through a cap. So
the plat closure is oriented by letting the strands that start at the even positions point down
and the others point up (`Braid.platOrientation`).

The directions of the strands on each line of the picture (`Braid.platDown`) are found from the
top of the word to its bottom: each letter exchanges the directions at the two positions that it
crosses. The orientation is the one whose strand leaves a crossing at a lower end when it points
down there and at an upper end when it points up there
(`Braid.platOrientation_out_zero`, `Braid.platOrientation_out_one`).

That this rule is an orientation is proved along the walks that define the arcs of the plat
closure (`Braid.PlatModel.reach_edge`): the flow of a strand through the half-edges
(`Braid.platFlow`) is kept along vertical segments, caps and cups (`Braid.platFlow_platStep`).
-/

namespace Braid

/-- The permutation of the positions of the strands by a braid word, given by the indices of its
letters: the product of the transpositions `(i, i + 1)`. The strand that is at the position `p`
below the word is at the position `platPerm is p` above it. -/
def platPerm (is : List ℕ) : Equiv.Perm ℕ :=
  (is.map fun i => Equiv.swap i (i + 1)).prod

/-- Whether the strand at the position `p` on the line `l` points down, when the strands that
start at the even positions above the word point down and the others point up: the strand at
the position `p` after the first `l` letters starts at an even position. -/
def platDown (is : List ℕ) (l p : ℕ) : Bool :=
  decide (platPerm (is.take l) p % 2 = 0)

/-- The permutation of the empty word is the identity. -/
@[simp]
theorem platPerm_nil : platPerm [] = 1 :=
  rfl

/-- The permutation of a word that starts with the letter `i`. -/
theorem platPerm_cons (i : ℕ) (is : List ℕ) :
    platPerm (i :: is) = Equiv.swap i (i + 1) * platPerm is := by
  simp [platPerm]

/-- The permutation of a concatenation of words is the product of their permutations. -/
theorem platPerm_append (is js : List ℕ) : platPerm (is ++ js) = platPerm is * platPerm js := by
  simp [platPerm]

/-- The permutation of the reversed word is the inverse permutation. -/
theorem platPerm_reverse (is : List ℕ) : platPerm is.reverse = (platPerm is)⁻¹ := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.reverse_cons, platPerm_append, ih, platPerm_cons, platPerm_cons, platPerm_nil,
      mul_one, mul_inv_rev, Equiv.swap_inv]

/-- On the top line the strands at the even positions point down. -/
theorem platDown_zero (is : List ℕ) (p : ℕ) : platDown is 0 p = decide (p % 2 = 0) := by
  unfold platDown
  rw [List.take_zero]
  rfl

/-- Below the letter `i` the directions are those above it with the positions `i` and `i + 1`
exchanged. -/
theorem platDown_succ {is : List ℕ} {l i : ℕ} (h : is[l]? = some i) (p : ℕ) :
    platDown is (l + 1) p = platDown is l (Equiv.swap i (i + 1) p) := by
  have hl : l < is.length := by
    by_contra hl
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  have hi : is[l] = i := by
    rw [List.getElem?_eq_getElem hl] at h
    exact Option.some.inj h
  unfold platDown
  rw [← List.take_concat_get' is l hl, platPerm_append, hi, platPerm_cons, platPerm_nil, mul_one,
    Equiv.Perm.mul_apply]

/-- Below the word the directions do not change. -/
theorem platDown_of_length_le {is : List ℕ} {l : ℕ} (h : is.length ≤ l) (p : ℕ) :
    platDown is l p = platDown is is.length p := by
  unfold platDown
  rw [List.take_of_length_le h, List.take_length]

/-- A letter does not change the directions at the positions that it does not cross. -/
theorem platDown_succ_of_ne {is : List ℕ} {l i : ℕ} (h : is[l]? = some i) {p : ℕ} (h1 : p ≠ i)
    (h2 : p ≠ i + 1) : platDown is (l + 1) p = platDown is l p := by
  rw [platDown_succ h, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Partner positions have opposite parities. -/
theorem decide_platMate_mod_two (p : ℕ) :
    decide (PlatModel.platMate p % 2 = 0) = !decide (p % 2 = 0) := by
  unfold PlatModel.platMate
  split_ifs with h
  · have : (p + 1) % 2 ≠ 0 := by omega
    simp [h, this]
  · have : (p - 1) % 2 = 0 := by omega
    simp [h, this]

section Orientation

variable {n : ℕ} (w : List (Fin (2 * n - 1) × Bool))

/-- Whether the strand, with the directions of `Braid.platDown`, leaves the point of a half-edge
through this half-edge: downwards through a half-edge below its line, upwards through a
half-edge above its line. -/
def platFlow (x : ℕ × ℕ × Bool) : Bool :=
  x.2.2 == platDown (w.map fun y => y.1.val) x.1 x.2.1

/-- The two half-edges at a point: the strand leaves the point through exactly one of them. -/
theorem platFlow_platFlip (x : ℕ × ℕ × Bool) :
    platFlow w (PlatModel.platFlip x) = !platFlow w x := by
  obtain ⟨l, p, s⟩ := x
  simp only [platFlow, PlatModel.platFlip]
  cases s <;> cases platDown (w.map fun y => y.1.val) l p <;> rfl

/-- The index of the letter at a level of the word. -/
theorem getElem?_map_val (l : ℕ) :
    (w.map fun y => y.1.val)[l]? = (w[l]?).map fun y => y.1.val := by
  simp

/-- A position that the letter at the level `l` does not cross keeps its direction across that
level. -/
theorem platDown_succ_of_platTouches {l p : ℕ} (h : PlatModel.platTouches w l p = false) :
    platDown (w.map fun y => y.1.val) (l + 1) p = platDown (w.map fun y => y.1.val) l p := by
  unfold PlatModel.platTouches at h
  cases hx : w[l]? with
  | none =>
    have hl : w.length ≤ l := by
      by_contra hl
      rw [List.getElem?_eq_getElem (by omega)] at hx
      cases hx
    rw [platDown_of_length_le (l := l + 1) (by simp; omega),
      platDown_of_length_le (l := l) (by simp; omega)]
  | some x =>
    rw [hx] at h
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    exact platDown_succ_of_ne (by rw [getElem?_map_val, hx]; rfl) h.1 h.2

/-- Along a piece of strand that does not end at a crossing the flow is kept: if the strands
below the word have opposite directions at partner positions, a step of the walk from a
half-edge that is not an end of a crossing leads to a half-edge with the same flow. -/
theorem platFlow_platStep
    (hw : ∀ p, platDown (w.map fun y => y.1.val) w.length (PlatModel.platMate p) =
      !platDown (w.map fun y => y.1.val) w.length p)
    {x : ℕ × ℕ × Bool} (hx : PlatModel.platIsDart w x = false) :
    platFlow w (PlatModel.platStep w x) = platFlow w x := by
  obtain ⟨l, p, s⟩ := x
  cases s
  · -- a half-edge above its line
    rw [PlatModel.platStep_false]
    split_ifs with hl
    · obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      rw [PlatModel.platIsDart_succ_false] at hx
      simp only [platFlow, Nat.add_sub_cancel]
      rw [platDown_succ_of_platTouches w hx]
    · have hl0 : l = 0 := by omega
      subst hl0
      simp only [platFlow]
      rw [platDown_zero, platDown_zero, decide_platMate_mod_two]
      cases decide (p % 2 = 0) <;> rfl
  · -- a half-edge below its line
    rw [PlatModel.platStep_true]
    rw [PlatModel.platIsDart_true] at hx
    split_ifs with hl
    · simp only [platFlow]
      rw [platDown_succ_of_platTouches w hx]
    · simp only [platFlow]
      rw [platDown_of_length_le (l := l) (by simp; omega),
        platDown_of_length_le (l := l) (p := p) (by simp; omega), List.length_map, hw]
      cases platDown (w.map fun y => y.1.val) w.length p <;> rfl

/-- The flow at the end of a crossing where a walk stops is the flow at its start. -/
theorem platFlow_eq_of_reach
    (hw : ∀ p, platDown (w.map fun y => y.1.val) w.length (PlatModel.platMate p) =
      !platDown (w.map fun y => y.1.val) w.length p)
    {x y : ℕ × ℕ × Bool} (h : PlatModel.Reach w x y) : platFlow w x = platFlow w y :=
  h.induction (motive := fun z => platFlow w z = platFlow w y) rfl
    fun _ hz _ ih => (platFlow_platStep w hw hz).symm.trans ih

/-- The index of the letter of a crossing, in the list of the indices of the letters. -/
theorem getElem?_map_val_get (c : Fin w.length) :
    (w.map fun y => y.1.val)[c.val]? = some (w.get c).1.val := by
  rw [getElem?_map_val, List.getElem?_eq_getElem c.isLt]
  rfl

/-- Below a crossing, the strand at its right position has the direction of the strand at its
left position above it. -/
theorem platDown_succ_get_add_one (c : Fin w.length) :
    platDown (w.map fun y => y.1.val) (c.val + 1) ((w.get c).1.val + 1) =
      platDown (w.map fun y => y.1.val) c.val (w.get c).1.val := by
  rw [platDown_succ (getElem?_map_val_get w c), Equiv.swap_apply_right]

/-- Below a crossing, the strand at its left position has the direction of the strand at its
right position above it. -/
theorem platDown_succ_get (c : Fin w.length) :
    platDown (w.map fun y => y.1.val) (c.val + 1) (w.get c).1.val =
      platDown (w.map fun y => y.1.val) c.val ((w.get c).1.val + 1) := by
  rw [platDown_succ (getElem?_map_val_get w c), Equiv.swap_apply_left]

/-- If the strands of a word come back to their positions, the strands below the word have
opposite directions at partner positions. -/
theorem platDown_platMate_of_platPerm_eq_one (h : platPerm (w.map fun x => x.1.val) = 1)
    (p : ℕ) :
    platDown (w.map fun y => y.1.val) w.length (PlatModel.platMate p) =
      !platDown (w.map fun y => y.1.val) w.length p := by
  have hlen : w.length = (w.map fun y => y.1.val).length := by simp
  unfold platDown
  rw [hlen, List.take_length, h]
  exact decide_platMate_mod_two p

/-- **The orientation of the plat closure of a word with trivial permutation.** If the strands
of a braid word come back to their positions, its plat closure is oriented so that the strands
that start at the even positions above the word point down and the others point up: the strand
leaves a crossing at a lower end when it points down there, and at an upper end when it points
up there. The components without crossings receive the direction `false`. -/
def platOrientation (h : platPerm (w.map fun x => x.1.val) = 1) :
    (platClosure n w).Orientation where
  out d := !platFlow w (platDart w d)
  out_edge d := by
    have hr := platFlow_eq_of_reach w (platDown_platMate_of_platPerm_eq_one w h)
      (PlatModel.reach_edge w d)
    rw [platFlow_platFlip] at hr
    rw [← hr]
  out_opp d := by
    obtain ⟨c, k⟩ := d
    have h1 := platDown_succ_get_add_one w c
    have h2 := platDown_succ_get w c
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide
    rcases hk with rfl | rfl | rfl | rfl
    · change (!platFlow w (c.val, (w.get c).1.val, true)) =
        !!platFlow w (c.val + 1, (w.get c).1.val + 1, false)
      simp only [platFlow, h1]
      cases platDown (w.map fun y => y.1.val) c.val (w.get c).1.val <;> rfl
    · change (!platFlow w (c.val + 1, (w.get c).1.val, false)) =
        !!platFlow w (c.val, (w.get c).1.val + 1, true)
      simp only [platFlow, h2]
      cases platDown (w.map fun y => y.1.val) c.val ((w.get c).1.val + 1) <;> rfl
    · change (!platFlow w (c.val + 1, (w.get c).1.val + 1, false)) =
        !!platFlow w (c.val, (w.get c).1.val, true)
      simp only [platFlow, h1]
      cases platDown (w.map fun y => y.1.val) c.val (w.get c).1.val <;> rfl
    · change (!platFlow w (c.val, (w.get c).1.val + 1, true)) =
        !!platFlow w (c.val + 1, (w.get c).1.val, false)
      simp only [platFlow, h2]
      cases platDown (w.map fun y => y.1.val) c.val ((w.get c).1.val + 1) <;> rfl
  loopDir _ := false

/-- With the orientation `Braid.platOrientation`, the strand leaves a crossing at its lower
right end exactly when the strand at the left position above the crossing points down. -/
theorem platOrientation_out_zero (h : platPerm (w.map fun x => x.1.val) = 1)
    (c : Fin w.length) :
    (platOrientation w h).out (c, 0) =
      platDown (w.map fun x => x.1.val) c.val (w.get c).1.val := by
  change (!platFlow w (c.val + 1, (w.get c).1.val + 1, false)) = _
  simp only [platFlow, platDown_succ_get_add_one]
  cases platDown (w.map fun y => y.1.val) c.val (w.get c).1.val <;> rfl

/-- With the orientation `Braid.platOrientation`, the strand leaves a crossing at its upper
right end exactly when the strand at the right position above the crossing points up. -/
theorem platOrientation_out_one (h : platPerm (w.map fun x => x.1.val) = 1)
    (c : Fin w.length) :
    (platOrientation w h).out (c, 1) =
      !platDown (w.map fun x => x.1.val) c.val ((w.get c).1.val + 1) := by
  change (!platFlow w (c.val, (w.get c).1.val + 1, true)) = _
  simp only [platFlow]
  cases platDown (w.map fun y => y.1.val) c.val ((w.get c).1.val + 1) <;> rfl

/-- The orientation `Braid.platOrientation` gives the direction `false` to the components
without crossings. -/
theorem platOrientation_loopDir (h : platPerm (w.map fun x => x.1.val) = 1)
    (i : Fin (platClosure n w).loops) : (platOrientation w h).loopDir i = false :=
  rfl

end Orientation

end Braid
