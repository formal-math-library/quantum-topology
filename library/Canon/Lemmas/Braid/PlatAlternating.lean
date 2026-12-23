import Canon.Diagram.Alternating
import Canon.Lemmas.Braid.PlatOrientation

/-!
# Plat closures that are alternating diagrams

If the sign of every letter of a braid word is fixed by the parity of its index, the letters of
even index having one sign and the letters of odd index the other, the plat closure of the word
is an alternating diagram (`Braid.isAlternating_platClosure_of_signs`,
`Braid.isAlternating_platClosure`).

The proof follows the walks that define the arcs of the plat closure
(`Braid.PlatModel.reach_edge`). A half-edge is given the mark `Braid.platTurn`: whether it lies
below its line at an even position or above its line at an odd position. The mark is kept along
vertical segments, caps and cups (`Braid.platTurn_platStep`), it changes from a half-edge to the
half-edge on the other side of its line, and at an end of a crossing it tells whether the end is
on the over strand (`Braid.isOver_platClosure_eq_platTurn`).
-/

namespace Braid

/-- The mark of a half-edge: whether it lies below its line at an even position, or above its
line at an odd position. -/
def platTurn (x : ℕ × ℕ × Bool) : Bool :=
  decide (x.2.1 % 2 = 0) == x.2.2

/-- The two half-edges at a point have different marks. -/
theorem platTurn_platFlip (x : ℕ × ℕ × Bool) :
    platTurn (PlatModel.platFlip x) = !platTurn x := by
  obtain ⟨l, p, s⟩ := x
  change (decide (p % 2 = 0) == !s) = !(decide (p % 2 = 0) == s)
  cases s <;> cases decide (p % 2 = 0) <;> rfl

variable {n : ℕ} (w : List (Fin (2 * n - 1) × Bool))

/-- A step of the walk along a strand keeps the mark: a vertical segment keeps the position and
the side, a cap or a cup changes both. -/
theorem platTurn_platStep (x : ℕ × ℕ × Bool) :
    platTurn (PlatModel.platStep w x) = platTurn x := by
  obtain ⟨l, p, s⟩ := x
  cases s
  · rw [PlatModel.platStep_false]
    split_ifs with hl
    · rfl
    · change (decide (PlatModel.platMate p % 2 = 0) == true) = (decide (p % 2 = 0) == false)
      rw [decide_platMate_mod_two]
      cases decide (p % 2 = 0) <;> rfl
  · rw [PlatModel.platStep_true]
    split_ifs with hl
    · rfl
    · change (decide (PlatModel.platMate p % 2 = 0) == false) = (decide (p % 2 = 0) == true)
      rw [decide_platMate_mod_two]
      cases decide (p % 2 = 0) <;> rfl

/-- The mark at the end of a crossing where a walk stops is the mark at its start. -/
theorem platTurn_eq_of_reach {x y : ℕ × ℕ × Bool} (h : PlatModel.Reach w x y) :
    platTurn x = platTurn y :=
  h.induction (motive := fun z => platTurn z = platTurn y) rfl
    fun z _ _ ih => (platTurn_platStep w z).symm.trans ih

/-- If the letters of even index have the sign `!b` and the letters of odd index the sign `b`,
an end of a crossing of the plat closure lies on the over strand exactly when its mark is
`b`. -/
theorem isOver_platClosure_eq_platTurn (b : Bool)
    (hw : ∀ a ∈ w, a.2 = (decide (a.1.val % 2 = 0) != b)) (d : Fin w.length × ZMod 4) :
    (platClosure n w).isOver d = (platTurn (platDart w d) == b) := by
  obtain ⟨c, k⟩ := d
  have hc : (w.get c).2 = (decide ((w.get c).1.val % 2 = 0) != b) := hw _ (List.get_mem w c)
  have hodd : decide (((w.get c).1.val + 1) % 2 = 0) = !decide ((w.get c).1.val % 2 = 0) := by
    rcases Nat.mod_two_eq_zero_or_one (w.get c).1.val with h | h
    · have h' : ¬ ((w.get c).1.val + 1) % 2 = 0 := by omega
      rw [decide_eq_true h, decide_eq_false h']
      rfl
    · have h' : ((w.get c).1.val + 1) % 2 = 0 := by omega
      have h'' : ¬ (w.get c).1.val % 2 = 0 := by omega
      rw [decide_eq_true h', decide_eq_false h'']
      rfl
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide
  rcases hk with rfl | rfl | rfl | rfl
  · change (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == (w.get c).2) =
      ((decide (((w.get c).1.val + 1) % 2 = 0) == false) == b)
    rw [hc, hodd]
    cases decide ((w.get c).1.val % 2 = 0) <;> cases b <;> rfl
  · change (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == (w.get c).2) =
      ((decide (((w.get c).1.val + 1) % 2 = 0) == true) == b)
    rw [hc, hodd]
    cases decide ((w.get c).1.val % 2 = 0) <;> cases b <;> rfl
  · change (decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) == (w.get c).2) =
      ((decide ((w.get c).1.val % 2 = 0) == true) == b)
    rw [hc]
    cases decide ((w.get c).1.val % 2 = 0) <;> cases b <;> rfl
  · change (decide ((3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 3) == (w.get c).2) =
      ((decide ((w.get c).1.val % 2 = 0) == false) == b)
    rw [hc]
    cases decide ((w.get c).1.val % 2 = 0) <;> cases b <;> rfl

/-- A plat closure whose signs follow the parity of the indices is alternating, whichever of
the two signs the letters of even index have: if the letters of even index have the sign `!b`
and the letters of odd index the sign `b`, the strands of the plat closure pass alternately over
and under. -/
theorem isAlternating_platClosure_of_signs (b : Bool)
    (hw : ∀ a ∈ w, a.2 = (decide (a.1.val % 2 = 0) != b)) :
    (platClosure n w).IsAlternating := by
  intro d
  have h1 := isOver_platClosure_eq_platTurn w b hw ((platClosure n w).edge d)
  have h2 := isOver_platClosure_eq_platTurn w b hw d
  rw [← platTurn_eq_of_reach w (PlatModel.reach_edge w d), platTurn_platFlip] at h1
  refine h1.trans ?_
  rw [h2]
  cases platTurn (platDart w d) <;> cases b <;> rfl

/-- **A plat closure whose signs follow the parity of the indices is alternating.** If the sign
of every letter of a braid word tells whether its index is even, the strands of the plat closure
of the word pass alternately over and under. -/
theorem isAlternating_platClosure (hw : ∀ a ∈ w, a.2 = decide (a.1.val % 2 = 0)) :
    (platClosure n w).IsAlternating :=
  isAlternating_platClosure_of_signs w false fun a ha => (hw a ha).trans (Bool.bne_false _).symm

end Braid
