import Canon.Lemmas.Braid.PlatMoves.Through
import Canon.Lemmas.Braid.PlatMoves.CancelBasic
import Canon.Lemmas.Braid.PlatMoves.CancelClosed
import Canon.Lemmas.Diagram.MoveForms

/-!
# Cancelling a letter against its inverse is a second Reidemeister move of the plat closure

Let `u ++ (i, b) :: (i, !b) :: v` be a braid word on `2n` strands in which a letter is followed by
its inverse. The crossings of the two letters in its plat closure are joined by two arcs that
bound a face with two sides, one strand is on top at both, and pulling the strands straight
through the two crossings gives the plat closure of `u ++ v`: the two plat closures differ by a
second Reidemeister move.

The arcs are compared by walks (`Braid.PlatModel.exits_conj`): a half-edge of the picture of
`u ++ v` becomes a half-edge of the picture of the long word (`Braid.PlatModel.Cancel.shift`),
and the walk of `u ++ v` is followed by the walk of the long word that passes straight through
the two crossings (`Braid.PlatModel.Cancel.through_down`, `Braid.PlatModel.Cancel.through_up`,
`Braid.PlatModel.Cancel.rel_step_shift`). The strands that close up are counted in
`Canon/Lemmas/Braid/PlatMoves/CancelClosed.lean`.

## Main statements

* `Braid.PlatModel.Cancel.straightened_skip`: the arcs after the two crossings are erased.
* `Braid.PlatModel.Cancel.erasesVia`: the plat closure of `u ++ v` is that of the long word with
  the two crossings erased.
* `Braid.platClosure_isOmega2_cancel`: the second Reidemeister move.
-/

namespace Braid

namespace PlatModel

namespace Cancel

variable {n : ℕ} (u v : List (Fin (2 * n - 1) × Bool)) (i : Fin (2 * n - 1)) (b : Bool)

/-- The half-edge of the long word that a half-edge of the short word becomes: the lines below
the place of the two letters move down by two, and the line at that place is cut into its upper
side, which stays, and its lower side, which moves. -/
def shift (a : ℕ) : ℕ × ℕ × Bool → ℕ × ℕ × Bool
  | (l, p, true) => (if l < a then l else l + 2, p, true)
  | (l, p, false) => (if l ≤ a then l else l + 2, p, false)

/-- The ends of the crossings of the short word, as half-edges of the long word. -/
theorem platDart_skip (d : Fin (u ++ v).length × ZMod 4) :
    platDart (u ++ (i, b) :: (i, !b) :: v) (skip u v i b d.1, d.2) =
      shift u.length (platDart (u ++ v) d) := by
  obtain ⟨x, s⟩ := d
  have h4 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by revert s; decide
  have hg := get_skip u v i b x
  have hv := skip_val u v i b x
  rcases h4 with rfl | rfl | rfl | rfl
  · rw [platDart_zero, platDart_zero, hg, hv]
    simp only [shift]
    split_ifs <;> first | rfl | omega
  · rw [platDart_one, platDart_one, hg, hv]
    simp only [shift]
  · rw [platDart_two, platDart_two, hg, hv]
    simp only [shift]
  · rw [platDart_three, platDart_three, hg, hv]
    simp only [shift]
    split_ifs <;> first | rfl | omega

/-- The relation between the half-edges of the short word and of the long word that the two
walks keep: away from the place of the two letters a half-edge corresponds to itself, moved down
by two lines below that place; a half-edge on the line at that place corresponds to the
half-edges at the same position and on the same side of the two lines that it becomes. -/
def Rel (a : ℕ) (y y' : ℕ × ℕ × Bool) : Prop :=
  (y.1 < a ∧ y' = y) ∨ (a < y.1 ∧ y' = (y.1 + 2, y.2)) ∨
    (y.1 = a ∧ y'.2 = y.2 ∧ (y'.1 = a ∨ y'.1 = a + 2))

/-- For every half-edge `z`, the half-edge on the other side of the line from `z` is in the relation
`Rel a` to the half-edge on the other side of the line from `shift a z`. -/
theorem rel_flip_shift (a : ℕ) (z : ℕ × ℕ × Bool) :
    Rel a (platFlip z) (platFlip (shift a z)) := by
  obtain ⟨l, p, s⟩ := z
  rcases lt_trichotomy l a with h | h | h
  · refine Or.inl ⟨h, ?_⟩
    cases s <;> simp [shift, platFlip, h, h.le]
  · subst h
    refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    cases s <;> simp [shift, platFlip]
  · refine Or.inr (Or.inl ⟨h, ?_⟩)
    cases s <;> simp [shift, platFlip, not_lt.2 h.le, not_le.2 h]

/-- No end of the upper crossing is an end of a crossing that does not belong to the list of the two
crossings. -/
theorem isOuterDart_upper (s : ZMod 4) :
    isOuterDart (u ++ (i, b) :: (i, !b) :: v) [upper u v i b, lower u v i b]
      (platDart (u ++ (i, b) :: (i, !b) :: v) (upper u v i b, s)) = false := by
  have h := (isOuterDart_platDart (u ++ (i, b) :: (i, !b) :: v)
    (cs := [upper u v i b, lower u v i b]) (upper u v i b, s)).not
  simpa using h.2 (fun hn => hn (upper_mem u v i b))

/-- No end of the lower crossing is an end of a crossing that does not belong to the list of the two
crossings. -/
theorem isOuterDart_lower (s : ZMod 4) :
    isOuterDart (u ++ (i, b) :: (i, !b) :: v) [upper u v i b, lower u v i b]
      (platDart (u ++ (i, b) :: (i, !b) :: v) (lower u v i b, s)) = false := by
  have h := (isOuterDart_platDart (u ++ (i, b) :: (i, !b) :: v)
    (cs := [upper u v i b, lower u v i b]) (lower u v i b, s)).not
  simpa using h.2 (fun hn => hn (lower_mem u v i b))

/-- Passing down through the two crossings: from the line above them to the line below them, at
the same position, without meeting an end of another crossing. -/
theorem through_down (p : ℕ) :
    (throughStep (u ++ (i, b) :: (i, !b) :: v))^[2] (u.length, p, true) =
        (u.length + 2, p, true) ∧
      ∀ j < 2, isOuterDart (u ++ (i, b) :: (i, !b) :: v) [upper u v i b, lower u v i b]
        ((throughStep (u ++ (i, b) :: (i, !b) :: v))^[j] (u.length, p, true)) = false := by
  obtain ⟨u0, u1, u2, u3⟩ := platDart_upper u v i b
  obtain ⟨l0, l1, l2, l3⟩ := platDart_lower u v i b
  have hlen := length_long u v i b
  have hlen' : (u ++ v).length = u.length + v.length := List.length_append
  by_cases hi : p = i.val
  · subst hi
    have s1 : throughStep (u ++ (i, b) :: (i, !b) :: v) (u.length, i.val, true) =
        (u.length + 1, i.val + 1, true) := by
      rw [← u2, throughStep_platDart]
      change platFlip (platDart _ (upper u v i b, 0)) = _
      rw [u0]; rfl
    have s2 : throughStep (u ++ (i, b) :: (i, !b) :: v) (u.length + 1, i.val + 1, true) =
        (u.length + 2, i.val, true) := by
      rw [← l1, throughStep_platDart]
      change platFlip (platDart _ (lower u v i b, 3)) = _
      rw [l3]; rfl
    refine ⟨by rw [Function.iterate_succ_apply, Function.iterate_one, s1, s2], ?_⟩
    intro j hj
    interval_cases j
    · rw [Function.iterate_zero, id, ← u2]; exact isOuterDart_upper u v i b 2
    · rw [Function.iterate_one, s1, ← l1]; exact isOuterDart_lower u v i b 1
  · by_cases hi' : p = i.val + 1
    · subst hi'
      have s1 : throughStep (u ++ (i, b) :: (i, !b) :: v) (u.length, i.val + 1, true) =
          (u.length + 1, i.val, true) := by
        rw [← u1, throughStep_platDart]
        change platFlip (platDart _ (upper u v i b, 3)) = _
        rw [u3]; rfl
      have s2 : throughStep (u ++ (i, b) :: (i, !b) :: v) (u.length + 1, i.val, true) =
          (u.length + 2, i.val + 1, true) := by
        rw [← l2, throughStep_platDart]
        change platFlip (platDart _ (lower u v i b, 0)) = _
        rw [l0]; rfl
      refine ⟨by rw [Function.iterate_succ_apply, Function.iterate_one, s1, s2], ?_⟩
      intro j hj
      interval_cases j
      · rw [Function.iterate_zero, id, ← u1]; exact isOuterDart_upper u v i b 1
      · rw [Function.iterate_one, s1, ← l2]; exact isOuterDart_lower u v i b 2
    · have t1 : platIsDart (u ++ (i, b) :: (i, !b) :: v) (u.length, p, true) = false := by
        rw [platIsDart_true, touches_upper]; simp [hi, hi']
      have t2 : platIsDart (u ++ (i, b) :: (i, !b) :: v) (u.length + 1, p, true) = false := by
        rw [platIsDart_true, touches_lower]; simp [hi, hi']
      have s1 : throughStep (u ++ (i, b) :: (i, !b) :: v) (u.length, p, true) =
          (u.length + 1, p, true) := by
        rw [throughStep_of_not_isDart _ t1, platStep_true, if_pos (by rw [hlen, hlen']; omega)]
      have s2 : throughStep (u ++ (i, b) :: (i, !b) :: v) (u.length + 1, p, true) =
          (u.length + 2, p, true) := by
        rw [throughStep_of_not_isDart _ t2, platStep_true, if_pos (by rw [hlen, hlen']; omega)]
      refine ⟨by rw [Function.iterate_succ_apply, Function.iterate_one, s1, s2], ?_⟩
      intro j hj
      interval_cases j
      · rw [Function.iterate_zero, id]; exact isOuterDart_of_not_isDart _ t1
      · rw [Function.iterate_one, s1]; exact isOuterDart_of_not_isDart _ t2

/-- Passing up through the two crossings: from the line below them to the line above them, at
the same position, without meeting an end of another crossing. -/
theorem through_up (p : ℕ) :
    (throughStep (u ++ (i, b) :: (i, !b) :: v))^[2] (u.length + 2, p, false) =
        (u.length, p, false) ∧
      ∀ j < 2, isOuterDart (u ++ (i, b) :: (i, !b) :: v) [upper u v i b, lower u v i b]
        ((throughStep (u ++ (i, b) :: (i, !b) :: v))^[j] (u.length + 2, p, false)) = false := by
  obtain ⟨u0, u1, u2, u3⟩ := platDart_upper u v i b
  obtain ⟨l0, l1, l2, l3⟩ := platDart_lower u v i b
  by_cases hi : p = i.val
  · subst hi
    have s1 : throughStep (u ++ (i, b) :: (i, !b) :: v) (u.length + 2, i.val, false) =
        (u.length + 1, i.val + 1, false) := by
      rw [← l3, throughStep_platDart]
      change platFlip (platDart _ (lower u v i b, 1)) = _
      rw [l1]; rfl
    have s2 : throughStep (u ++ (i, b) :: (i, !b) :: v) (u.length + 1, i.val + 1, false) =
        (u.length, i.val, false) := by
      rw [← u0, throughStep_platDart]
      change platFlip (platDart _ (upper u v i b, 2)) = _
      rw [u2]; rfl
    refine ⟨by rw [Function.iterate_succ_apply, Function.iterate_one, s1, s2], ?_⟩
    intro j hj
    interval_cases j
    · rw [Function.iterate_zero, id, ← l3]; exact isOuterDart_lower u v i b 3
    · rw [Function.iterate_one, s1, ← u0]; exact isOuterDart_upper u v i b 0
  · by_cases hi' : p = i.val + 1
    · subst hi'
      have s1 : throughStep (u ++ (i, b) :: (i, !b) :: v) (u.length + 2, i.val + 1, false) =
          (u.length + 1, i.val, false) := by
        rw [← l0, throughStep_platDart]
        change platFlip (platDart _ (lower u v i b, 2)) = _
        rw [l2]; rfl
      have s2 : throughStep (u ++ (i, b) :: (i, !b) :: v) (u.length + 1, i.val, false) =
          (u.length, i.val + 1, false) := by
        rw [← u3, throughStep_platDart]
        change platFlip (platDart _ (upper u v i b, 1)) = _
        rw [u1]; rfl
      refine ⟨by rw [Function.iterate_succ_apply, Function.iterate_one, s1, s2], ?_⟩
      intro j hj
      interval_cases j
      · rw [Function.iterate_zero, id, ← l0]; exact isOuterDart_lower u v i b 0
      · rw [Function.iterate_one, s1, ← u3]; exact isOuterDart_upper u v i b 3
    · have t1 : platIsDart (u ++ (i, b) :: (i, !b) :: v) (u.length + 2, p, false) = false := by
        rw [platIsDart_false, show u.length + 2 - 1 = u.length + 1 by omega, touches_lower]
        simp [hi, hi']
      have t2 : platIsDart (u ++ (i, b) :: (i, !b) :: v) (u.length + 1, p, false) = false := by
        rw [platIsDart_false, Nat.add_sub_cancel, touches_upper]; simp [hi, hi']
      have s1 : throughStep (u ++ (i, b) :: (i, !b) :: v) (u.length + 2, p, false) =
          (u.length + 1, p, false) := by
        rw [throughStep_of_not_isDart _ t1, platStep_false, if_pos (by omega)]; rfl
      have s2 : throughStep (u ++ (i, b) :: (i, !b) :: v) (u.length + 1, p, false) =
          (u.length, p, false) := by
        rw [throughStep_of_not_isDart _ t2, platStep_false, if_pos (by omega)]; rfl
      refine ⟨by rw [Function.iterate_succ_apply, Function.iterate_one, s1, s2], ?_⟩
      intro j hj
      interval_cases j
      · rw [Function.iterate_zero, id]; exact isOuterDart_of_not_isDart _ t1
      · rw [Function.iterate_one, s1]; exact isOuterDart_of_not_isDart _ t2

/-- From a half-edge of the long word related to the half-edge `y` of the short word, the walk
that passes through the two crossings arrives at the half-edge that `y` becomes, without meeting
an end of another crossing before. -/
theorem rel_through {y y' : ℕ × ℕ × Bool} (hR : Rel u.length y y') :
    ∃ m, (∀ j < m, isOuterDart (u ++ (i, b) :: (i, !b) :: v) [upper u v i b, lower u v i b]
        ((throughStep (u ++ (i, b) :: (i, !b) :: v))^[j] y') = false) ∧
      (throughStep (u ++ (i, b) :: (i, !b) :: v))^[m] y' = shift u.length y := by
  obtain ⟨l, p, s⟩ := y
  rcases hR with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, h2, h3⟩
  · have h : l < u.length := h
    refine ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
    cases s <;> simp [shift, h, h.le]
  · have h : u.length < l := h
    refine ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
    cases s <;> simp [shift, not_lt.2 h.le, not_le.2 h]
  · obtain ⟨l', p', s'⟩ := y'
    have h : l = u.length := h
    have h2 : (p', s') = (p, s) := h2
    have h3 : l' = u.length ∨ l' = u.length + 2 := h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    subst h
    cases s'
    · rcases h3 with rfl | rfl
      · exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _), by simp [shift]⟩
      · exact ⟨2, (through_up u v i b p').2, by rw [(through_up u v i b p').1]; simp [shift]⟩
    · rcases h3 with rfl | rfl
      · exact ⟨2, (through_down u v i b p').2, by
          rw [(through_down u v i b p').1]; simp [shift]⟩
      · exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _), by simp [shift]⟩

/-- A half-edge of the short word is an end of a crossing exactly if the half-edge of the long
word that it becomes is one. -/
theorem isDart_shift (y : ℕ × ℕ × Bool) :
    platIsDart (u ++ (i, b) :: (i, !b) :: v) (shift u.length y) = platIsDart (u ++ v) y := by
  obtain ⟨l, p, s⟩ := y
  cases s
  · simp only [shift]
    split_ifs with h
    · rw [platIsDart_false, platIsDart_false]
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · rfl
      · rw [touches_lt u v i b (by omega)]
    · rw [platIsDart_false, platIsDart_false]
      have e : l + 2 - 1 = (l - 1) + 2 := by omega
      rw [e, touches_ge u v i b (by omega)]
      have h1 : (l + 2 != 0) = true := by simp
      have h2 : (l != 0) = true := by simp; omega
      rw [h1, h2]
  · simp only [shift]
    split_ifs with h
    · rw [platIsDart_true, platIsDart_true, touches_lt u v i b h]
    · rw [platIsDart_true, platIsDart_true, touches_ge u v i b (by omega)]

/-- One step of the walk of the short word corresponds to one step of the walk of the long
word. -/
theorem rel_step_shift (y : ℕ × ℕ × Bool) :
    Rel u.length (platStep (u ++ v) y)
      (platStep (u ++ (i, b) :: (i, !b) :: v) (shift u.length y)) := by
  have hlen := length_long u v i b
  have hlen' : (u ++ v).length = u.length + v.length := List.length_append
  obtain ⟨l, p, s⟩ := y
  cases s
  · simp only [shift]
    split_ifs with h
    · rw [platStep_false, platStep_false]
      split_ifs with h0
      · exact Or.inl ⟨by change l - 1 < u.length; omega, rfl⟩
      · have : l = 0 := by omega
        subst this
        rcases Nat.eq_zero_or_pos u.length with ha | ha
        · exact Or.inr (Or.inr ⟨ha.symm, rfl, Or.inl ha.symm⟩)
        · exact Or.inl ⟨ha, rfl⟩
    · rw [platStep_false, platStep_false, if_pos (by omega), if_pos (by omega)]
      rcases Nat.lt_or_ge u.length (l - 1) with h1 | h1
      · refine Or.inr (Or.inl ⟨h1, ?_⟩)
        change (l + 2 - 1, p, false) = (l - 1 + 2, p, false)
        congr 1; omega
      · refine Or.inr (Or.inr ⟨by change l - 1 = u.length; omega, rfl, Or.inr ?_⟩)
        change l + 2 - 1 = u.length + 2
        omega
  · simp only [shift]
    split_ifs with h
    · rw [platStep_true, platStep_true, if_pos (by omega), if_pos (by omega)]
      rcases Nat.lt_or_ge (l + 1) u.length with h1 | h1
      · exact Or.inl ⟨h1, rfl⟩
      · exact Or.inr (Or.inr ⟨by change l + 1 = u.length; omega, rfl, Or.inl (by
          change l + 1 = u.length; omega)⟩)
    · rw [platStep_true, platStep_true]
      by_cases h1 : l < (u ++ v).length
      · rw [if_pos h1, if_pos (by omega)]
        exact Or.inr (Or.inl ⟨by change u.length < l + 1; omega, rfl⟩)
      · rw [if_neg h1, if_neg (by omega)]
        rcases Nat.lt_or_ge u.length l with h2 | h2
        · exact Or.inr (Or.inl ⟨h2, rfl⟩)
        · exact Or.inr (Or.inr ⟨by change l = u.length; omega, rfl, Or.inr (by
            change l + 2 = u.length + 2; omega)⟩)

/-- The crossing of the long word that a crossing of the short word becomes is neither the upper nor
the lower crossing. -/
theorem skip_not_mem (x : Fin (u ++ v).length) :
    skip u v i b x ∉ [upper u v i b, lower u v i b] := by
  intro h
  have hv := skip_val u v i b x
  rcases List.mem_cons.1 h with h | h
  · have := congrArg Fin.val h
    rw [hv, upper_val] at this
    split_ifs at this <;> omega
  · have h := List.mem_singleton.1 h
    have := congrArg Fin.val h
    rw [hv, lower_val] at this
    split_ifs at this <;> omega

/-- The list of the upper crossing and the lower crossing has no repeated entry. -/
theorem nodup_pair : [upper u v i b, lower u v i b].Nodup := by
  refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_singleton _⟩
  have := congrArg Fin.val (List.mem_singleton.1 h)
  rw [upper_val, lower_val] at this
  omega

/-- **The arcs after the two crossings are erased.** In the plat closure of the long word, with
the strands pulled straight through the crossings of the two letters, the arcs are those of the
plat closure of the short word. -/
theorem straightened_skip (d : Fin (u ++ v).length × ZMod 4) :
    (platClosure n (u ++ (i, b) :: (i, !b) :: v)).straightened
        [upper u v i b, lower u v i b] (skip u v i b d.1, d.2) =
      (skip u v i b ((platClosure n (u ++ v)).edge d).1, ((platClosure n (u ++ v)).edge d).2) := by
  refine Diagram.PD.straightened_eq_of_exits (nodup_pair u v i b) (skip_not_mem u v i b d.1) ?_
  exact exits_conj (w := u ++ v) (W := u ++ (i, b) :: (i, !b) :: v)
    [upper u v i b, lower u v i b] (fun d => (skip u v i b d.1, d.2))
    (fun d => skip_not_mem u v i b d.1) (Rel u.length)
    (fun d => by rw [platDart_skip]; exact rel_flip_shift _ _)
    (fun y y' hR _ => by
      obtain ⟨m, h1, h2⟩ := rel_through u v i b hR
      refine ⟨m, h1, fun d hd => ?_⟩
      rw [platDart_skip, hd, h2])
    (fun y y' hR hy => by
      obtain ⟨m, h1, h2⟩ := rel_through u v i b hR
      refine ⟨m + 1, fun j hj => ?_, ?_⟩
      · rcases Nat.lt_or_ge j m with hjm | hjm
        · exact h1 j hjm
        · have : j = m := by omega
          subst this
          rw [h2]
          exact isOuterDart_of_not_isDart _ (by rw [isDart_shift]; exact hy)
      · rw [Function.iterate_succ_apply', h2,
          throughStep_of_not_isDart _ (by rw [isDart_shift]; exact hy)]
        exact rel_step_shift u v i b y)
    d

/-- Different crossings of the short word become different crossings of the long word. -/
theorem skip_injective : Function.Injective (skip u v i b) := by
  intro x y h
  have := congrArg Fin.val h
  rw [skip_val, skip_val] at this
  apply Fin.ext
  split_ifs at this <;> omega

/-- A crossing of the long word is the upper or the lower crossing exactly when no crossing of the
short word becomes it. -/
theorem mem_pair_iff (c : Fin (u ++ (i, b) :: (i, !b) :: v).length) :
    c ∈ [upper u v i b, lower u v i b] ↔ ∀ x, skip u v i b x ≠ c := by
  constructor
  · intro hc x hx
    exact skip_not_mem u v i b x (hx ▸ hc)
  · intro h
    by_contra hc
    have hlen := length_long u v i b
    have hlen' : (u ++ v).length = u.length + v.length := List.length_append
    have h1 : c.val ≠ u.length := fun e => hc (by
      have : c = upper u v i b := Fin.ext e
      rw [this]; exact upper_mem u v i b)
    have h2 : c.val ≠ u.length + 1 := fun e => hc (by
      have : c = lower u v i b := Fin.ext e
      rw [this]; exact lower_mem u v i b)
    have hc' := c.isLt
    rcases Nat.lt_or_ge c.val u.length with h3 | h3
    · refine h ⟨c.val, by omega⟩ (Fin.ext ?_)
      rw [skip_val, if_pos h3]
    · refine h ⟨c.val - 2, by omega⟩ (Fin.ext ?_)
      rw [skip_val, if_neg (by dsimp only; omega)]
      dsimp only
      omega

/-- At every end of a crossing of a plat closure, the strand through the ends `1` and `3` is
the overcrossing exactly when the letter is a generator. -/
theorem isOver_eq (w : List (Fin (2 * n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    (platClosure n w).isOver d = (decide (d.2 = 1 ∨ d.2 = 3) == (w.get d.1).2) := rfl

/-- The plat closure of the short word is the plat closure of the long word with the crossings
of the two letters erased. -/
theorem erasesVia :
    (platClosure n (u ++ (i, b) :: (i, !b) :: v)).ErasesVia [upper u v i b, lower u v i b]
      (platClosure n (u ++ v)) (skip u v i b) (fun _ => 0) := by
  refine ⟨?_, skip_injective u v i b, mem_pair_iff u v i b, ?_, ?_⟩
  · rw [platClosure_loops_cancel u v i b]
    exact congrArg (_ + ·) (platClosure_closedStrands_cancel u v i b _ _).symm
  · intro x s
    rw [add_zero, add_zero]
    exact straightened_skip u v i b (x, s)
  · intro (x : Fin (u ++ v).length) s
    rw [add_zero]
    have h1 := isOver_eq (u ++ (i, b) :: (i, !b) :: v) (skip u v i b x, s)
    have h2 := isOver_eq (u ++ v) (x, s)
    dsimp only at h1 h2
    rw [get_skip] at h1
    exact h1.trans h2.symm

end Cancel

end PlatModel

open PlatModel Cancel in
/-- **Cancelling a letter against its inverse.** Removing a letter followed by its inverse from
a braid word, at any place of the word, changes the plat closure by a second Reidemeister move:
the two crossings are joined by two arcs that bound a face with two sides, the same strand is on
top at both, and erasing them gives the plat closure of the shorter word. -/
theorem platClosure_isOmega2_cancel {n : ℕ} (u v : List (Fin (2 * n - 1) × Bool))
    (i : Fin (2 * n - 1)) (b : Bool) :
    (platClosure n (u ++ v)).IsOmega2 (platClosure n (u ++ (i, b) :: (i, !b) :: v)) := by
  refine ⟨Or.inl ⟨(upper u v i b, 3), (lower u v i b, 1), ?_, ?_, ?_, ?_,
    skip u v i b, fun _ => 0, erasesVia u v i b⟩, Diagram.PD.sameGenus _ _⟩
  · intro h
    have := congrArg Fin.val h
    change u.length = u.length + 1 at this
    omega
  · exact edge_upper_zero u v i b
  · exact edge_lower_two u v i b
  · have h1 := isOver_eq (u ++ (i, b) :: (i, !b) :: v) (upper u v i b, 3)
    have h2 := isOver_eq (u ++ (i, b) :: (i, !b) :: v) (lower u v i b, 1)
    dsimp only at h1 h2
    rw [get_upper] at h1
    rw [get_lower] at h2
    intro h
    have h3 := h1.symm.trans (h.trans h2)
    have key : ∀ t : Bool, (decide ((3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 3) == t) ≠
        (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == !t) := by decide
    exact key b h3

end Braid
