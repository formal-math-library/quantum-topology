import Canon.Lemmas.Braid.PlatMoves.CancelWalks
import Canon.Lemmas.Braid.PlatMoves.CancelLoops
import Canon.Lemmas.Diagram.StraightenedPath

/-!
# Cancelling a letter and its inverse in a plat closure: the strands that close up

Let `u ++ (i, b) :: (i, !b) :: v` be a braid word on `2n` strands in which a letter is followed by
its inverse. When the two crossings of these letters are erased from the plat closure of the
word, and the strands are pulled straight through them, some strands may close up into circles
without crossings. This file counts them: there are as many as pairs of positions `2k`, `2k + 1`
that the letter `i` crosses and that no letter of `u ++ v` crosses.

## Main statements

* `Diagram.PD.closedStrands_pair_of_bigon`: the strands that close up when two crossings joined
  by two arcs are erased, in terms of the other arcs at the two crossings.
* `Braid.PlatModel.Reach.position`: a walk that starts upwards in a position runs upwards in
  this position and downwards in the position of its partner.
* `Braid.platClosure_closedStrands_cancel`: the number of strands that close up is
  `Braid.platFreedPairs (u ++ v) i`.
-/

namespace Diagram

namespace PD

/-- **Closed strands at a face with two sides.** Let `c` and `c'` be different crossings of a
diagram such that the arc at the end `0` of `c` ends at the end `1` of `c'` and the arc at the
end `2` of `c'` ends at the end `3` of `c`, and such that the arc at the end `1` of `c` does not
end at the end `3` of `c'`. When the strands are pulled straight through the two crossings, one
strand closes up if the arc at the end `3` of `c'` ends at the end `2` of `c`; and one more closes
up if the arc at the end `1` of `c` ends at the end `0` of `c'`, or if it ends at the end `2` of
`c` while the arc at the end `3` of `c'` ends at the end `0` of `c'`. -/
theorem closedStrands_pair_of_bigon (D : PD) {c c' : D.Crossing} (hne : c ≠ c')
    (e01 : D.edge (c, 0) = (c', 1)) (e23 : D.edge (c', 2) = (c, 3))
    (h13 : D.edge (c, 1) ≠ (c', 3)) {P Q : Prop} [Decidable P] [Decidable Q]
    (hP : D.edge (c', 3) = (c, 2) ↔ P)
    (hQ : D.edge (c, 1) = (c', 0) ∨ (D.edge (c, 1) = (c, 2) ∧ D.edge (c', 3) = (c', 0)) ↔ Q) :
    D.closedStrands [c, c'] = (if P then 1 else 0) + (if Q then 1 else 0) := by
  have four : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have e10 : D.edge (c', 1) = (c, 0) := by rw [← e01, D.edge_edge]
  have e32 : D.edge (c, 3) = (c', 2) := by rw [← e23, D.edge_edge]
  have hnd : [c'].Nodup := List.nodup_singleton _
  have hc : c ∉ [c'] := fun h => hne (List.mem_singleton.1 h)
  have hc' : c' ∈ [c'] := List.mem_singleton_self _
  -- the arcs at the two free ends that may come back to the lower crossing
  have hE3 : (D.edge (c', 3)).1 = c' → D.edge (c', 3) = (c', 0) := by
    intro h
    rcases hx : D.edge (c', 3) with ⟨x, k⟩
    rw [hx] at h
    change x = c' at h
    subst h
    rcases four k with rfl | rfl | rfl | rfl
    · rfl
    · have := congrArg D.edge hx
      rw [D.edge_edge, e10] at this
      exact absurd (congrArg Prod.fst this) (Ne.symm hne)
    · have := congrArg D.edge hx
      rw [D.edge_edge, e23] at this
      exact absurd (congrArg Prod.fst this) (Ne.symm hne)
    · exact absurd hx (D.edge_ne _)
  have hE1 : (D.edge (c, 1)).1 = c' → D.edge (c, 1) = (c', 0) := by
    intro h
    rcases hx : D.edge (c, 1) with ⟨x, k⟩
    rw [hx] at h
    change x = c' at h
    subst h
    rcases four k with rfl | rfl | rfl | rfl
    · rfl
    · have := congrArg D.edge hx
      rw [D.edge_edge, e10] at this
      exact absurd this (dart_ne_of_snd_ne (by decide))
    · have := congrArg D.edge hx
      rw [D.edge_edge, e23] at this
      exact absurd this (dart_ne_of_snd_ne (by decide))
    · exact absurd hx h13
  -- the straightened arcs at the ends `0` and `1` of the upper crossing
  have gA1 : (D.edge (c', 3)).1 ≠ c' → D.straightened [c'] (c, 0) = D.edge (c', 3) := by
    intro h
    refine straightened_eq_of_exits hnd hc ?_
    rw [e01]
    exact Exits.step hc' (Exits.done fun h' => h (List.mem_singleton.1 h'))
  have gA2 : D.edge (c', 3) = (c', 0) → D.straightened [c'] (c, 0) = (c, 3) := by
    intro h
    refine straightened_eq_of_exits hnd hc ?_
    rw [e01]
    refine Exits.step hc' ?_
    change D.Exits [c'] (D.edge (c', 3)) _
    rw [h]
    refine Exits.step hc' ?_
    change D.Exits [c'] (D.edge (c', 2)) _
    rw [e23]
    exact Exits.done hc
  have gB1 : (D.edge (c, 1)).1 ≠ c' → D.straightened [c'] (c, 1) = D.edge (c, 1) := fun h =>
    straightened_eq_of_exits hnd hc (Exits.done fun h' => h (List.mem_singleton.1 h'))
  have gB2 : D.edge (c, 1) = (c', 0) → D.straightened [c'] (c, 1) = (c, 3) := by
    intro h
    refine straightened_eq_of_exits hnd hc ?_
    rw [h]
    refine Exits.step hc' ?_
    change D.Exits [c'] (D.edge (c', 2)) _
    rw [e23]
    exact Exits.done hc
  -- no strand closes up when the lower crossing alone is erased
  have q1 : ¬ D.edge (c', 0) = (c', 2) := by
    intro h
    have := congrArg D.edge h
    rw [D.edge_edge, e23] at this
    exact hne (congrArg Prod.fst this).symm
  have q2 : ¬ detach D.edge (c', 0) (c', 2) (c', 1) = (c', 3) := by
    intro h
    rcases (detach_closes_iff D.edge_edge D.edge_ne c').1 h with h | ⟨h, _⟩ | ⟨h, _⟩ <;>
    exact hne (congrArg Prod.fst (e10.symm.trans h))
  refine closedStrands_pair D c c' (closedStrands_singleton_eq_zero D c' q1 q2) (Iff.trans ?_ hP)
    (Iff.trans ?_ hQ)
  · constructor
    · intro h
      by_cases h3 : (D.edge (c', 3)).1 = c'
      · rw [gA2 (hE3 h3)] at h
        exact absurd h (dart_ne_of_snd_ne (by decide))
      · rw [gA1 h3] at h
        exact h
    · intro h
      rw [gA1 (by rw [h]; exact hne)]
      exact h
  · refine (detach_closes_iff (D.straightened_involutive [c']) (D.straightened_ne [c']) c).trans
      ?_
    constructor
    · rintro (h | ⟨h, _⟩ | ⟨h, h'⟩)
      · by_cases h1 : (D.edge (c, 1)).1 = c'
        · exact Or.inl (hE1 h1)
        · rw [gB1 h1] at h
          have := congrArg D.edge h
          rw [D.edge_edge, e32] at this
          exact absurd this (dart_ne_of_snd_ne (by decide))
      · by_cases h1 : (D.edge (c, 1)).1 = c'
        · rw [gB2 (hE1 h1)] at h
          exact absurd h (dart_ne_of_snd_ne (by decide))
        · rw [gB1 h1] at h
          have := congrArg D.edge h
          rw [D.edge_edge, e01] at this
          exact absurd (congrArg Prod.fst this) hne
      · refine Or.inr ⟨?_, ?_⟩
        · by_cases h1 : (D.edge (c, 1)).1 = c'
          · rw [gB2 (hE1 h1)] at h
            exact absurd h (dart_ne_of_snd_ne (by decide))
          · rw [gB1 h1] at h
            exact h
        · by_cases h3 : (D.edge (c', 3)).1 = c'
          · exact hE3 h3
          · rw [gA1 h3] at h'
            have := congrArg D.edge h'
            rw [D.edge_edge, e32] at this
            exact absurd this (dart_ne_of_snd_ne (by decide))
    · rintro (h | ⟨h, h'⟩)
      · exact Or.inl (gB2 h)
      · refine Or.inr (Or.inr ⟨?_, gA2 h'⟩)
        rw [gB1 (by rw [h]; exact hne)]
        exact h

end PD

end Diagram

namespace Braid

open Diagram

namespace PlatModel

/-- A walk that starts upwards in the position `p` is, at each of its half-edges, either in the
position `p` and directed upwards, or in the position of the partner of `p` and directed
downwards. -/
theorem Reach.position {n : ℕ} {w : List (Fin (2 * n - 1) × Bool)} {l p : ℕ}
    {y : ℕ × ℕ × Bool} (h : Reach w (l, p, false) y) :
    (y.2.2 = false ∧ y.2.1 = p) ∨ (y.2.2 = true ∧ y.2.1 = platMate p) := by
  have key : ∀ z : ℕ × ℕ × Bool,
      ((z.2.2 = false ∧ z.2.1 = p) ∨ (z.2.2 = true ∧ z.2.1 = platMate p)) →
        ((platStep w z).2.2 = false ∧ (platStep w z).2.1 = p) ∨
          ((platStep w z).2.2 = true ∧ (platStep w z).2.1 = platMate p) := by
    rintro ⟨l', p', s⟩ (⟨hs, hp⟩ | ⟨hs, hp⟩)
    · simp only at hs hp
      subst hs hp
      rw [platStep_false]
      split_ifs
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · simp only at hs hp
      subst hs hp
      rw [platStep_true]
      split_ifs
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, platMate_platMate p⟩
  exact h.induction
    (motive := fun z => ((z.2.2 = false ∧ z.2.1 = p) ∨ (z.2.2 = true ∧ z.2.1 = platMate p)) →
      ((y.2.2 = false ∧ y.2.1 = p) ∨ (y.2.2 = true ∧ y.2.1 = platMate p)))
    (fun hy => hy) (fun z _ _ ih hz => ih (key z hz)) (Or.inl ⟨rfl, rfl⟩)

namespace Cancel

variable {n : ℕ} (u v : List (Fin (2 * n - 1) × Bool)) (i : Fin (2 * n - 1)) (b : Bool)

/-- The upper crossing and the lower crossing are different crossings of the long word. -/
theorem upper_ne_lower : upper u v i b ≠ lower u v i b := fun h =>
  absurd (congrArg Fin.val h) (by rw [upper_val, lower_val]; omega)

/-- The arc at the upper right end of the upper crossing does not end at the lower left end of
the lower crossing: it arrives from above in the position of the partner of `i + 1`, or from
below in the position `i + 1`. -/
theorem edge_upper_one_ne_lower_three :
    (platClosure n (u ++ (i, b) :: (i, !b) :: v)).edge (upper u v i b, 1) ≠
      (lower u v i b, 3) := by
  intro h
  have hr : Reach (u ++ (i, b) :: (i, !b) :: v)
      (platFlip (platDart (u ++ (i, b) :: (i, !b) :: v) (upper u v i b, 1)))
      (platDart (u ++ (i, b) :: (i, !b) :: v) (lower u v i b, 3)) :=
    (congrArg (fun d => Reach (u ++ (i, b) :: (i, !b) :: v)
      (platFlip (platDart (u ++ (i, b) :: (i, !b) :: v) (upper u v i b, 1)))
      (platDart (u ++ (i, b) :: (i, !b) :: v) d)) h).mp
      (reach_edge (u ++ (i, b) :: (i, !b) :: v) (upper u v i b, 1))
  rw [(platDart_upper u v i b).2.1, (platDart_lower u v i b).2.2.2] at hr
  rcases Reach.position (l := u.length) (p := i.val + 1) hr with ⟨-, h'⟩ | ⟨h', -⟩
  · exact absurd h' (by simp)
  · exact Bool.noConfusion h'

end Cancel

end PlatModel

open PlatModel Cancel in
/-- **The strands that close up when a letter and its inverse are cancelled.** When the two
crossings of a letter `i` and of its inverse next to it are erased from the plat closure of a
braid word, the number of strands that close up is the number of pairs of positions that the
letter `i` crosses and that no other letter of the word crosses. -/
theorem platClosure_closedStrands_cancel {n : ℕ} (u v : List (Fin (2 * n - 1) × Bool))
    (i : Fin (2 * n - 1)) (b : Bool)
    (hu : u.length < (u ++ (i, b) :: (i, !b) :: v).length)
    (hl : u.length + 1 < (u ++ (i, b) :: (i, !b) :: v).length) :
    (platClosure n (u ++ (i, b) :: (i, !b) :: v)).closedStrands
        [⟨u.length, hu⟩, ⟨u.length + 1, hl⟩] = platFreedPairs (u ++ v) i := by
  have e := PD.closedStrands_pair_of_bigon (platClosure n (u ++ (i, b) :: (i, !b) :: v))
    (c := upper u v i b) (c' := lower u v i b) (upper_ne_lower u v i b)
    (edge_upper_zero u v i b) (edge_lower_two u v i b) (edge_upper_one_ne_lower_three u v i b)
    (edge_lower_three_eq_upper_two_iff u v i b)
    (or_congr (edge_upper_one_eq_lower_zero_iff u v i b)
      (and_congr (edge_upper_one_eq_upper_two_iff u v i b)
        (edge_lower_three_eq_lower_zero_iff u v i b)))
  refine e.trans ?_
  unfold platFreedPairs
  rcases Nat.mod_two_eq_zero_or_one i.val with h | h
  · simp [h, List.all_append]
  · simp [h, List.all_append]

end Braid
