import Canon.Lemmas.Braid.PlatStrand
import Canon.Lemmas.Braid.StrandFlow
import Canon.Lemmas.Diagram.Raw.Flows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The plat closure of a braid word is planar

The arcs that the definition of the plat closure `Braid.platClosure n w` of a word `w` on `2n`
strands finds by following the strands pair the ends of the crossings and can be drawn in the
plane, for every word.

All declarations of this file are in the namespace `Braid.PlatModel`, and are about the rule
`platStrand` as it is stated in `Canon/Lemmas/Braid/PlatStrand.lean`; the theorem
`Braid.platStrand_eq_model` of `Canon/Braid/Plat.lean` says that the rule of the definition is
that one.

The picture of the plat closure is cut by the horizontal lines `0, …, w.length`, one above each
letter and one below the word; its half-edges are the germs of strands at the points where the
strands meet the lines (`platPoints`).  The arcs follow the strands through vertical segments,
caps and cups (`platDart_arc`).

Planarity is proved in the form of flows, which mentions the arcs only: an integer flow on the
arcs is carried along the strands to every half-edge (`platFlow`); on each line, the total flow
that crosses the line downwards to the left of a point (`platFlowLeft`) is the same for all
points of one region of the picture, so that it gives a potential of the flow on the faces of the
code (`platPotential`).  The criterion `Diagram.faceCount_eq_of_flows` then gives the count of
faces.

## Main statements

* `platStrand_pairs`: following the strands pairs the ends of the crossings, for every word.
* `exists_potential_of_platStrand`, `faceCount_of_platStrand`: every flow on a pairing of the
  ends of the crossings that `platStrand` describes has a potential, so that the pairing
  satisfies Euler's formula for the sphere.
* `faceCount_three_sub`: the arcs that join the ends `0` and `3`, and the ends `1` and `2`, of
  every crossing satisfy Euler's formula for the sphere.

These are the two facts from which `Canon/Braid/Plat.lean` obtains that the arcs of the plat
closure are the arcs of a diagram in the plane.
-/

namespace Braid.PlatModel

/-! ### The half-edges -/

theorem platMate_platMate (p : ℕ) : platMate (platMate p) = p := by
  unfold platMate
  split_ifs <;> omega

theorem platMate_ne (p : ℕ) : platMate p ≠ p := by
  unfold platMate
  split_ifs <;> omega

theorem platMate_lt {n p : ℕ} (hp : p < 2 * n) : platMate p < 2 * n := by
  unfold platMate
  split_ifs <;> omega

theorem platMate_of_even {p : ℕ} (hp : p % 2 = 0) : platMate p = p + 1 := if_pos hp

theorem platMate_of_odd {p : ℕ} (hp : p % 2 = 1) : platMate p = p - 1 :=
  if_neg (by omega)

section

variable {n : ℕ} (w : List (Fin (2 * n - 1) × Bool))

/-- The half-edges of the plat closure of `w`: the lines `0, …, w.length`, the positions
`0, …, 2n - 1`, and the two sides of each line. -/
def platPoints : Finset (ℕ × ℕ × Bool) :=
  Finset.range (w.length + 1) ×ˢ Finset.range (2 * n) ×ˢ Finset.univ

theorem mem_platPoints (x : ℕ × ℕ × Bool) :
    x ∈ platPoints w ↔ x.1 ≤ w.length ∧ x.2.1 < 2 * n := by
  simp [platPoints]

theorem mk_mem_platPoints {l p : ℕ} (s : Bool) (hl : l ≤ w.length) (hp : p < 2 * n) :
    (l, p, s) ∈ platPoints w :=
  (mem_platPoints w _).2 ⟨hl, hp⟩

theorem card_platPoints : (platPoints w).card = 4 * n * (w.length + 1) := by
  simp [platPoints]
  ring

theorem platFlip_mem {x : ℕ × ℕ × Bool} (hx : x ∈ platPoints w) : platFlip x ∈ platPoints w := by
  obtain ⟨l, p, s⟩ := x
  rw [mem_platPoints] at hx ⊢
  exact hx

theorem platFlip_platFlip (x : ℕ × ℕ × Bool) : platFlip (platFlip x) = x := by
  obtain ⟨l, p, s⟩ := x
  simp [platFlip]

theorem platFlip_ne (x : ℕ × ℕ × Bool) : platFlip x ≠ x := by
  obtain ⟨l, p, s⟩ := x
  simp [platFlip]

/-- The letter at a level of the word crosses its own two positions only. -/
theorem platTouches_eq (t : Fin w.length) (p : ℕ) :
    platTouches w t.val p = (p == (w.get t).1.val || p == (w.get t).1.val + 1) := by
  have hj : w[t.val]? = some (w.get t) := List.getElem?_eq_getElem t.isLt
  simp only [platTouches, hj]

/-- Below the word no letter crosses. -/
theorem platTouches_of_le {l : ℕ} (hl : w.length ≤ l) (p : ℕ) : platTouches w l p = false := by
  simp [platTouches, List.getElem?_eq_none hl]

theorem platAcross_mem {x : ℕ × ℕ × Bool} (hx : x ∈ platPoints w) :
    platAcross w x ∈ platPoints w := by
  obtain ⟨l, p, s⟩ := x
  rw [mem_platPoints] at hx
  obtain ⟨h1, h2⟩ := hx
  simp only at h1 h2
  have hm := platMate_lt h2
  cases s
  · by_cases h : 0 < l
    · have e : platAcross w (l, p, false) = (l - 1, p, true) := by simp [platAcross, h]
      rw [e]
      exact mk_mem_platPoints w _ (by omega) h2
    · have e : platAcross w (l, p, false) = (l, platMate p, false) := by simp [platAcross, h]
      rw [e]
      exact mk_mem_platPoints w _ h1 hm
  · by_cases h : l < w.length
    · have e : platAcross w (l, p, true) = (l + 1, p, false) := by simp [platAcross, h]
      rw [e]
      exact mk_mem_platPoints w _ (by omega) h2
    · have e : platAcross w (l, p, true) = (l, platMate p, true) := by simp [platAcross, h]
      rw [e]
      exact mk_mem_platPoints w _ h1 hm

/-- A piece of strand that does not begin at an end of a crossing leads back from its other end,
and does not end at an end of a crossing. -/
theorem platAcross_platAcross {x : ℕ × ℕ × Bool} (hx : x ∈ platPoints w)
    (hd : platIsDart w x = false) :
    platAcross w (platAcross w x) = x ∧ platIsDart w (platAcross w x) = false := by
  obtain ⟨l, p, s⟩ := x
  rw [mem_platPoints] at hx
  obtain ⟨h1, h2⟩ := hx
  simp only at h1 h2
  cases s
  · by_cases h : 0 < l
    · have e : platAcross w (l, p, false) = (l - 1, p, true) := by simp [platAcross, h]
      have h' : l - 1 < w.length := by omega
      have hl : l - 1 + 1 = l := by omega
      rw [e]
      refine ⟨?_, ?_⟩
      · simp [platAcross, h', hl]
      · have hl0 : (l != 0) = true := by simp; omega
        simpa [platIsDart, hl0] using hd
    · have hl : l = 0 := by omega
      subst hl
      have e : platAcross w (0, p, false) = (0, platMate p, false) := by simp [platAcross]
      rw [e]
      refine ⟨?_, ?_⟩
      · simp [platAcross, platMate_platMate]
      · simp [platIsDart]
  · by_cases h : l < w.length
    · have e : platAcross w (l, p, true) = (l + 1, p, false) := by simp [platAcross, h]
      rw [e]
      refine ⟨?_, ?_⟩
      · simp [platAcross]
      · simpa [platIsDart] using hd
    · have hl : l = w.length := by omega
      subst hl
      have e : platAcross w (w.length, p, true) = (w.length, platMate p, true) := by
        simp [platAcross]
      rw [e]
      refine ⟨?_, ?_⟩
      · simp [platAcross, platMate_platMate]
      · simpa [platIsDart] using platTouches_of_le w le_rfl _

theorem platAcross_ne {x : ℕ × ℕ × Bool} (hx : x ∈ platPoints w) : platAcross w x ≠ x := by
  obtain ⟨l, p, s⟩ := x
  rw [mem_platPoints] at hx
  obtain ⟨h1, h2⟩ := hx
  simp only at h1 h2
  have hm := platMate_ne p
  cases s
  · by_cases h : 0 < l
    · have e : platAcross w (l, p, false) = (l - 1, p, true) := by simp [platAcross, h]
      rw [e]
      simp
    · have e : platAcross w (l, p, false) = (l, platMate p, false) := by simp [platAcross, h]
      rw [e]
      simp [hm]
  · by_cases h : l < w.length
    · have e : platAcross w (l, p, true) = (l + 1, p, false) := by simp [platAcross, h]
      rw [e]
      simp
    · have e : platAcross w (l, p, true) = (l, platMate p, true) := by simp [platAcross, h]
      rw [e]
      simp [hm]

/-! ### The ends of the crossings -/

theorem platDart_zero (j : Fin w.length) :
    platDart w (j, 0) = (j.val + 1, (w.get j).1.val + 1, false) := rfl

theorem platDart_one (j : Fin w.length) :
    platDart w (j, 1) = (j.val, (w.get j).1.val + 1, true) := rfl

theorem platDart_two (j : Fin w.length) :
    platDart w (j, 2) = (j.val, (w.get j).1.val, true) := rfl

theorem platDart_three (j : Fin w.length) :
    platDart w (j, 3) = (j.val + 1, (w.get j).1.val, false) := rfl

/-- The four ends of the crossing of a letter are half-edges of the plat closure, they are ends
of a crossing, and `platSlot` recovers the letter and the number of the end. -/
theorem platDart_spec (d : Fin w.length × ZMod 4) :
    platDart w d ∈ platPoints w ∧ platIsDart w (platDart w d) = true ∧
      platSlot w (platDart w d) = (d.1.val, d.2) := by
  obtain ⟨j, s⟩ := d
  have hi : (w.get j).1.val + 1 < 2 * n := by have := (w.get j).1.isLt; omega
  have h4 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by revert s; decide
  have hj : w[j.val]? = some (w.get j) := List.getElem?_eq_getElem j.isLt
  have hlt := j.isLt
  rw [mem_platPoints]
  rcases h4 with rfl | rfl | rfl | rfl
  · rw [platDart_zero]
    refine ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, ?_, ?_⟩
    · simp only [platIsDart, platTouches, Nat.add_sub_cancel, hj]
      simp
    · simp only [platSlot, Nat.add_sub_cancel, hj, Option.map_some]
      simp
  · rw [platDart_one]
    refine ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, ?_, ?_⟩
    · simp only [platIsDart, platTouches, hj]
      simp
    · simp only [platSlot, hj, Option.map_some]
      simp
  · rw [platDart_two]
    refine ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, ?_, ?_⟩
    · simp only [platIsDart, platTouches, hj]
      simp
    · simp only [platSlot, hj, Option.map_some]
      simp
  · rw [platDart_three]
    refine ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, ?_, ?_⟩
    · simp only [platIsDart, platTouches, Nat.add_sub_cancel, hj]
      simp
    · simp only [platSlot, Nat.add_sub_cancel, hj, Option.map_some]
      simp

/-- A half-edge that is an end of a crossing is the end of a letter that `platSlot`
names. -/
theorem exists_platDart_platSlot {x : ℕ × ℕ × Bool} (hd : platIsDart w x = true) :
    ∃ h : (platSlot w x).1 < w.length,
      platDart w (⟨(platSlot w x).1, h⟩, (platSlot w x).2) = x := by
  obtain ⟨l, p, s⟩ := x
  cases s
  · simp only [platIsDart, Bool.and_eq_true, platTouches] at hd
    obtain ⟨hl, hd⟩ := hd
    have hlt : l - 1 < w.length := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hd
      simp at hd
    have hl' : l - 1 + 1 = l := by
      have : l ≠ 0 := by simpa using hl
      omega
    have hg : w[l - 1]? = some (w.get ⟨l - 1, hlt⟩) := List.getElem?_eq_getElem hlt
    refine ⟨hlt, ?_⟩
    rw [hg] at hd
    simp only [Bool.or_eq_true, beq_iff_eq] at hd
    rcases hd with h | h
    · subst h
      have e : platSlot w (l, (w.get ⟨l - 1, hlt⟩).1.val, false) = (l - 1, 3) := by
        simp only [platSlot, hg, Option.map_some, if_true]
      simp only [e]
      rw [platDart_three, hl']
    · subst h
      have hne : (w.get ⟨l - 1, hlt⟩).1.val ≠ (w.get ⟨l - 1, hlt⟩).1.val + 1 := by omega
      have e : platSlot w (l, (w.get ⟨l - 1, hlt⟩).1.val + 1, false) = (l - 1, 0) := by
        simp only [platSlot, hg, Option.map_some, Option.some.injEq, hne, if_false]
      simp only [e]
      rw [platDart_zero, hl']
  · simp only [platIsDart, platTouches] at hd
    have hlt : l < w.length := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hd
      simp at hd
    have hg : w[l]? = some (w.get ⟨l, hlt⟩) := List.getElem?_eq_getElem hlt
    refine ⟨hlt, ?_⟩
    rw [hg] at hd
    simp only [Bool.or_eq_true, beq_iff_eq] at hd
    rcases hd with h | h
    · subst h
      have e : platSlot w (l, (w.get ⟨l, hlt⟩).1.val, true) = (l, 2) := by
        simp only [platSlot, hg, Option.map_some, if_true]
      simp only [e]
      rw [platDart_two]
    · subst h
      have hne : (w.get ⟨l, hlt⟩).1.val ≠ (w.get ⟨l, hlt⟩).1.val + 1 := by omega
      have e : platSlot w (l, (w.get ⟨l, hlt⟩).1.val + 1, true) = (l, 1) := by
        simp only [platSlot, hg, Option.map_some, Option.some.injEq, hne, if_false]
      simp only [e]
      rw [platDart_one]

/-! ### Following the strands -/

theorem follow_zero (x : ℕ × ℕ × Bool) :
    follow platFlip (platAcross w) (platIsDart w) 0 x = x := rfl

theorem follow_succ (k : ℕ) (x : ℕ × ℕ × Bool) :
    follow platFlip (platAcross w) (platIsDart w) (k + 1) x =
      if platIsDart w x = true then x
      else follow platFlip (platAcross w) (platIsDart w) k (platFlip (platAcross w x)) := rfl

/-- The strand that leaves an end of a crossing meets an end of a crossing, after at most as
many steps as there are half-edges. -/
theorem exists_platWalk_hit (d : Fin w.length × ZMod 4) :
    ∃ k ≤ 4 * n * (w.length + 1),
      platIsDart w ((fun y => platFlip (platAcross w y))^[k] (platFlip (platDart w d))) = true ∧
      ∀ j < k, platIsDart w
        ((fun y => platFlip (platAcross w y))^[j] (platFlip (platDart w d))) = false := by
  have h := strandWalk_exists_hit (α := platFlip) (β := platAcross w) (isDart := platIsDart w)
    (S := platPoints w) (fun x hx => platFlip_mem w hx) (fun x hx => platAcross_mem w hx)
    (fun x _ => platFlip_platFlip x) (fun x hx hd => (platAcross_platAcross w hx hd).1)
    (fun x hx hd => (platAcross_platAcross w hx hd).2) (platDart_spec w d).1 (platDart_spec w d).2.1
  rw [card_platPoints] at h
  exact h

/-- The first meeting of a strand with an end of a crossing is unique. -/
theorem platWalk_hit_unique {x : ℕ × ℕ × Bool} {k k' : ℕ}
    (hk : platIsDart w ((fun y => platFlip (platAcross w y))^[k] x) = true)
    (hmin : ∀ j < k, platIsDart w ((fun y => platFlip (platAcross w y))^[j] x) = false)
    (hk' : platIsDart w ((fun y => platFlip (platAcross w y))^[k'] x) = true)
    (hmin' : ∀ j < k', platIsDart w ((fun y => platFlip (platAcross w y))^[j] x) = false) :
    k = k' := by
  rcases lt_trichotomy k k' with h | h | h
  · rw [hmin' k h] at hk
    exact Bool.noConfusion hk
  · exact h
  · rw [hmin k' h] at hk'
    exact Bool.noConfusion hk'

/-- The rule `platStrand` names the first end of a crossing on the strand that leaves the
end `d`. -/
theorem platStrand_eq (d : Fin w.length × ZMod 4) {k : ℕ}
    (hk : platIsDart w
      ((fun y => platFlip (platAcross w y))^[k] (platFlip (platDart w d))) = true)
    (hmin : ∀ j < k, platIsDart w
      ((fun y => platFlip (platAcross w y))^[j] (platFlip (platDart w d))) = false) :
    platStrand w d =
      platSlot w ((fun y => platFlip (platAcross w y))^[k] (platFlip (platDart w d))) := by
  obtain ⟨k₀, hk₀, h1, h2⟩ := exists_platWalk_hit w d
  have e := platWalk_hit_unique w hk hmin h1 h2
  subst e
  unfold platStrand
  rw [strandWalk_eq_iterate (follow_zero w) (follow_succ w) hk₀ hmin hk]

/-- For every word and every end `e` of a crossing, the strand that leaves `e` arrives at an end
of a crossing of the word, different from `e`, and the strand that leaves that end arrives at
`e`: this is the condition tested in `Braid.platEdge`, which therefore always takes its first
branch. -/
theorem platStrand_pairs (e : Fin w.length × ZMod 4) :
    ∃ h : (platStrand w e).1 < w.length,
      platStrand w (⟨(platStrand w e).1, h⟩, (platStrand w e).2) = (e.1.val, e.2) ∧
        platStrand w e ≠ (e.1.val, e.2) := by
  have hN : (platPoints w).card ≤ 4 * n * (w.length + 1) := (card_platPoints w).le
  have a1 : ∀ x ∈ platPoints w, platFlip x ∈ platPoints w := fun x h => platFlip_mem w h
  have a2 : ∀ x ∈ platPoints w, platAcross w x ∈ platPoints w := fun x h => platAcross_mem w h
  have a3 : ∀ x ∈ platPoints w, platFlip (platFlip x) = x := fun x _ => platFlip_platFlip x
  have a4 : ∀ x ∈ platPoints w, platFlip x ≠ x := fun x _ => platFlip_ne x
  have a5 : ∀ x ∈ platPoints w, platIsDart w x = false → platAcross w (platAcross w x) = x :=
    fun x h hx => (platAcross_platAcross w h hx).1
  have a6 : ∀ x ∈ platPoints w, platIsDart w x = false → platAcross w x ≠ x :=
    fun x h _ => platAcross_ne w h
  have a7 : ∀ x ∈ platPoints w, platIsDart w x = false →
      platIsDart w (platAcross w x) = false :=
    fun x h hx => (platAcross_platAcross w h hx).2
  have hd := (platDart_spec w e).1
  have hdd := (platDart_spec w e).2.1
  have h1 := (strandWalk_isDart (follow_zero w) (follow_succ w) a1 a2 a3 a5 a7 hd hdd hN).1
  have h3 := strandWalk_ne (follow_zero w) (follow_succ w) a1 a2 a3 a4 a5 a6 a7 hd hdd hN
  have h4 := strandWalk_strandWalk (follow_zero w) (follow_succ w) a1 a2 a3 a5 a7 hd hdd hN
  obtain ⟨hlt, hds⟩ := exists_platDart_platSlot w h1
  refine ⟨hlt, ?_, ?_⟩
  · have e1 : platStrand w (⟨(platStrand w e).1, hlt⟩, (platStrand w e).2) =
        platSlot w (follow platFlip (platAcross w) (platIsDart w) (4 * n * (w.length + 1))
          (platFlip (platDart w (⟨(platStrand w e).1, hlt⟩, (platStrand w e).2)))) := rfl
    rw [e1]
    have e2 : platDart w (⟨(platStrand w e).1, hlt⟩, (platStrand w e).2) =
        follow platFlip (platAcross w) (platIsDart w) (4 * n * (w.length + 1))
          (platFlip (platDart w e)) := hds
    rw [e2, h4]
    exact (platDart_spec w e).2.2
  · intro h
    apply h3
    rw [← hds]
    have h5 : (platStrand w e).1 = e.1.val := congrArg Prod.fst h
    have h6 : (platStrand w e).2 = e.2 := congrArg Prod.snd h
    have e3 : (⟨(platStrand w e).1, hlt⟩, (platStrand w e).2) = e := Prod.ext (Fin.ext h5) h6
    exact congrArg (platDart w) e3

/-! ### The flow carried along the strands

From here on `e` is any pairing of the ends of the crossings that the rule `platStrand`
describes: `platStrand w d` names the end `e d`.  The arcs of the plat closure are such a pairing
(see `Braid.faceCount_platEdge` in `Canon/Braid/Plat.lean`). -/

/-- The number that a function `z` on the ends of the crossings gives to a half-edge that is an
end of a crossing: minus the value of `z` at that end.  The value of `z` at an end of a crossing
is read as the amount that leaves the crossing there, and the number at a half-edge as the amount
that runs along the strand from the point of the half-edge into it. -/
def platDartValue (z : Fin w.length × ZMod 4 → ℤ) (y : ℕ × ℕ × Bool) : ℤ :=
  if h : (platSlot w y).1 < w.length then -z (⟨(platSlot w y).1, h⟩, (platSlot w y).2) else 0

theorem platDartValue_platDart (z : Fin w.length × ZMod 4 → ℤ) (d : Fin w.length × ZMod 4) :
    platDartValue w z (platDart w d) = -z d := by
  have h := (platDart_spec w d).2.2
  have h1 : (platSlot w (platDart w d)).1 = d.1.val := congrArg Prod.fst h
  have h2 : (platSlot w (platDart w d)).2 = d.2 := congrArg Prod.snd h
  have hlt : (platSlot w (platDart w d)).1 < w.length := h1 ▸ d.1.isLt
  have e : ((⟨(platSlot w (platDart w d)).1, hlt⟩ : Fin w.length),
      (platSlot w (platDart w d)).2) = d := Prod.ext (Fin.ext h1) h2
  unfold platDartValue
  rw [dif_pos hlt, e]

/-- The amount that a function `z` on the ends of the crossings sends along the strand through a
half-edge, from the point of the half-edge into it: the number of the first end of a crossing
that the strand meets. -/
noncomputable def platFlow (z : Fin w.length × ZMod 4 → ℤ) (x : ℕ × ℕ × Bool) : ℤ :=
  strandFlow platFlip (platAcross w) (platIsDart w) (platDartValue w z) x

theorem platFlow_platDart (z : Fin w.length × ZMod 4 → ℤ) (d : Fin w.length × ZMod 4) :
    platFlow w z (platDart w d) = -z d := by
  unfold platFlow
  rw [strandFlow_of_isDart _ (platDart_spec w d).2.1, platDartValue_platDart]

/-- The total amount that crosses the line `l` downwards at the positions to the left of the
position `q`. -/
noncomputable def platFlowLeft (z : Fin w.length × ZMod 4 → ℤ) (l q : ℕ) : ℤ :=
  ∑ p ∈ Finset.range q, platFlow w z (l, p, true)

theorem platFlowLeft_succ (z : Fin w.length × ZMod 4 → ℤ) (l q : ℕ) :
    platFlowLeft w z l (q + 1) = platFlowLeft w z l q + platFlow w z (l, q, true) :=
  Finset.sum_range_succ _ _

/-- The amount that crosses the line of a half-edge to the left of the region that lies on the
right of the half-edge, seen from its point: for a half-edge below its line this is the region to
the left of the point, for a half-edge above its line the region to the right of the point. -/
noncomputable def platRight (z : Fin w.length × ZMod 4 → ℤ) : ℕ × ℕ × Bool → ℤ
  | (l, p, true) => platFlowLeft w z l p
  | (l, p, false) => platFlowLeft w z l (p + 1)

/-- The potential of a flow on the plat closure at an end of a crossing: minus the amount that
crosses a line to the left of the region on the right of the strand that leaves the crossing at
that end. -/
noncomputable def platPotential (z : Fin w.length × ZMod 4 → ℤ) (d : Fin w.length × ZMod 4) :
    ℤ :=
  -platRight w z (platFlip (platDart w d))

section

variable {e : Fin w.length × ZMod 4 → Fin w.length × ZMod 4} {z : Fin w.length × ZMod 4 → ℤ}
  (he : ∀ d, platStrand w d = ((e d).1.val, (e d).2)) (hz : ∀ d, z (e d) = -z d)
  (hc : ∀ c, z (c, 0) + z (c, 1) + z (c, 2) + z (c, 3) = 0)

include he in
/-- The end `e d` of a crossing is the first end of a crossing that the strand leaving `d`
meets. -/
theorem platDart_arc (d : Fin w.length × ZMod 4) :
    ∃ k, platIsDart w
        ((fun y => platFlip (platAcross w y))^[k] (platFlip (platDart w d))) = true ∧
      (∀ j < k, platIsDart w
        ((fun y => platFlip (platAcross w y))^[j] (platFlip (platDart w d))) = false) ∧
      platDart w (e d) = (fun y => platFlip (platAcross w y))^[k] (platFlip (platDart w d)) := by
  obtain ⟨k, -, hk, hmin⟩ := exists_platWalk_hit w d
  refine ⟨k, hk, hmin, ?_⟩
  obtain ⟨hlt, hds⟩ := exists_platDart_platSlot w hk
  have hs := (he d).symm.trans (platStrand_eq w d hk hmin)
  have h1 : (e d).1.val =
      (platSlot w ((fun y => platFlip (platAcross w y))^[k] (platFlip (platDart w d)))).1 :=
    congrArg Prod.fst hs
  have h2 : (e d).2 =
      (platSlot w ((fun y => platFlip (platAcross w y))^[k] (platFlip (platDart w d)))).2 :=
    congrArg Prod.snd hs
  have h3 : e d = (⟨_, hlt⟩, _) := Prod.ext (Fin.ext h1) h2
  rw [h3, hds]

include he hz in
/-- If `z` takes opposite values at the two ends of every arc, then the numbers at the two ends
of every strand between crossings are opposite. -/
theorem platDartValue_walk :
    ∀ y ∈ platPoints w, platIsDart w y = true → ∀ k,
      platIsDart w ((fun y => platFlip (platAcross w y))^[k] (platFlip y)) = true →
      (∀ j < k, platIsDart w ((fun y => platFlip (platAcross w y))^[j] (platFlip y)) = false) →
      platDartValue w z ((fun y => platFlip (platAcross w y))^[k] (platFlip y)) =
        -platDartValue w z y := by
  intro y _ hy k hk hmin
  obtain ⟨hlt, hds⟩ := exists_platDart_platSlot w hy
  obtain ⟨d, rfl⟩ : ∃ d, platDart w d = y := ⟨_, hds⟩
  obtain ⟨k', hk', hmin', hd⟩ := platDart_arc w he d
  have hkk := platWalk_hit_unique w hk hmin hk' hmin'
  subst hkk
  rw [← hd, platDartValue_platDart, hz, platDartValue_platDart]

include he hz in
/-- The amounts at the two half-edges of a point are opposite. -/
theorem platFlow_platFlip {x : ℕ × ℕ × Bool} (hx : x ∈ platPoints w) :
    platFlow w z (platFlip x) = -platFlow w z x :=
  strandFlow_alpha (fun _ hx => platFlip_mem w hx) (fun _ hx => platAcross_mem w hx)
    (fun x _ => platFlip_platFlip x) (fun _ hx hd => (platAcross_platAcross w hx hd).1)
    (fun _ hx hd => (platAcross_platAcross w hx hd).2) _ (platDartValue_walk w he hz) hx

include he hz in
/-- The amounts at the two ends of a piece of strand without crossings are opposite. -/
theorem platFlow_platAcross {x : ℕ × ℕ × Bool} (hx : x ∈ platPoints w)
    (hd : platIsDart w x = false) : platFlow w z (platAcross w x) = -platFlow w z x :=
  strandFlow_beta (fun _ hx => platFlip_mem w hx) (fun _ hx => platAcross_mem w hx)
    (fun x _ => platFlip_platFlip x) (fun _ hx hd => (platAcross_platAcross w hx hd).1)
    (fun _ hx hd => (platAcross_platAcross w hx hd).2) _ (platDartValue_walk w he hz) hx hd

include he hz in
theorem platFlow_platFlip_platDart (d : Fin w.length × ZMod 4) :
    platFlow w z (platFlip (platDart w d)) = z d := by
  rw [platFlow_platFlip w he hz (platDart_spec w d).1, platFlow_platDart, neg_neg]

include he hz in
/-- Between two neighbouring lines, a strand that the letter does not cross carries the same
amount downwards through both lines. -/
theorem platFlow_succ (t : Fin w.length) {p : ℕ} (hp : p < 2 * n) (h1 : p ≠ (w.get t).1.val)
    (h2 : p ≠ (w.get t).1.val + 1) :
    platFlow w z (t.val + 1, p, true) = platFlow w z (t.val, p, true) := by
  have hx : (t.val, p, true) ∈ platPoints w := mk_mem_platPoints w _ t.isLt.le hp
  have hd : platIsDart w (t.val, p, true) = false := by
    change platTouches w t.val p = false
    rw [platTouches_eq]
    simpa using ⟨h1, h2⟩
  have ha : platAcross w (t.val, p, true) = (t.val + 1, p, false) := by
    simp [platAcross, t.isLt]
  have h3 := platFlow_platAcross w he hz hx hd
  rw [ha] at h3
  have h4 := platFlow_platFlip w he hz
    (mk_mem_platPoints w false (Nat.succ_le_of_lt t.isLt) hp)
  change platFlow w z (t.val + 1, p, true) = _ at h4
  rw [h4, h3, neg_neg]

include he hz in
/-- The amounts carried downwards through the first line by two strands joined by a cap are
opposite. -/
theorem platFlow_cap {p : ℕ} (hp : p < 2 * n) :
    platFlow w z (0, platMate p, true) = -platFlow w z (0, p, true) := by
  have hx : (0, p, false) ∈ platPoints w := mk_mem_platPoints w _ (Nat.zero_le _) hp
  have hd : platIsDart w (0, p, false) = false := by simp [platIsDart]
  have ha : platAcross w (0, p, false) = (0, platMate p, false) := by simp [platAcross]
  have h3 := platFlow_platAcross w he hz hx hd
  rw [ha] at h3
  have h4 := platFlow_platFlip w he hz hx
  change platFlow w z (0, p, true) = _ at h4
  have h5 := platFlow_platFlip w he hz
    (mk_mem_platPoints w false (Nat.zero_le _) (platMate_lt hp))
  change platFlow w z (0, platMate p, true) = _ at h5
  rw [h5, h3, h4]

include he hz in
/-- The amounts carried downwards through the last line by two strands joined by a cup are
opposite. -/
theorem platFlow_cup {p : ℕ} (hp : p < 2 * n) :
    platFlow w z (w.length, platMate p, true) = -platFlow w z (w.length, p, true) := by
  have hx : (w.length, p, true) ∈ platPoints w := mk_mem_platPoints w _ le_rfl hp
  have hd : platIsDart w (w.length, p, true) = false := platTouches_of_le w le_rfl _
  have ha : platAcross w (w.length, p, true) = (w.length, platMate p, true) := by
    simp [platAcross]
  have h3 := platFlow_platAcross w he hz hx hd
  rw [ha] at h3
  exact h3

/-! ### The flow across a line -/

include he hz in
theorem platFlowLeft_succ_of_le (t : Fin w.length) {q : ℕ} (hq : q ≤ (w.get t).1.val) :
    platFlowLeft w z (t.val + 1) q = platFlowLeft w z t.val q := by
  have hi := (w.get t).1.isLt
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_range] at hp
  exact platFlow_succ w he hz t (by omega) (by omega) (by omega)

include he hz hc in
theorem platFlowLeft_succ_of_ge (t : Fin w.length) {q : ℕ} (hq : (w.get t).1.val + 2 ≤ q)
    (hq' : q ≤ 2 * n) : platFlowLeft w z (t.val + 1) q = platFlowLeft w z t.val q := by
  induction q, hq using Nat.le_induction with
  | base =>
    have e0 : platFlow w z (t.val + 1, (w.get t).1.val + 1, true) = z (t, 0) :=
      platFlow_platFlip_platDart w he hz (t, 0)
    have e1 : platFlow w z (t.val, (w.get t).1.val + 1, true) = -z (t, 1) :=
      platFlow_platDart w z (t, 1)
    have e2 : platFlow w z (t.val, (w.get t).1.val, true) = -z (t, 2) :=
      platFlow_platDart w z (t, 2)
    have e3 : platFlow w z (t.val + 1, (w.get t).1.val, true) = z (t, 3) :=
      platFlow_platFlip_platDart w he hz (t, 3)
    rw [platFlowLeft_succ, platFlowLeft_succ, platFlowLeft_succ, platFlowLeft_succ,
      platFlowLeft_succ_of_le w he hz t le_rfl, e0, e1, e2, e3]
    linarith [hc t]
  | succ q hq ih =>
    rw [platFlowLeft_succ, platFlowLeft_succ, ih (by omega),
      platFlow_succ w he hz t (by omega) (by omega) (by omega)]

include he hz hc in
/-- The amount that crosses a line to the left of a gap between two strands is the same on the
two lines next to a letter, for every gap but the one between the two strands that the letter
crosses. -/
theorem platFlowLeft_succ_eq (t : Fin w.length) {q : ℕ} (hq : q ≤ 2 * n)
    (hne : q ≠ (w.get t).1.val + 1) :
    platFlowLeft w z (t.val + 1) q = platFlowLeft w z t.val q := by
  rcases Nat.lt_or_ge q ((w.get t).1.val + 1) with h | h
  · exact platFlowLeft_succ_of_le w he hz t (by omega)
  · exact platFlowLeft_succ_of_ge w he hz hc t (by omega) hq

include he hz in
/-- Nothing crosses the first line between the two feet of a cap. -/
theorem platFlowLeft_cap {p : ℕ} (hp : p % 2 = 0) (hp' : p < 2 * n) :
    platFlowLeft w z 0 (p + 2) = platFlowLeft w z 0 p := by
  have h := platFlow_cap w he hz hp'
  rw [platMate_of_even hp] at h
  rw [platFlowLeft_succ, platFlowLeft_succ, h]
  ring

include he hz in
/-- Nothing crosses the last line between the two feet of a cup. -/
theorem platFlowLeft_cup {p : ℕ} (hp : p % 2 = 0) (hp' : p < 2 * n) :
    platFlowLeft w z w.length (p + 2) = platFlowLeft w z w.length p := by
  have h := platFlow_cup w he hz hp'
  rw [platMate_of_even hp] at h
  rw [platFlowLeft_succ, platFlowLeft_succ, h]
  ring

/-! ### The potential of the flow -/

include he hz in
/-- The amount carried through a half-edge is the difference between the amounts on its left and
on its right. -/
theorem platRight_platFlip_sub {x : ℕ × ℕ × Bool} (hx : x ∈ platPoints w) :
    platRight w z (platFlip x) - platRight w z x = platFlow w z x := by
  obtain ⟨l, p, s⟩ := x
  cases s
  · have h := platFlow_platFlip w he hz hx
    change platFlow w z (l, p, true) = _ at h
    change platFlowLeft w z l p - platFlowLeft w z l (p + 1) = _
    rw [platFlowLeft_succ, h]
    ring
  · change platFlowLeft w z l (p + 1) - platFlowLeft w z l p = _
    rw [platFlowLeft_succ]
    ring

include he hz hc in
/-- The regions on the two sides of a piece of strand without crossings are the same at its two
ends. -/
theorem platRight_platAcross {x : ℕ × ℕ × Bool} (hx : x ∈ platPoints w)
    (hd : platIsDart w x = false) :
    platRight w z (platAcross w x) = platRight w z (platFlip x) ∧
      platRight w z (platFlip (platAcross w x)) = platRight w z x := by
  obtain ⟨l, p, s⟩ := x
  rw [mem_platPoints] at hx
  obtain ⟨hl, hp⟩ := hx
  simp only at hl hp
  cases s
  · by_cases h : 0 < l
    · have hlt : l - 1 < w.length := by omega
      have hl' : l - 1 + 1 = l := by omega
      have ha : platAcross w (l, p, false) = (l - 1, p, true) := by simp [platAcross, h]
      have hl0 : (l != 0) = true := by simp; omega
      have hd' : platTouches w (l - 1) p = false := by simpa [platIsDart, hl0] using hd
      have ht := platTouches_eq w ⟨l - 1, hlt⟩ p
      rw [hd'] at ht
      have hne : p ≠ (w.get ⟨l - 1, hlt⟩).1.val ∧ p ≠ (w.get ⟨l - 1, hlt⟩).1.val + 1 := by
        simpa using ht.symm
      have k1 := platFlowLeft_succ_eq w he hz hc ⟨l - 1, hlt⟩ (q := p) (by omega) hne.2
      have k2 := platFlowLeft_succ_eq w he hz hc ⟨l - 1, hlt⟩ (q := p + 1) (by omega)
        (by omega)
      simp only [hl'] at k1 k2
      rw [ha]
      exact ⟨k1.symm, k2.symm⟩
    · have hl0 : l = 0 := by omega
      subst hl0
      have ha : platAcross w (0, p, false) = (0, platMate p, false) := by simp [platAcross]
      rw [ha]
      change platFlowLeft w z 0 (platMate p + 1) = platFlowLeft w z 0 p ∧
        platFlowLeft w z 0 (platMate p) = platFlowLeft w z 0 (p + 1)
      rcases Nat.mod_two_eq_zero_or_one p with hp2 | hp2
      · rw [platMate_of_even hp2]
        exact ⟨platFlowLeft_cap w he hz hp2 hp, rfl⟩
      · rw [platMate_of_odd hp2]
        have k := platFlowLeft_cap w he hz (p := p - 1) (by omega) (by omega)
        have e1 : p - 1 + 2 = p + 1 := by omega
        have e2 : p - 1 + 1 = p := by omega
        rw [e1] at k
        rw [e2]
        exact ⟨rfl, k.symm⟩
  · by_cases h : l < w.length
    · have ha : platAcross w (l, p, true) = (l + 1, p, false) := by simp [platAcross, h]
      have hd' : platTouches w l p = false := hd
      have ht := platTouches_eq w ⟨l, h⟩ p
      rw [hd'] at ht
      have hne : p ≠ (w.get ⟨l, h⟩).1.val ∧ p ≠ (w.get ⟨l, h⟩).1.val + 1 := by
        simpa using ht.symm
      have k1 := platFlowLeft_succ_eq w he hz hc ⟨l, h⟩ (q := p) (by omega) hne.2
      have k2 := platFlowLeft_succ_eq w he hz hc ⟨l, h⟩ (q := p + 1) (by omega) (by omega)
      rw [ha]
      exact ⟨k2, k1⟩
    · have hl0 : l = w.length := by omega
      subst hl0
      have ha : platAcross w (w.length, p, true) = (w.length, platMate p, true) := by
        simp [platAcross]
      rw [ha]
      change platFlowLeft w z w.length (platMate p) = platFlowLeft w z w.length (p + 1) ∧
        platFlowLeft w z w.length (platMate p + 1) = platFlowLeft w z w.length p
      rcases Nat.mod_two_eq_zero_or_one p with hp2 | hp2
      · rw [platMate_of_even hp2]
        exact ⟨rfl, platFlowLeft_cup w he hz hp2 hp⟩
      · rw [platMate_of_odd hp2]
        have k := platFlowLeft_cup w he hz (p := p - 1) (by omega) (by omega)
        have e1 : p - 1 + 2 = p + 1 := by omega
        have e2 : p - 1 + 1 = p := by omega
        rw [e1] at k
        rw [e2]
        exact ⟨k.symm, rfl⟩

include he hz hc in
/-- The regions on the two sides of a strand are the same all along the strand, up to the first
end of a crossing. -/
theorem platRight_iterate {x : ℕ × ℕ × Bool} (hx : x ∈ platPoints w) (k : ℕ)
    (hmin : ∀ j < k, platIsDart w ((fun y => platFlip (platAcross w y))^[j] x) = false) :
    platRight w z ((fun y => platFlip (platAcross w y))^[k] x) = platRight w z x ∧
      platRight w z (platFlip ((fun y => platFlip (platAcross w y))^[k] x)) =
        platRight w z (platFlip x) := by
  have hmem : ∀ j, (fun y => platFlip (platAcross w y))^[j] x ∈ platPoints w :=
    strandWalk_iterate_mem (fun _ hx => platFlip_mem w hx) (fun _ hx => platAcross_mem w hx) hx
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih fun j hj => hmin j (by omega)
    have h := platRight_platAcross w he hz hc (hmem k) (hmin k (by omega))
    rw [Function.iterate_succ_apply']
    refine ⟨h.2.trans ih1, ?_⟩
    rw [platFlip_platFlip]
    exact h.1.trans ih2

include he hz hc in
/-- The regions next to a crossing: the region on the right of the strand that leaves a crossing
at an end is on the right of the strand that arrives at the crossing at the end before it. -/
theorem platRight_platDart_succ (d : Fin w.length × ZMod 4) :
    platRight w z (platFlip (platDart w (d.1, d.2 + 1))) = platRight w z (platDart w d) := by
  obtain ⟨t, s⟩ := d
  have hi := (w.get t).1.isLt
  have h4 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by revert s; decide
  rcases h4 with rfl | rfl | rfl | rfl
  · exact (platFlowLeft_succ_eq w he hz hc t (q := (w.get t).1.val + 1 + 1) (by omega)
      (by omega)).symm
  · rfl
  · exact platFlowLeft_succ_eq w he hz hc t (q := (w.get t).1.val) (by omega) (by omega)
  · rfl

include he hz hc in
/-- The potential is constant around every face: it takes the same value at an end of a crossing
and at the end that follows, counterclockwise, the other end of its arc. -/
theorem platPotential_rot_arc (d : Fin w.length × ZMod 4) :
    platPotential w z ((e d).1, (e d).2 + 1) = platPotential w z d := by
  obtain ⟨k, -, hmin, hd⟩ := platDart_arc w he d
  have h := (platRight_iterate w he hz hc (platFlip_mem w (platDart_spec w d).1) k hmin).1
  unfold platPotential
  rw [platRight_platDart_succ w he hz hc, hd, h]

include he hz hc in
/-- A flow is the difference of its potential across every arc. -/
theorem eq_platPotential_sub (d : Fin w.length × ZMod 4) :
    z d = platPotential w z d - platPotential w z (e d) := by
  obtain ⟨k, -, hmin, hd⟩ := platDart_arc w he d
  have h := (platRight_iterate w he hz hc (platFlip_mem w (platDart_spec w d).1) k hmin).2
  have h1 := platRight_platFlip_sub w he hz (platDart_spec w d).1
  unfold platPotential
  rw [hd, h, platFlip_platFlip]
  rw [platFlow_platDart] at h1
  linarith

include he in
/-- **Planarity of the plat closure, in the form of flows.**  Let `e` be the pairing of the ends
of the crossings of a word that `platStrand` describes.  Every integer function on the
ends of the crossings that takes opposite values at the two ends of each arc and whose four
values at each crossing add up to zero is the difference across the arcs of a function that is
constant around the faces. -/
theorem exists_potential_of_platStrand
    (hz : ∀ d, z (e d) = -z d) (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) :
    ∃ g : Fin w.length × ZMod 4 → ℚ, (∀ d, g ((e d).1, (e d).2 + 1) = g d) ∧
      ∀ d, (z d : ℚ) = g d - g (e d) := by
  have hc' : ∀ c : Fin w.length, z (c, 0) + z (c, 1) + z (c, 2) + z (c, 3) = 0 := fun c => by
    rw [← hc c]
    exact (Fin.sum_univ_four fun i => z (c, i)).symm
  refine ⟨fun d => (platPotential w z d : ℚ), fun d => ?_, fun d => ?_⟩
  · exact congrArg Int.cast (platPotential_rot_arc w he hz hc' d)
  · rw [← Int.cast_sub]
    exact congrArg Int.cast (eq_platPotential_sub w he hz hc' d)

include he in
/-- **Planarity of the plat closure, on the arcs alone.**  A pairing of the ends of the crossings
of a word that `platStrand` describes satisfies Euler's formula for the sphere. -/
theorem faceCount_of_platStrand (h1 : ∀ d, e (e d) = d) (h2 : ∀ d, e d ≠ d) :
    Diagram.faceCount e h1 = w.length + 2 * Diagram.pieceCount e :=
  Diagram.faceCount_eq_of_flows e h1 h2 fun _ hz hc => exists_potential_of_platStrand w he hz hc

end

end

/-! ### The separate curls -/

/-- The arcs that join the ends `0` and `3`, and the ends `1` and `2`, of each of `m` crossings
satisfy Euler's formula for the sphere: every crossing is a curve with one double point, apart
from the others, with one crossing, two arcs and three faces. -/
theorem faceCount_three_sub (m : ℕ)
    (h : ∀ d : Fin m × ZMod 4, ((d.1, 3 - (3 - d.2)) : Fin m × ZMod 4) = d) :
    Diagram.faceCount (fun d : Fin m × ZMod 4 => (d.1, 3 - d.2)) h =
      m + 2 * Diagram.pieceCount fun d : Fin m × ZMod 4 => (d.1, 3 - d.2) := by
  have hne : ∀ d : Fin m × ZMod 4, ((d.1, 3 - d.2) : Fin m × ZMod 4) ≠ d := fun d hd => by
    have key : ∀ i : ZMod 4, 3 - i ≠ i := by decide
    exact key d.2 (congrArg Prod.snd hd)
  refine Diagram.faceCount_eq_of_flows _ h hne fun z hz _ => ?_
  refine ⟨fun d => if d.2 = 0 ∨ d.2 = 2 then (z d : ℚ) else 0, fun d => ?_, fun d => ?_⟩
  · obtain ⟨c, i⟩ := d
    have key : ∀ i : ZMod 4, ((3 - i + 1 = 0 ∨ 3 - i + 1 = 2) ↔ (i = 0 ∨ i = 2)) ∧
        ((i = 0 ∨ i = 2) → 3 - i + 1 = i) := by decide
    change (if 3 - i + 1 = 0 ∨ 3 - i + 1 = 2 then (z (c, 3 - i + 1) : ℚ) else 0) =
      if i = 0 ∨ i = 2 then (z (c, i) : ℚ) else 0
    by_cases hi : i = 0 ∨ i = 2
    · rw [if_pos ((key i).1.2 hi), if_pos hi, (key i).2 hi]
    · rw [if_neg fun h => hi ((key i).1.1 h), if_neg hi]
  · obtain ⟨c, i⟩ := d
    have hz' : z (c, 3 - i) = -z (c, i) := hz (c, i)
    have key : ∀ i : ZMod 4, ((3 - i = 0 ∨ 3 - i = 2) ↔ ¬(i = 0 ∨ i = 2)) := by decide
    change (z (c, i) : ℚ) = (if i = 0 ∨ i = 2 then (z (c, i) : ℚ) else 0) -
      if 3 - i = 0 ∨ 3 - i = 2 then (z (c, 3 - i) : ℚ) else 0
    by_cases hi : i = 0 ∨ i = 2
    · rw [if_pos hi, if_neg fun h => (key i).1 h hi, sub_zero]
    · rw [if_neg hi, if_pos ((key i).2 hi), hz', Int.cast_neg, zero_sub, neg_neg]

end Braid.PlatModel
