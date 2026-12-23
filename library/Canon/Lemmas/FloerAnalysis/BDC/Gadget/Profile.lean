/-
The jumps of a positive domain along a circle with a strip, as a problem about integers.
-/
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum.Basic

/-!
# Profiles of domains along a strip

A domain with values zero and one between two generators has along a circle a jump that changes
only at the two points `a` and `b` of the generators, and along a strip of the circle the jump is
the difference of the values on the two sides.  This bounds where the points can be: a profile
whose points leave one of the two arcs of the circle, or join it at a crossing of the strip, has
both at crossings of the strip and is constant on the squares between them.

## Main results

* `FloerAnalysis.Gadget.IsProfile.within_outer`, `FloerAnalysis.Gadget.IsProfile.to_end`,
  `FloerAnalysis.Gadget.IsProfile.to_right`: profiles starting in the second arc.
* `FloerAnalysis.Gadget.IsProfile.cases_fst`, `FloerAnalysis.Gadget.IsProfile.cases_cross`,
  `FloerAnalysis.Gadget.IsProfile.cases_outer`, `FloerAnalysis.Gadget.IsProfile.cases_inner`.
-/

namespace FloerAnalysis.Gadget

/-- The data of a domain along a circle with `L` crossings and a strip of `N` squares between the
crossings `0, …, N` and `k, …, k + N`: the jumps `J`, the values `R` on the squares and the
numbers `a`, `b` of the points of the two generators. -/
structure IsProfile (L k N a b : ℕ) (J R : ℕ → ℤ) : Prop where
  /-- There is a square. -/
  one_le : 1 ≤ N
  /-- The right strand ends before the left one begins. -/
  lt_left : N < k
  /-- The left strand ends before the right one begins. -/
  lt_right : k + N < L
  /-- The first point is a crossing of the circle. -/
  lt_fst : a < L
  /-- The second point is a crossing of the circle. -/
  lt_snd : b < L
  /-- The jump changes at the two points only. -/
  formula : ∀ i, 1 ≤ i → i ≤ L → J i = J 1 + (if 1 ≤ a ∧ a < i then 1 else 0) -
    (if 1 ≤ b ∧ b < i then 1 else 0)
  /-- The circle closes. -/
  closing : J L = J 0
  /-- The equation at the first crossing. -/
  start : J 0 - J 1 = (if b = 0 then 1 else 0) - (if a = 0 then 1 else 0)
  /-- Outside the right strand the values are zero or one. -/
  right : ∀ i ≤ N + 1, 0 ≤ J i + R i ∧ J i + R i ≤ 1
  /-- Outside the left strand the values are zero or one. -/
  left : ∀ i ≤ N + 1, 0 ≤ R i - J (k + i) ∧ R i - J (k + i) ≤ 1
  /-- In the squares the values are zero or one. -/
  square : ∀ i ≤ N + 1, 0 ≤ R i ∧ R i ≤ 1
  /-- Before the strip lies the basepoint. -/
  first : R 0 = 0
  /-- After the strip lies the basepoint. -/
  last : R (N + 1) = 0

variable {L k N a b : ℕ} {J R : ℕ → ℤ} (h : IsProfile L k N a b J R)

/-- The sum of the four values at the crossing `i` of the right strand. -/
def rightSum (J R : ℕ → ℤ) (i : ℕ) : ℤ :=
  J i + J (i + 1) + 2 * R i + 2 * R (i + 1)

/-- The sum of the four values at the crossing `k + i` of the left strand. -/
def leftSum (J R : ℕ → ℤ) (k i : ℕ) : ℤ :=
  2 * R i + 2 * R (i + 1) - J (k + i) - J (k + i + 1)

include h in
/-- The equations at the ends of the strip and of the circle. -/
theorem IsProfile.ends :
    (J 1 + R 1 ≥ 0 ∧ J 1 + R 1 ≤ 1) ∧ (R 1 - J (k + 1) ≥ 0 ∧ R 1 - J (k + 1) ≤ 1) ∧
    (R 1 ≥ 0 ∧ R 1 ≤ 1) ∧ J 0 ≥ 0 ∧ J k ≤ 0 ∧ J (N + 1) ≥ 0 ∧ J (k + (N + 1)) ≤ 0 ∧
    J k = J 1 + (if 1 ≤ a ∧ a < k then 1 else 0) - (if 1 ≤ b ∧ b < k then 1 else 0) ∧
    J (k + 1) = J 1 + (if 1 ≤ a ∧ a ≤ k then 1 else 0) - (if 1 ≤ b ∧ b ≤ k then 1 else 0) ∧
    J (N + 1) = J 1 + (if 1 ≤ a ∧ a ≤ N then 1 else 0) - (if 1 ≤ b ∧ b ≤ N then 1 else 0) ∧
    J (k + (N + 1)) = J 1 + (if 1 ≤ a ∧ a ≤ k + N then 1 else 0) -
      (if 1 ≤ b ∧ b ≤ k + N then 1 else 0) ∧
    J 0 = J 1 + (if 1 ≤ a then 1 else 0) - (if 1 ≤ b then 1 else 0) := by
  obtain ⟨h1, h2, h3, h4, h5, hf, hcl, hs, hr, hl, hq, h0, hN⟩ := h
  have r0 := hr 0 (by omega)
  have r1 := hr 1 (by omega)
  have rN := hr (N + 1) le_rfl
  have l0 := hl 0 (by omega)
  have l1 := hl 1 (by omega)
  have lN := hl (N + 1) le_rfl
  have q1 := hq 1 (by omega)
  have fk := hf k (by omega) (by omega)
  have fk1 := hf (k + 1) (by omega) (by omega)
  have fN := hf (N + 1) (by omega) (by omega)
  have fkN := hf (k + (N + 1)) (by omega) (by omega)
  have fL := hf L (by omega) le_rfl
  simp only [Nat.add_zero] at l0
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

include h in
/-- The values near the crossing `i` of the two strands. -/
theorem IsProfile.at_rung {i : ℕ} (hi : i ≤ N) :
    (J i + R i ≥ 0 ∧ J i + R i ≤ 1) ∧ (R i - J (k + i) ≥ 0 ∧ R i - J (k + i) ≤ 1) ∧
    (J (i + 1) + R (i + 1) ≥ 0 ∧ J (i + 1) + R (i + 1) ≤ 1) ∧
    (R (i + 1) - J (k + i + 1) ≥ 0 ∧ R (i + 1) - J (k + i + 1) ≤ 1) ∧
    (R i ≥ 0 ∧ R i ≤ 1) ∧ (R (i + 1) ≥ 0 ∧ R (i + 1) ≤ 1) ∧
    (1 ≤ i → J i = J 1 + (if 1 ≤ a ∧ a < i then 1 else 0) -
      (if 1 ≤ b ∧ b < i then 1 else 0)) ∧
    J (i + 1) = J 1 + (if 1 ≤ a ∧ a ≤ i then 1 else 0) - (if 1 ≤ b ∧ b ≤ i then 1 else 0) ∧
    J (k + i) = J 1 + (if 1 ≤ a ∧ a < k + i then 1 else 0) -
      (if 1 ≤ b ∧ b < k + i then 1 else 0) ∧
    J (k + i + 1) = J 1 + (if 1 ≤ a ∧ a ≤ k + i then 1 else 0) -
      (if 1 ≤ b ∧ b ≤ k + i then 1 else 0) := by
  obtain ⟨h1, h2, h3, h4, h5, hf, hcl, hs, hr, hl, hq, h0, hN⟩ := h
  have fi : 1 ≤ i → _ := fun e => hf i e (by omega)
  have fi' := hf (i + 1) (by omega) (by omega)
  have fk := hf (k + i) (by omega) (by omega)
  have fk' := hf (k + i + 1) (by omega) (by omega)
  exact ⟨hr i (by omega), hl i (by omega), hr (i + 1) (by omega), hl (i + 1) (by omega),
    hq i (by omega), hq (i + 1) (by omega), fi, by omega, fk, by omega⟩

include h in
/-- A profile leaving the first arc. -/
theorem IsProfile.cases_fst (ha : 1 ≤ a ∧ a ≤ k) (hb : b = 0 ∨ k < b) :
    (a ≤ N ∧ b = 0) ∨ (a = k ∧ k < b ∧ b ≤ k + N) := by
  have := h.lt_left
  have := h.ends
  omega

include h in
/-- A profile from the crossings of the second arc in the strip to those of the first. -/
theorem IsProfile.cases_cross (ha : a = 0 ∨ k < a ∧ a ≤ k + N) (hb : b = k ∨ 1 ≤ b ∧ b ≤ N) :
    (a = 0 ∧ b ≤ N ∧ 1 ≤ b) ∨ (k < a ∧ a ≤ k + N ∧ b = k) := by
  have := h.lt_left
  have := h.ends
  omega

include h in
/-- A profile that starts at a crossing of the strip and stays in the second arc. -/
theorem IsProfile.cases_outer (ha : a = 0 ∨ k < a ∧ a ≤ k + N) (hb : b = 0 ∨ k < b) :
    (a = 0 ∧ b = 0) ∨ (k < a ∧ a ≤ k + N ∧ k < b ∧ b ≤ k + N) := by
  have := h.lt_left
  have := h.ends
  omega

include h in
/-- A profile that stays in the first arc and ends at a crossing of the strip. -/
theorem IsProfile.cases_inner (ha : 1 ≤ a ∧ a ≤ k) (hb : b = k ∨ 1 ≤ b ∧ b ≤ N) :
    (a = k ∧ b = k) ∨ (1 ≤ a ∧ a ≤ N ∧ 1 ≤ b ∧ b ≤ N) := by
  have := h.lt_left
  have := h.ends
  omega

include h in
/-- A profile within the second arc does not jump along the first one. -/
theorem IsProfile.within_outer (ha : a = 0 ∨ k < a) (hb : b = 0 ∨ k < b) {i : ℕ} (h1 : 1 ≤ i)
    (hi : i ≤ k + 1) : J i = 0 := by
  have := h.lt_left
  have := h.lt_right
  have := h.ends
  have := h.formula i h1 (by omega)
  omega

include h in
/-- A profile from the second arc to the end of the first one. -/
theorem IsProfile.to_end (ha : a = 0 ∨ k < a) (hb : b = k) :
    (∀ i, 1 ≤ i → i ≤ k → J i = 0) ∧ J (k + 1) = -1 := by
  have := h.lt_left
  have := h.lt_right
  have := h.ends
  refine ⟨fun i h1 hi => ?_, by omega⟩
  have := h.formula i h1 (by omega)
  omega

include h in
/-- A profile from the second arc to the right strand. -/
theorem IsProfile.to_right {n : ℕ} (ha : a = 0 ∨ k < a) (hn : 1 ≤ n ∧ n ≤ N) (hb : b = n)
    {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ k + 1) : J i = if i ≤ n then 1 else 0 := by
  have := h.lt_left
  have := h.lt_right
  have := h.ends
  have := h.formula i h1 (by omega)
  split_ifs <;> omega

include h in
/-- From the first arc to the start of the circle the squares are filled. -/
theorem IsProfile.fst_right (ha : 1 ≤ a ∧ a ≤ N) (hb : b = 0) :
    (∀ i, 0 < i → i ≤ a → R i = 1) ∧
      leftSum J R k a + leftSum J R k 0 - 2 = rightSum J R a + rightSum J R 0 := by
  have h1 := h.lt_left
  have h2 := h.first
  have he := h.ends
  constructor
  · intro i hi hia
    have := h.at_rung (show i ≤ N by omega)
    omega
  · have := h.at_rung ha.2
    have := h.at_rung (show 0 ≤ N by omega)
    simp only [leftSum, rightSum, Nat.add_zero, Nat.zero_add] at *
    omega

include h in
/-- From the end of the first arc into the left strand the squares are filled. -/
theorem IsProfile.fst_left {n : ℕ} (ha : a = k) (hn : 1 ≤ n ∧ n ≤ N) (hb : b = k + n) :
    (∀ i, 0 < i → i ≤ n → R i = 1) ∧
      rightSum J R 0 + rightSum J R n - 2 = leftSum J R k 0 + leftSum J R k n := by
  have h1 := h.lt_left
  have h2 := h.first
  have he := h.ends
  constructor
  · intro i hi hia
    have := h.at_rung (show i ≤ N by omega)
    omega
  · have := h.at_rung hn.2
    have := h.at_rung (show 0 ≤ N by omega)
    simp only [leftSum, rightSum, Nat.add_zero, Nat.zero_add] at *
    omega

include h in
/-- Across the junction on the right the squares are empty. -/
theorem IsProfile.cross_right {n : ℕ} (ha : a = 0) (hn : 1 ≤ n ∧ n ≤ N) (hb : b = n) :
    (∀ i, 0 < i → i ≤ n → R i = 0) ∧
      leftSum J R k 0 + leftSum J R k n + 2 = rightSum J R 0 + rightSum J R n := by
  have h1 := h.lt_left
  have h2 := h.first
  have he := h.ends
  constructor
  · intro i hi hia
    have := h.at_rung (show i ≤ N by omega)
    omega
  · have := h.at_rung hn.2
    have := h.at_rung (show 0 ≤ N by omega)
    simp only [leftSum, rightSum, Nat.add_zero, Nat.zero_add] at *
    omega

include h in
/-- Across the junction on the left the squares are empty. -/
theorem IsProfile.cross_left {n : ℕ} (ha : a = k + n) (hn : 1 ≤ n ∧ n ≤ N) (hb : b = k) :
    (∀ i, 0 < i → i ≤ n → R i = 0) ∧
      rightSum J R n + rightSum J R 0 + 2 = leftSum J R k n + leftSum J R k 0 := by
  have h1 := h.lt_left
  have h2 := h.first
  have he := h.ends
  constructor
  · intro i hi hia
    have := h.at_rung (show i ≤ N by omega)
    omega
  · have := h.at_rung hn.2
    have := h.at_rung (show 0 ≤ N by omega)
    simp only [leftSum, rightSum, Nat.add_zero, Nat.zero_add] at *
    omega

include h in
/-- Along the left strand. -/
theorem IsProfile.outer {i j : ℕ} (ha : a = k + i) (hi : 1 ≤ i ∧ i ≤ N) (hj : 1 ≤ j ∧ j ≤ N)
    (hb : b = k + j) :
    (i ≤ j → ∀ l, i < l → l ≤ j → R l = 1) ∧ (j ≤ i → ∀ l, j < l → l ≤ i → R l = 0) ∧
      rightSum J R i + rightSum J R j =
        leftSum J R k i + leftSum J R k j + (if i < j then 2 else if j < i then -2 else 0) := by
  have h1 := h.lt_left
  have h2 := h.first
  have he := h.ends
  refine ⟨fun hij l hl hlj => ?_, fun hij l hl hlj => ?_, ?_⟩
  · have := h.at_rung (show l ≤ N by omega)
    omega
  · have := h.at_rung (show l ≤ N by omega)
    omega
  · have := h.at_rung hi.2
    have := h.at_rung hj.2
    simp only [leftSum, rightSum] at *
    rcases lt_trichotomy i j with hlt | heq | hgt
    · rw [if_pos hlt]; omega
    · subst heq; simp only [lt_irrefl, if_false]; omega
    · rw [if_neg (by omega), if_pos hgt]; omega

include h in
/-- Along the right strand. -/
theorem IsProfile.inner (ha : 1 ≤ a ∧ a ≤ N) (hb : 1 ≤ b ∧ b ≤ N) :
    (a ≤ b → ∀ l, a < l → l ≤ b → R l = 0) ∧ (b ≤ a → ∀ l, b < l → l ≤ a → R l = 1) ∧
      leftSum J R k a + leftSum J R k b =
        rightSum J R a + rightSum J R b + (if a < b then -2 else if b < a then 2 else 0) := by
  have h1 := h.lt_left
  have h2 := h.first
  have he := h.ends
  refine ⟨fun hij l hl hlj => ?_, fun hij l hl hlj => ?_, ?_⟩
  · have := h.at_rung (show l ≤ N by omega)
    omega
  · have := h.at_rung (show l ≤ N by omega)
    omega
  · have := h.at_rung ha.2
    have := h.at_rung hb.2
    simp only [leftSum, rightSum] at *
    rcases lt_trichotomy a b with hlt | heq | hgt
    · rw [if_pos hlt]; omega
    · subst heq; simp only [lt_irrefl, if_false]; omega
    · rw [if_neg (by omega), if_pos hgt]; omega

include h in
/-- At the start of the circle the two strands agree. -/
theorem IsProfile.fixed (hab : a = b) :
    leftSum J R k 0 = rightSum J R 0 := by
  have h1 := h.lt_left
  have h2 := h.first
  have he := h.ends
  have := h.at_rung (show 0 ≤ N by omega)
  simp only [leftSum, rightSum, Nat.add_zero, Nat.zero_add] at *
  omega

end FloerAnalysis.Gadget
