/-
The states at a leftmost minimum of a bordered knot diagram.
-/
import Canon.Lemmas.BorderedKnot.SliceProduct

/-!
# States at a leftmost minimum

For a minimum joining the first two points the states of interest on the left of an element
contain the interval `1` and not `0`.  Once the elements with weight at both of the first two
points are dropped, whether a weight vanishes no longer depends on its values there.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.SlicePure.vanishes_congr_high`: vanishing depends on the later points only.
* `BorderedKnot.SlicePure.Lost.comp`, `BorderedKnot.SlicePure.Lost.raise`: the dropped elements
  form an ideal closed under the derivatives.
-/

namespace BorderedKnot.SlicePure

open SliceState

/-- The left state contains the interval `1` and not `0`. -/
def LeftLifted (p : SlicePure) : Prop :=
  0 ∉ p.left ∧ 1 ∈ p.left

/-- The element is dropped: its weight vanishes or is positive at both of the first two points. -/
def Lost (n : ℕ) (p : SlicePure) : Prop :=
  Vanishes n p.left p.right p.weight ∨ (1 ≤ p.weight 1 ∧ 1 ≤ p.weight 2)

variable {n : ℕ} {p q : SlicePure}

/-- The counts at the first two points. -/
theorem LeftLifted.gap_eq (hl : LeftLifted p) (hp : IsPure n p) :
    countFrom p.left 1 - countFrom p.right 1 = ind p.right 0 ∧
      countFrom p.left 2 - countFrom p.right 2 = ind p.right 0 + ind p.right 1 - 1 := by
  have h1 := countFrom_eq_succ_add_ind p.left 0
  have h2 := countFrom_eq_succ_add_ind p.left 1
  have h3 := countFrom_eq_succ_add_ind p.right 0
  have h4 := countFrom_eq_succ_add_ind p.right 1
  have h5 : countFrom p.left 0 = countFrom p.right 0 := by
    rw [countFrom_zero, countFrom_zero, hp.card_eq]
  simp only [show ind p.left 0 = 0 from if_neg hl.1, show ind p.left 1 = 1 from if_pos hl.2,
    show 0 + 1 = 1 from rfl, show 1 + 1 = 2 from rfl] at h1 h2 h3 h4
  omega

/-- A run along which a weight free at one of the first two points vanishes avoids both. -/
theorem LeftLifted.two_le_of_run (hl : LeftLifted p) (hp : IsPure n p)
    (h0 : p.weight 1 = 0 ∨ p.weight 2 = 0) {i j : ℕ} (hij : i < j)
    (hi : i ∉ p.left ∩ p.right) (hj : j ∉ p.left ∩ p.right)
    (hW : ∀ t, i < t → t ≤ j → countFrom p.left t = countFrom p.right t ∧ 2 ≤ p.weight t) :
    2 ≤ i := by
  obtain ⟨g1, g2⟩ := hl.gap_eq hp
  have b1 := hp.min_le 1
  have b2 := hp.min_le 2
  rw [g1] at b1
  rw [g2] at b2
  by_contra hlt
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · obtain ⟨e1, w1⟩ := hW 1 (by omega) (by omega)
    have hw2 : p.weight 2 = 0 := by omega
    obtain rfl : j = 1 := by
      by_contra hj1
      have := (hW 2 (by omega) (by omega)).2
      omega
    have h1 : 1 ∉ p.right := fun h => hj (Finset.mem_inter.2 ⟨hl.2, h⟩)
    have h00 : ind p.right 0 = 0 := by omega
    rw [h00, show ind p.right 1 = 0 from if_neg h1, hw2] at b2
    simp at b2
  · obtain ⟨e2, w2⟩ := hW 2 (by omega) (by omega)
    have hw1 : p.weight 1 = 0 := by omega
    have h1 : 1 ∉ p.right := fun h => hi (Finset.mem_inter.2 ⟨hl.2, h⟩)
    have h00 : ind p.right 0 = 0 := by
      have := abs_le.1 b1
      omega
    have h11 : ind p.right 1 = 0 := if_neg h1
    omega

/-- Vanishing of weights free at one of the first two points depends on the later points only. -/
theorem vanishes_congr_high (hl : LeftLifted p) (hp : IsPure n p) (hq : IsPure n q)
    (hleft : q.left = p.left) (hright : q.right = p.right)
    (h0 : p.weight 1 = 0 ∨ p.weight 2 = 0) (h0' : q.weight 1 = 0 ∨ q.weight 2 = 0)
    (hW : ∀ t, 3 ≤ t → q.weight t = p.weight t) :
    Vanishes n q.left q.right q.weight ↔ Vanishes n p.left p.right p.weight := by
  have hl' : LeftLifted q := by unfold LeftLifted; rw [hleft]; exact hl
  constructor
  · rintro (hc | ⟨i, j, hij, hjn, hi, hj, h⟩)
    · exact Or.inl (hleft ▸ hright ▸ hc)
    · have h2 := hl'.two_le_of_run hq h0' hij hi hj h
      rw [hleft, hright] at hi hj
      refine Or.inr ⟨i, j, hij, hjn, hi, hj, fun t ht ht' => ?_⟩
      rw [← hleft, ← hright, ← hW t (by omega)]
      exact h t ht ht'
  · rintro (hc | ⟨i, j, hij, hjn, hi, hj, h⟩)
    · exact Or.inl (hleft.symm ▸ hright.symm ▸ hc)
    · have h2 := hl.two_le_of_run hp h0 hij hi hj h
      rw [hleft, hright]
      refine Or.inr ⟨i, j, hij, hjn, hi, hj, fun t ht ht' => ?_⟩
      rw [hW t (by omega)]
      exact h t ht ht'

/-- The composite of a dropped element with a further one is dropped. -/
theorem Lost.comp (hp : IsPure n p) (hq : IsPure n q) (h : p.right = q.left) (J : Finset ℕ)
    (hd : Lost n p) :
    Lost n ⟨p.left, q.right, fun t => p.weight t + q.weight t, J⟩ := by
  rcases hd with hd | hd
  · exact Or.inl (vanishes_comp_left hp hq h hd)
  · refine Or.inr ?_
    show 1 ≤ p.weight 1 + q.weight 1 ∧ 1 ≤ p.weight 2 + q.weight 2
    omega

/-- The composite with a vanishing further element is dropped. -/
theorem lost_comp_of_vanishes (hp : IsPure n p) (hq : IsPure n q) (h : p.right = q.left)
    (J : Finset ℕ) (hv : Vanishes n q.left q.right q.weight) :
    Lost n ⟨p.left, q.right, fun t => p.weight t + q.weight t, J⟩ :=
  Or.inl (vanishes_comp_right hp hq h hv)

/-- Raising the weight of a dropped element keeps it dropped. -/
theorem Lost.raise (hp : IsPure n p) (j : ℕ) (J : Finset ℕ) (hd : Lost n p) :
    Lost n ⟨p.left, p.right, SlicePure.raise j p.weight, J⟩ := by
  rcases hd with hd | hd
  · exact Or.inl (hd.add_right (z := p.right) (W' := fun t => if t = j then 2 else 0)
      hp.left_le hp.right_le hp.card_eq hp.min_le fun t => by simp; split <;> omega)
  · exact Or.inr ⟨by simp only [SlicePure.raise]; omega, by simp only [SlicePure.raise]; omega⟩

end BorderedKnot.SlicePure
