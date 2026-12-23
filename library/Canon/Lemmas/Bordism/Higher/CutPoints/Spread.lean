import Canon.Lemmas.Bordism.Higher.CutPoints.Bend
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Spreading ordered intervals to intervals of length two

Let `a_j < b_j` be the end points of ordered intervals `I_0 ≤ ⋯ ≤ I_k`.  The line is bent into the
open interval `(a_0, b_k)` at a rate so small that intervals of length two go into intervals
shorter than every `I_j`.  The points that go to the middles of the `I_j` are cut points `t_j`, and
the intervals `I_j` are joined to the `[t_j - 1, t_j + 1]` by intervals that the bent lines send
into `I_j`.

## Main definitions

* `HigherBord.IsOrderedIntervals a b`: the end points of ordered intervals.
* `HigherBord.boxBend a b τ`, `HigherBord.boxBendRate a b τ`, `HigherBord.boxUnbend a b τ`: the
  lines bent towards the box, with derivatives and inverses.
* `HigherBord.midCut a b`: the cut points.
* `HigherBord.leftEnd a b τ`, `HigherBord.rightEnd a b τ`: the intervals in between.
* `HigherBord.cutAt t τ`: the points in between for the intervals `[t_j - 1, t_j + 1]`.
-/

open scoped ContDiff

namespace HigherBord

noncomputable section

variable {k : ℕ}

/-- The end points of `k + 1` ordered intervals with non-empty interior. -/
structure IsOrderedIntervals (a b : Fin (k + 1) → ℝ) : Prop where
  /-- The intervals have non-empty interior. -/
  lt : ∀ j, a j < b j
  /-- The left end points are ordered. -/
  mono_left : Monotone a
  /-- The right end points are ordered. -/
  mono_right : Monotone b

variable (a b : Fin (k + 1) → ℝ) (τ : ℝ)

/-- The centre of the box spanned by the intervals. -/
def boxCentre : ℝ := (a 0 + b (Fin.last k)) / 2

/-- Half the length of the box spanned by the intervals. -/
def boxRadius : ℝ := (b (Fin.last k) - a 0) / 2

/-- The rate at which the line is bent into the box. -/
def boxRate : ℝ := (1 + boxCentre a b ^ 2 + ∑ j, (b (Fin.last k) - a 0) / (b j - a j))⁻¹

/-- The line bent towards the box, at the time `τ`. -/
def boxBend : ℝ → ℝ := bend τ (boxCentre a b) (boxRadius a b) (boxRate a b)

/-- The derivative of the bent line. -/
def boxBendRate : ℝ → ℝ := bendRate τ (boxRadius a b) (boxRate a b)

/-- The inverse of the bent line. -/
def boxUnbend : ℝ → ℝ := unbend τ (boxCentre a b) (boxRadius a b) (boxRate a b)

/-- The points that the line bent into the box sends to the middles of the intervals. -/
def midCut (j : Fin (k + 1)) : ℝ := boxUnbend a b 1 ((a j + b j) / 2)

/-- The left end points at the time `τ`. -/
def leftEnd (j : Fin (k + 1)) : ℝ :=
  boxUnbend a b τ ((1 - τ) * a j + τ * boxBend a b 1 (midCut a b j - 1))

/-- The right end points at the time `τ`. -/
def rightEnd (j : Fin (k + 1)) : ℝ :=
  boxUnbend a b τ ((1 - τ) * b j + τ * boxBend a b 1 (midCut a b j + 1))

variable {a b τ}

namespace IsOrderedIntervals

variable (h : IsOrderedIntervals a b)
include h

/-- The left end of the box is the lowest end point. -/
theorem left_le (j : Fin (k + 1)) : a 0 ≤ a j := h.mono_left (Fin.zero_le j)

/-- The right end of the box is the highest end point. -/
theorem le_right (j : Fin (k + 1)) : b j ≤ b (Fin.last k) := h.mono_right (Fin.le_last j)

/-- The box has positive length. -/
theorem boxRadius_pos : 0 < boxRadius a b := by
  have := (h.lt 0).trans_le (h.le_right 0)
  rw [boxRadius]
  linarith

/-- The terms of the sum in the rate are positive. -/
theorem div_pos (j : Fin (k + 1)) : 0 < (b (Fin.last k) - a 0) / (b j - a j) :=
  _root_.div_pos (by linarith [h.lt j, h.left_le j, h.le_right j]) (sub_pos.2 (h.lt j))

/-- The number that is inverted in the rate is positive. -/
theorem rate_inv_pos :
    0 < 1 + boxCentre a b ^ 2 + ∑ j, (b (Fin.last k) - a 0) / (b j - a j) :=
  add_pos_of_pos_of_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (h.div_pos j).le)

/-- The rate is positive. -/
theorem boxRate_pos : 0 < boxRate a b := inv_pos.2 h.rate_inv_pos

/-- The rate is small against the centre. -/
theorem boxRate_mul_lt : boxRate a b * |boxCentre a b| < 1 := by
  rw [boxRate, inv_mul_lt_one₀ h.rate_inv_pos]
  have h1 : 0 ≤ ∑ j, (b (Fin.last k) - a 0) / (b j - a j) :=
    Finset.sum_nonneg fun j _ => (h.div_pos j).le
  nlinarith [sq_abs (boxCentre a b), sq_nonneg (|boxCentre a b| - 1)]

/-- The rate is small against the lengths of the intervals. -/
theorem radius_mul_rate_le (j : Fin (k + 1)) :
    boxRadius a b * boxRate a b ≤ (b j - a j) / 2 := by
  rw [boxRate, ← div_eq_mul_inv, div_le_iff₀ h.rate_inv_pos]
  have h1 : (b (Fin.last k) - a 0) / (b j - a j) ≤
      ∑ j, (b (Fin.last k) - a 0) / (b j - a j) :=
    Finset.single_le_sum (f := fun j => (b (Fin.last k) - a 0) / (b j - a j))
      (fun j _ => (h.div_pos j).le) (Finset.mem_univ j)
  have h2 : (b j - a j) * ((b (Fin.last k) - a 0) / (b j - a j)) = b (Fin.last k) - a 0 :=
    mul_div_cancel₀ _ (sub_pos.2 (h.lt j)).ne'
  have h3 := sub_pos.2 (h.lt j)
  rw [boxRadius]
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, sq_nonneg (boxCentre a b),
    mul_nonneg h3.le (sq_nonneg (boxCentre a b))]

/-- The rate times the radius is at most one for intervals of length two. -/
theorem bendScale_le_one (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (h2 : b 0 - a 0 ≤ 2) :
    bendScale τ (boxRadius a b) (boxRate a b) ≤ 1 :=
  HigherBord.bendScale_le_one hτ ((h.radius_mul_rate_le 0).trans (by linarith))

/-- The bent line is increasing. -/
theorem strictMono_boxBend (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : StrictMono (boxBend a b τ) :=
  strictMono_bend hτ h.boxRadius_pos h.boxRate_pos

/-- The inverse undoes the bending. -/
theorem boxUnbend_boxBend (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    boxUnbend a b τ (boxBend a b τ x) = x :=
  unbend_bend hτ h.boxRadius_pos h.boxRate_pos x

omit h in
/-- Distances from the centre, read off from the ends of the box. -/
theorem abs_sub_boxCentre_le {y : ℝ} :
    |y - boxCentre a b| ≤ boxRadius a b ↔ a 0 ≤ y ∧ y ≤ b (Fin.last k) := by
  rw [abs_le, boxCentre, boxRadius]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

omit h in
/-- Distances from the centre, read off from the ends of the box. -/
theorem abs_sub_boxCentre_lt {y : ℝ} :
    |y - boxCentre a b| < boxRadius a b ↔ a 0 < y ∧ y < b (Fin.last k) := by
  rw [abs_lt, boxCentre, boxRadius]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The line bent at time one lies in the open box. -/
theorem boxBend_one_mem (x : ℝ) : a 0 < boxBend a b 1 x ∧ boxBend a b 1 x < b (Fin.last k) :=
  abs_sub_boxCentre_lt.1 (abs_bend_one_sub_lt h.boxRadius_pos h.boxRate_pos x)

/-- On the box the inverse is a right inverse of the bending. -/
theorem boxBend_boxUnbend (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {y : ℝ}
    (hy : a 0 ≤ y ∧ y ≤ b (Fin.last k)) (hy1 : τ = 1 → a 0 < y ∧ y < b (Fin.last k)) :
    boxBend a b τ (boxUnbend a b τ y) = y :=
  bend_unbend hτ h.boxRadius_pos h.boxRate_pos h.boxRate_mul_lt (abs_sub_boxCentre_le.2 hy)
    fun h1 => abs_sub_boxCentre_lt.2 (hy1 h1)

/-- The cut points go to the middles of the intervals. -/
theorem boxBend_midCut (j : Fin (k + 1)) : boxBend a b 1 (midCut a b j) = (a j + b j) / 2 := by
  have h1 : a 0 < (a j + b j) / 2 ∧ (a j + b j) / 2 < b (Fin.last k) :=
    ⟨by linarith [h.lt j, h.left_le j], by linarith [h.lt j, h.le_right j]⟩
  exact h.boxBend_boxUnbend (Set.right_mem_Icc.2 zero_le_one) ⟨h1.1.le, h1.2.le⟩ fun _ => h1

/-- The cut points are ordered. -/
theorem monotone_midCut : Monotone (midCut a b) := fun i j hij =>
  (h.strictMono_boxBend (Set.right_mem_Icc.2 zero_le_one)).le_iff_le.1 (by
    rw [h.boxBend_midCut, h.boxBend_midCut]
    linarith [h.mono_left hij, h.mono_right hij])

/-- The interval of length two about a cut point goes into the given interval. -/
theorem le_boxBend_midCut_sub (j : Fin (k + 1)) : a j ≤ boxBend a b 1 (midCut a b j - 1) := by
  have h1 := le_bend_sub (c := boxCentre a b) (Set.right_mem_Icc.2 zero_le_one) h.boxRadius_pos
    h.boxRate_pos (midCut a b j) zero_le_one
  have h2 := h.boxBend_midCut j
  have h3 := h.radius_mul_rate_le j
  rw [boxBend] at h2 ⊢
  rw [h2, bendScale] at h1
  linarith

/-- The interval of length two about a cut point goes into the given interval. -/
theorem boxBend_midCut_add_le (j : Fin (k + 1)) : boxBend a b 1 (midCut a b j + 1) ≤ b j := by
  have h1 := bend_add_le (c := boxCentre a b) (Set.right_mem_Icc.2 zero_le_one) h.boxRadius_pos
    h.boxRate_pos (midCut a b j) zero_le_one
  have h2 := h.boxBend_midCut j
  have h3 := h.radius_mul_rate_le j
  rw [boxBend] at h2 ⊢
  rw [h2, bendScale] at h1
  linarith

omit h in
/-- A point between two points of the box, the second one inside, lies where the line can be
unbent. -/
theorem mix_mem (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {y z : ℝ}
    (hy : a 0 ≤ y ∧ y ≤ b (Fin.last k)) (hz : a 0 < z ∧ z < b (Fin.last k)) :
    (a 0 ≤ (1 - τ) * y + τ * z ∧ (1 - τ) * y + τ * z ≤ b (Fin.last k)) ∧
      (τ = 1 → a 0 < (1 - τ) * y + τ * z ∧ (1 - τ) * y + τ * z < b (Fin.last k)) := by
  have h0 := hτ.1
  have h1 := sub_nonneg.2 hτ.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · nlinarith [mul_nonneg h1 (sub_nonneg.2 hy.1), mul_nonneg h0 (sub_nonneg.2 hz.1.le)]
  · nlinarith [mul_nonneg h1 (sub_nonneg.2 hy.2), mul_nonneg h0 (sub_nonneg.2 hz.2.le)]
  · rintro rfl
    simpa using hz

/-- A point between two points of the box, the second one inside, is sent back by the inverse. -/
theorem boxBend_boxUnbend_mix (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {y z : ℝ}
    (hy : a 0 ≤ y ∧ y ≤ b (Fin.last k)) (hz : a 0 < z ∧ z < b (Fin.last k)) :
    boxBend a b τ (boxUnbend a b τ ((1 - τ) * y + τ * z)) = (1 - τ) * y + τ * z :=
  h.boxBend_boxUnbend hτ (mix_mem hτ hy hz).1 (mix_mem hτ hy hz).2

/-- The image of a left end point. -/
theorem boxBend_leftEnd (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (j : Fin (k + 1)) :
    boxBend a b τ (leftEnd a b τ j) = (1 - τ) * a j + τ * boxBend a b 1 (midCut a b j - 1) :=
  h.boxBend_boxUnbend_mix hτ ⟨h.left_le j, (h.lt j).le.trans (h.le_right j)⟩ (h.boxBend_one_mem _)

/-- The image of a right end point. -/
theorem boxBend_rightEnd (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (j : Fin (k + 1)) :
    boxBend a b τ (rightEnd a b τ j) = (1 - τ) * b j + τ * boxBend a b 1 (midCut a b j + 1) :=
  h.boxBend_boxUnbend_mix hτ ⟨(h.left_le j).trans (h.lt j).le, h.le_right j⟩ (h.boxBend_one_mem _)

/-- The bent line sends the intervals in between into the given intervals. -/
theorem le_boxBend_leftEnd (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (j : Fin (k + 1)) :
    a j ≤ boxBend a b τ (leftEnd a b τ j) := by
  rw [h.boxBend_leftEnd hτ]
  nlinarith [mul_nonneg hτ.1 (sub_nonneg.2 (h.le_boxBend_midCut_sub j))]

/-- The bent line sends the intervals in between into the given intervals. -/
theorem boxBend_rightEnd_le (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (j : Fin (k + 1)) :
    boxBend a b τ (rightEnd a b τ j) ≤ b j := by
  rw [h.boxBend_rightEnd hτ]
  nlinarith [mul_nonneg hτ.1 (sub_nonneg.2 (h.boxBend_midCut_add_le j))]

/-- The intervals in between are ordered. -/
theorem isOrderedIntervals_ends (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    IsOrderedIntervals (leftEnd a b τ) (rightEnd a b τ) := by
  have hm := h.strictMono_boxBend hτ
  have h1 := (h.strictMono_boxBend (Set.right_mem_Icc.2 (zero_le_one (α := ℝ)))).monotone
  have hτ' := sub_nonneg.2 hτ.2
  refine ⟨fun j => hm.lt_iff_lt.1 ?_, fun i j hij => hm.le_iff_le.1 ?_,
    fun i j hij => hm.le_iff_le.1 ?_⟩
  · rw [h.boxBend_leftEnd hτ, h.boxBend_rightEnd hτ]
    have h2 : boxBend a b 1 (midCut a b j - 1) < boxBend a b 1 (midCut a b j + 1) :=
      h.strictMono_boxBend (Set.right_mem_Icc.2 zero_le_one) (by linarith)
    rcases hτ.1.eq_or_lt with rfl | h0
    · simpa using h.lt j
    · nlinarith [mul_pos h0 (sub_pos.2 h2), mul_nonneg hτ' (sub_nonneg.2 (h.lt j).le)]
  · rw [h.boxBend_leftEnd hτ, h.boxBend_leftEnd hτ]
    exact add_le_add (mul_le_mul_of_nonneg_left (h.mono_left hij) hτ')
      (mul_le_mul_of_nonneg_left (h1 (sub_le_sub_right (h.monotone_midCut hij) 1)) hτ.1)
  · rw [h.boxBend_rightEnd hτ, h.boxBend_rightEnd hτ]
    exact add_le_add (mul_le_mul_of_nonneg_left (h.mono_right hij) hτ')
      (mul_le_mul_of_nonneg_left (h1 (add_le_add_left (h.monotone_midCut hij) 1)) hτ.1)

/-- At time one the left end points are one below the cut points. -/
theorem leftEnd_one (j : Fin (k + 1)) : leftEnd a b 1 j = midCut a b j - 1 := by
  rw [leftEnd, sub_self, zero_mul, zero_add, one_mul,
    h.boxUnbend_boxBend (Set.right_mem_Icc.2 zero_le_one)]

/-- At time one the right end points are one above the cut points. -/
theorem rightEnd_one (j : Fin (k + 1)) : rightEnd a b 1 j = midCut a b j + 1 := by
  rw [rightEnd, sub_self, zero_mul, zero_add, one_mul,
    h.boxUnbend_boxBend (Set.right_mem_Icc.2 zero_le_one)]

end IsOrderedIntervals

/-- At time zero the line is not bent. -/
@[simp]
theorem boxBend_zero (x : ℝ) : boxBend a b 0 x = x := bend_zero x

/-- At time zero the derivative is one. -/
@[simp]
theorem boxBendRate_zero (x : ℝ) : boxBendRate a b 0 x = 1 := bendRate_zero x

/-- At time zero the left end points are the given ones. -/
@[simp]
theorem leftEnd_zero (j : Fin (k + 1)) : leftEnd a b 0 j = a j := by simp [leftEnd, boxUnbend]

/-- At time zero the right end points are the given ones. -/
@[simp]
theorem rightEnd_zero (j : Fin (k + 1)) : rightEnd a b 0 j = b j := by simp [rightEnd, boxUnbend]

/-- The point between a cut point `t_j` and the cut point of the interval `[t_j - 1, t_j + 1]`, at
the time `τ`. -/
def cutAt (t : Fin (k + 1) → ℝ) (τ : ℝ) (j : Fin (k + 1)) : ℝ :=
  boxUnbend (fun j => t j - 1) (fun j => t j + 1) τ (t j)

/-- At time zero the points are the given cut points. -/
@[simp]
theorem cutAt_zero (t : Fin (k + 1) → ℝ) (j : Fin (k + 1)) : cutAt t 0 j = t j := by
  simp [cutAt, boxUnbend]

/-- At time one the points are the cut points of the intervals of length two. -/
theorem cutAt_one (t : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    cutAt t 1 j = midCut (fun j => t j - 1) (fun j => t j + 1) j := by
  rw [cutAt, midCut]
  congr 1
  ring

section Cuts

variable {t : Fin (k + 1) → ℝ} (h : Monotone t)
include h

/-- The intervals of length two about ordered points are ordered. -/
theorem isOrderedIntervals_of_monotone :
    IsOrderedIntervals (fun j => t j - 1) (fun j => t j + 1) :=
  ⟨fun j => by linarith, fun _ _ hij => sub_le_sub_right (h hij) 1,
    fun _ _ hij => add_le_add_left (h hij) 1⟩

/-- The bent line sends the points in between to the given cut points. -/
theorem boxBend_cutAt (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (j : Fin (k + 1)) :
    boxBend (fun j => t j - 1) (fun j => t j + 1) τ (cutAt t τ j) = t j := by
  have h1 : t 0 - 1 < t j ∧ t j < t (Fin.last k) + 1 :=
    ⟨by linarith [h (Fin.zero_le j)], by linarith [h (Fin.le_last j)]⟩
  exact (isOrderedIntervals_of_monotone h).boxBend_boxUnbend hτ ⟨h1.1.le, h1.2.le⟩ fun _ => h1

/-- The points in between are ordered. -/
theorem monotone_cutAt (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : Monotone (cutAt t τ) := fun i j hij =>
  ((isOrderedIntervals_of_monotone h).strictMono_boxBend hτ).le_iff_le.1 (by
    rw [boxBend_cutAt h hτ, boxBend_cutAt h hτ]
    exact h hij)

/-- The bent line sends the points at distance at most one above a point in between to points at
distance at most one above the cut point. -/
theorem boxBend_le_of_le_cutAt (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {j : Fin (k + 1)} {x : ℝ}
    (hx : x ≤ cutAt t τ j + 1) :
    boxBend (fun j => t j - 1) (fun j => t j + 1) τ x ≤ t j + 1 := by
  have ho := isOrderedIntervals_of_monotone h
  have h1 := bend_add_le (c := boxCentre (fun j => t j - 1) fun j => t j + 1) hτ ho.boxRadius_pos
    ho.boxRate_pos (cutAt t τ j) zero_le_one
  have h2 := boxBend_cutAt h hτ j
  have h3 := ho.bendScale_le_one hτ (by linarith)
  refine ((ho.strictMono_boxBend hτ).monotone hx).trans ?_
  rw [boxBend] at h2 ⊢
  rw [h2] at h1
  linarith

/-- The bent line sends the points at distance at most one below a point in between to points at
distance at most one below the cut point. -/
theorem le_boxBend_of_cutAt_le (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {j : Fin (k + 1)} {x : ℝ}
    (hx : cutAt t τ j - 1 ≤ x) :
    t j - 1 ≤ boxBend (fun j => t j - 1) (fun j => t j + 1) τ x := by
  have ho := isOrderedIntervals_of_monotone h
  have h1 := le_bend_sub (c := boxCentre (fun j => t j - 1) fun j => t j + 1) hτ ho.boxRadius_pos
    ho.boxRate_pos (cutAt t τ j) zero_le_one
  have h2 := boxBend_cutAt h hτ j
  have h3 := ho.bendScale_le_one hτ (by linarith)
  refine le_trans ?_ ((ho.strictMono_boxBend hτ).monotone hx)
  rw [boxBend] at h2 ⊢
  rw [h2] at h1
  linarith

end Cuts

end

end HigherBord
