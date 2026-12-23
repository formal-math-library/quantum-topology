/-
The coloured state sum of a curl.
-/
import Canon.Lemmas.ColoredJones.Tail.LocalRaising
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.Int.Interval

/-!
# The curl identity

A crossing whose darts `3` and `0` are the ends of one arc with three quarter turns is a curl.
Summing its weight over the count on the arc gives a power of `η` and `A`: the raising identity
telescopes along the arc and leaves a recursion in the count at the free darts.

## Main results

* `ColoredJones.Tail.kinkSum_eq`.
-/

open Finset PowerSeries

namespace ColoredJones.Tail

variable {R : Type*} [CommRing R]

/-- The state sum of a curl with the count `x` at the dart `2`. -/
noncomputable def kinkSum (η A : Rˣ) (φ : PowerSeries ℤ →+* R) (N : ℕ) (x : ℤ) : R :=
  ∑ y ∈ Icc (0 : ℤ) N, ((η ^ (3 * (2 * y - N)) : Rˣ) : R) *
    crossingWeight η A φ N (N - y) (N - x) x y

variable {η A : Rˣ} {φ : PowerSeries ℤ →+* R} {N : ℕ}

/-- The curl with the count `0` has a single state. -/
theorem kinkSum_zero :
    kinkSum η A φ N 0 = ((η ^ (-3 * (N : ℤ)) * A ^ (-((N : ℤ) ^ 2)) : Rˣ) : R) := by
  rw [kinkSum, sum_eq_single (0 : ℤ) (fun y _ hy => ?_) fun h => absurd (by simp) h]
  · have hQ : φ (qPochhammerSelf X N) * φ (invOfUnit (qPochhammerSelf X N) 1) = 1 := by
      rw [← map_mul, Diagram.PD.qPochhammerSelf_X_mul_invOfUnit, map_one]
    have h0 : φ (qPochhammerSelf X 0) * φ (invOfUnit (qPochhammerSelf X 0) 1) = 1 := by
      rw [← map_mul, Diagram.PD.qPochhammerSelf_X_mul_invOfUnit, map_one]
    have h1 : φ (qPochhammerSelf X 0) = 1 := by simp [qPochhammerSelf]
    rw [h1, one_mul] at h0
    simp only [crossingWeight, qNum, qDen, nonnegOne, sub_zero, add_zero, sub_self, lt_self_iff_false,
      if_false, Int.natCast_nonneg, not_lt.2, Int.toNat_natCast, Int.toNat_zero, h1, h0, mul_one,
      one_mul, mul_zero, zpow_zero]
    rw [← map_mul, Diagram.PD.qPochhammerSelf_X_mul_invOfUnit, map_one, mul_one,
      ← Units.val_mul]
    congr 2 <;> ring_nf
  · by_contra hne
    obtain ⟨⟨h₁, -⟩, -, -, -, h₂⟩ :=
      le_of_crossingWeight_ne_zero (right_ne_zero_of_mul hne)
    rename_i hy'
    simp only [mem_Icc] at hy'
    omega

/-- The recursion in the count at the free darts. -/
theorem kinkSum_succ (hη : (η : R) ^ 4 = -(A : R) ^ 2)
    (hq : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) {x : ℤ} (hx₁ : 1 ≤ x) (hx₂ : x ≤ N) :
    kinkSum η A φ N x = ((η ^ (-2 : ℤ) : Rˣ) : R) * kinkSum η A φ N (x - 1) := by
  have h4 : ((η ^ (4 : ℤ) : Rˣ) : R) = -((A ^ (2 : ℤ) : Rˣ) : R) := by
    rw [zpow_ofNat, zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hη]
  have hneg : ∀ a b : ℤ, ((η ^ (4 + a) * A ^ (b - 2) : Rˣ) : R) =
      -((η ^ a * A ^ b : Rˣ) : R) := by
    intro a b
    have : ((A ^ (2 : ℤ) : Rˣ) : R) * ((A ^ (-2 : ℤ) : Rˣ) : R) = 1 := by
      rw [← Units.val_mul, ← zpow_add]
      simp
    rw [sub_eq_add_neg, zpow_add, zpow_add]
    push_cast
    rw [h4]
    linear_combination -((η ^ a : Rˣ) : R) * ((A ^ b : Rˣ) : R) * this
  set r : ℤ → Rˣ := fun z => raisingRatio η A N 1 z with hr
  set c₂ : R := (r (N - x + 1) : R) with hc₂
  set c₃ : R := (r x : R) * c₂ with hc₃
  set g : ℤ → R := fun y => ((η ^ (3 * (2 * y - N)) : Rˣ) : R) * raisingFactor A N y * c₃ *
    crossingWeight η A φ N (N - y) (N - x + 1) x (y - 1) with hg
  have hterm : ∀ y : ℤ, ((η ^ (3 * (2 * y - N)) : Rˣ) : R) *
      (raisingFactor A N (N - x + 1) * crossingWeight η A φ N (N - y) (N - x) x y +
        c₂ * raisingFactor A N x * crossingWeight η A φ N (N - y) (N - (x - 1)) (x - 1) y) =
      -(g y - g (y + 1)) := by
    intro y
    set c₀ : R := (r y : R) * c₃ with hc₀
    have h₁ : (1 : R) = (r (N - y) : R) * c₀ := by
      rw [hc₀, hc₃, hc₂, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
        show r (N - y) * (r y * (r x * r (N - x + 1))) = η ^ (4 + 4 : ℤ) * A ^ (-4 : ℤ) by
          simp only [hr, raisingRatio_eq, zpow_mul_zpow_mul]
          rw [mul_comm]
          congr 2
          ring]
      have := hneg 4 (-2)
      rw [show ((-2 : ℤ) - 2) = -4 by norm_num] at this
      rw [this, Units.val_mul, h4, neg_mul, neg_neg, ← Units.val_mul, ← zpow_add]
      simp
    have key := crossingWeight_raising (η := η) hη hq N (m₀ := (N : ℤ) - y)
      (m₁ := (N : ℤ) - x + 1) (m₂ := x) (m₃ := y) (by ring) (c₀ := c₀) (c₁ := 1) (c₂ := c₂)
      (c₃ := c₃) h₁ (by rw [mul_one]) rfl
    rw [add_sub_cancel_right] at key
    have hT := turn_mul_raisingFactor η A N 3 (y + 1)
    rw [add_sub_cancel_right, show (N : ℤ) - (y + 1) + 1 = N - y by ring,
      show (2 : ℤ) * 3 = 4 + 2 by norm_num,
      show 2 * ((N : ℤ) - 2 * (y + 1) + 1) = 2 * ((N : ℤ) - 2 * y) - 2 by ring, hneg,
      show ((η ^ (2 : ℤ) * A ^ (2 * ((N : ℤ) - 2 * y)) : Rˣ) : R) = (r y : R) by
        simp only [hr, raisingRatio]
        norm_num] at hT
    simp only [hg, hc₀] at key ⊢
    rw [show (N : ℤ) - y - 1 = N - (y + 1) by ring] at key
    rw [show y + 1 - 1 = y by ring, show (N : ℤ) - (x - 1) = N - x + 1 by ring]
    linear_combination ((η ^ (3 * (2 * y - N)) : Rˣ) : R) * key -
      c₃ * crossingWeight η A φ N ((N : ℤ) - (y + 1)) (N - x + 1) x y * hT
  have hsum : ∑ y ∈ Icc (0 : ℤ) N, ((η ^ (3 * (2 * y - N)) : Rˣ) : R) *
      (raisingFactor A N (N - x + 1) * crossingWeight η A φ N (N - y) (N - x) x y +
        c₂ * raisingFactor A N x * crossingWeight η A φ N (N - y) (N - (x - 1)) (x - 1) y) =
      0 := by
    rw [sum_congr rfl fun y _ => hterm y, sum_neg_distrib, sum_sub_distrib]
    have hshift : ∑ y ∈ Icc (0 : ℤ) N, g (y + 1) = ∑ y ∈ Icc (1 : ℤ) (N + 1), g y :=
      sum_nbij' (· + 1) (· - 1) (fun y hy => by simp at hy ⊢; omega)
        (fun y hy => by simp at hy ⊢; omega) (fun y _ => by simp) (fun y _ => by simp)
        fun y _ => rfl
    have h₀ : g 0 = 0 := by simp [hg, raisingFactor_zero]
    have h₁ : g ((N : ℤ) + 1) = 0 := by simp [hg, raisingFactor_top]
    have e₀ : ∑ y ∈ Icc (0 : ℤ) N, g y = ∑ y ∈ Icc (1 : ℤ) N, g y := by
      refine (sum_subset (fun y hy => ?_) fun y hy hy' => ?_).symm
      · simp only [mem_Icc] at hy ⊢
        omega
      · obtain rfl : y = 0 := by simp at hy hy'; omega
        exact h₀
    have e₁ : ∑ y ∈ Icc (1 : ℤ) (N + 1), g y = ∑ y ∈ Icc (1 : ℤ) N, g y := by
      refine (sum_subset (fun y hy => ?_) fun y hy hy' => ?_).symm
      · simp only [mem_Icc] at hy ⊢
        omega
      · obtain rfl : y = (N : ℤ) + 1 := by simp at hy hy'; omega
        exact h₁
    rw [hshift, e₀, e₁, sub_self, neg_zero]
  have hsum' : raisingFactor A N (N - x + 1) * kinkSum η A φ N x +
      c₂ * raisingFactor A N x * kinkSum η A φ N (x - 1) = 0 := by
    rw [← hsum, kinkSum, kinkSum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by rw [show (N : ℤ) - (x - 1) = N - x + 1 by ring]; ring
  have hc : c₂ * raisingFactor A N x =
      -(((η ^ (-2 : ℤ) : Rˣ) : R) * raisingFactor A N (N - x + 1)) := by
    rw [raisingFactor_reflect A N x, ← mul_assoc, hc₂, ← Units.val_mul,
      show r (N - x + 1) * A ^ (2 * ((N : ℤ) - 2 * x + 1)) = η ^ (4 + -2 : ℤ) * A ^ ((0 : ℤ) - 2) by
        simp only [hr, raisingRatio, mul_assoc, ← zpow_add]
        congr 2
        ring, hneg]
    simp
  rw [hc] at hsum'
  refine (isUnit_raisingFactor hq N ((N : ℤ) - x + 1) (by omega) (by omega)).mul_left_cancel ?_
  linear_combination hsum'

/-- **The curl is a power of `η` and `A`.** -/
theorem kinkSum_eq (hη : (η : R) ^ 4 = -(A : R) ^ 2)
    (hq : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) {x : ℤ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ N) :
    kinkSum η A φ N x =
      ((η ^ (-2 * x - 3 * (N : ℤ)) * A ^ (-((N : ℤ) ^ 2)) : Rˣ) : R) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = k := ⟨x.toNat, by omega⟩
  clear hx₀
  induction k with
  | zero =>
    rw [Nat.cast_zero, kinkSum_zero]
    congr 3
    ring
  | succ k ih =>
    rw [kinkSum_succ hη hq (by omega) hx₁, show ((k + 1 : ℕ) : ℤ) - 1 = k by omega,
      ih (by omega), ← Units.val_mul, ← mul_assoc, ← zpow_add]
    congr 3
    push_cast
    ring

end ColoredJones.Tail
