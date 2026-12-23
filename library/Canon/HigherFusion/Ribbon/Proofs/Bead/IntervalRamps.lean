import Canon.HigherFusion.Ribbon.Proofs.Bead.LineHeights
import Mathlib.Analysis.Convex.Mul
import Mathlib.Topology.Order.ProjIcc

/-!
# Ramps through the ends of intervals

The ends of ordered disjoint intervals are knots, and the function affine between given values at
the knots is a sum of ramps.  The values may repeat: with the zones of a chain as values it is
the standard height of that chain.

## Main definitions

* `HigherFusion.Bead.rampSum N x y`: the function.
* `HigherFusion.Bead.intervalKnot lo hi`: the knots of intervals.
* `HigherFusion.Bead.standardLo m`, `HigherFusion.Bead.standardHi m`: standard intervals.
* `HigherFusion.Bead.chainHeight n`: the standard height of a chain.

## Main results

* `HigherFusion.Bead.isLineHeight_chainHeight`: the standard height is a height of its chain.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace HigherFusion.Bead

/-- The ramp from zero at `a` to one at `b`. -/
def unitRamp (a b t : ℝ) : ℝ :=
  max 0 (min 1 ((t - a) / (b - a)))

/-- The sum of ramps with given values at the knots, constant outside them. -/
def rampSum (N : ℕ) (x y : ℕ → ℝ) (t : ℝ) : ℝ :=
  y 0 + ∑ k ∈ Finset.range N, (y (k + 1) - y k) * unitRamp (x k) (x (k + 1)) t

variable {a b : ℝ}

/-- A ramp is monotone. -/
theorem monotone_unitRamp (h : a < b) : Monotone (unitRamp a b) := fun _ _ ht ↦
  max_le_max le_rfl (min_le_min le_rfl (by gcongr))

/-- Before its start a ramp is zero. -/
theorem unitRamp_of_le (h : a < b) {t : ℝ} (ht : t ≤ a) : unitRamp a b t = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht)
    (sub_pos.2 h).le))

/-- After its end a ramp is one. -/
theorem unitRamp_of_ge (h : a < b) {t : ℝ} (ht : b ≤ t) : unitRamp a b t = 1 := by
  rw [unitRamp, min_eq_left ((one_le_div (sub_pos.2 h)).2 (by linarith)), max_eq_right zero_le_one]

/-- A ramp rises strictly over its segment. -/
theorem unitRamp_lt (h : a < b) {u t : ℝ} (hu : a ≤ u) (hub : u < b) (hut : u < t) :
    unitRamp a b u < unitRamp a b t := by
  have hd := sub_pos.2 h
  have h₁ : (u - a) / (b - a) < 1 := by
    rw [div_lt_one hd]
    linarith
  rw [unitRamp, unitRamp, min_eq_right h₁.le, max_eq_right (div_nonneg (sub_nonneg.2 hu) hd.le)]
  exact lt_max_of_lt_right (lt_min h₁ ((div_lt_div_iff_of_pos_right hd).2 (by linarith)))

variable {N : ℕ} {x y : ℕ → ℝ}

/-- The value at a knot. -/
theorem rampSum_knot (hx : ∀ k < N, x k < x (k + 1)) {m : ℕ} (hm : m ≤ N) :
    rampSum N x y (x m) = y m := by
  have hmono : ∀ i j, i ≤ j → j ≤ N → x i ≤ x j := fun i j hij hj ↦ by
    induction hij with
    | refl => exact le_rfl
    | @step j _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (hx j hj).le
  have hterm : ∀ k ∈ Finset.range N, (y (k + 1) - y k) * unitRamp (x k) (x (k + 1)) (x m) =
      if k ∈ Finset.range m then y (k + 1) - y k else 0 := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    split_ifs with hkm <;> rw [Finset.mem_range] at hkm
    · rw [unitRamp_of_ge (hx k hk) (hmono _ _ hkm hm), mul_one]
    · rw [unitRamp_of_le (hx k hk) (hmono _ _ (not_lt.1 hkm) hk.le), mul_zero]
  rw [rampSum, Finset.sum_congr rfl hterm, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 fun k hk ↦ Finset.mem_range.2
      ((Finset.mem_range.1 hk).trans_le hm), Finset.sum_range_sub, add_sub_cancel]

/-- With monotone values the sum is monotone. -/
theorem monotone_rampSum (hx : ∀ k < N, x k < x (k + 1)) (hy : ∀ k < N, y k ≤ y (k + 1)) :
    Monotone (rampSum N x y) := fun _ _ ht ↦ by
  refine add_le_add le_rfl (Finset.sum_le_sum fun k hk ↦ ?_)
  exact mul_le_mul_of_nonneg_left (monotone_unitRamp (hx k (Finset.mem_range.1 hk)) ht)
    (sub_nonneg.2 (hy k (Finset.mem_range.1 hk)))

/-- Over a segment of different values the sum rises strictly. -/
theorem rampSum_lt (hx : ∀ k < N, x k < x (k + 1)) (hy : ∀ k < N, y k ≤ y (k + 1)) {k : ℕ}
    (hk : k < N) (hyk : y k < y (k + 1)) {u t : ℝ} (hu : x k ≤ u) (huk : u < x (k + 1))
    (hut : u < t) : rampSum N x y u < rampSum N x y t := by
  refine add_lt_add_of_le_of_lt le_rfl (Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨k,
    Finset.mem_range.2 hk, mul_lt_mul_of_pos_left (unitRamp_lt (hx k hk) hu huk hut)
      (sub_pos.2 hyk)⟩)
  exact mul_le_mul_of_nonneg_left (monotone_unitRamp (hx i (Finset.mem_range.1 hi)) hut.le)
    (sub_nonneg.2 (hy i (Finset.mem_range.1 hi)))

/-- A time between the first and last knot is in a segment. -/
theorem exists_knot_segment {t : ℝ} (h₀ : x 0 ≤ t) (hN : t < x N) :
    ∃ k < N, x k ≤ t ∧ t < x (k + 1) := by
  induction N with
  | zero => exact absurd hN h₀.not_gt
  | succ n ih =>
    by_cases h : t < x n
    · obtain ⟨k, hk, h'⟩ := ih h
      exact ⟨k, hk.trans n.lt_succ_self, h'⟩
    · exact ⟨n, n.lt_succ_self, not_lt.1 h, hN⟩

variable {m : ℕ}

/-- The knots of intervals: their ends in turn. -/
def intervalKnot (lo hi : Fin (m + 1) → ℝ) (k : ℕ) : ℝ :=
  if k % 2 = 0 then lo ⟨min (k / 2) m, by omega⟩ else hi ⟨min (k / 2) m, by omega⟩

/-- An even knot is a left end. -/
theorem intervalKnot_two_mul (lo hi : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    intervalKnot lo hi (2 * j) = lo j := by
  rw [intervalKnot, if_pos (by omega)]
  exact congrArg lo (Fin.ext (by simp; omega))

/-- An odd knot is a right end. -/
theorem intervalKnot_two_mul_add_one (lo hi : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    intervalKnot lo hi (2 * j + 1) = hi j := by
  rw [intervalKnot, if_neg (by omega)]
  exact congrArg hi (Fin.ext (by simp; omega))

/-- The knots of separated intervals increase. -/
theorem intervalKnot_lt {lo hi : Fin (m + 1) → ℝ} (hlh : ∀ j, lo j < hi j)
    (hsep : ∀ i : Fin m, hi i.castSucc < lo i.succ) :
    ∀ k < 2 * m + 1, intervalKnot lo hi k < intervalKnot lo hi (k + 1) := fun k hk ↦ by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have hj : j < m + 1 := by omega
    rw [intervalKnot_two_mul lo hi ⟨j, hj⟩, intervalKnot_two_mul_add_one lo hi ⟨j, hj⟩]
    exact hlh _
  · have hj : j < m := by omega
    rw [show 2 * j + 1 + 1 = 2 * ((⟨j, hj⟩ : Fin m).succ : ℕ) from rfl,
      show 2 * j + 1 = 2 * ((⟨j, hj⟩ : Fin m).castSucc : ℕ) + 1 from rfl,
      intervalKnot_two_mul_add_one, intervalKnot_two_mul]
    exact hsep _

/-- The left ends of the standard intervals. -/
def standardLo (m : ℕ) (j : Fin (m + 1)) : ℝ :=
  4 * (j : ℝ)

/-- The right ends of the standard intervals. -/
def standardHi (m : ℕ) (j : Fin (m + 1)) : ℝ :=
  4 * (j : ℝ) + 1

/-- Standard intervals are intervals. -/
theorem standardLo_lt_standardHi (j : Fin (m + 1)) : standardLo m j < standardHi m j :=
  lt_add_one _

/-- Standard intervals are separated. -/
theorem standard_separated (i : Fin m) : standardHi m i.castSucc < standardLo m i.succ := by
  simp only [standardHi, standardLo, Fin.val_castSucc, Fin.val_succ, Nat.cast_succ]
  linarith

/-- Standard left ends are monotone. -/
theorem monotone_standardLo : Monotone (standardLo m) := fun i j h ↦ by
  have : (i : ℝ) ≤ j := by exact_mod_cast h
  unfold standardLo
  linarith

/-- Standard right ends are monotone. -/
theorem monotone_standardHi : Monotone (standardHi m) := fun _ _ h ↦
  add_le_add (monotone_standardLo h) le_rfl

/-- **The standard height of a chain**: its zones on the standard intervals, affine between. -/
def chainHeight {c : ℕ} (n : Fin (m + 1) → Fin (c + 1)) : ℝ → ℝ :=
  rampSum (2 * m + 1) (intervalKnot (standardLo m) (standardHi m))
    (intervalKnot (fun j ↦ (n j : ℝ)) fun j ↦ (n j : ℝ))

variable {c : ℕ} {n : Fin (m + 1) → Fin (c + 1)}

/-- The values of a chain at the knots increase. -/
private theorem chainKnot_le (hn : Monotone n) :
    ∀ k < 2 * m + 1, intervalKnot (fun j ↦ ((n j : ℕ) : ℝ)) (fun j ↦ ((n j : ℕ) : ℝ)) k ≤
      intervalKnot (fun j ↦ ((n j : ℕ) : ℝ)) (fun j ↦ ((n j : ℕ) : ℝ)) (k + 1) := fun k _ ↦ by
  simp only [intervalKnot, ite_self]
  exact Nat.cast_le.2 (hn (Fin.mk_le_mk.2 (by omega)))

/-- The standard height is monotone. -/
theorem monotone_chainHeight (hn : Monotone n) : Monotone (chainHeight n) :=
  monotone_rampSum (intervalKnot_lt standardLo_lt_standardHi standard_separated) (chainKnot_le hn)

/-- It is continuous. -/
theorem continuous_chainHeight (n : Fin (m + 1) → Fin (c + 1)) : Continuous (chainHeight n) := by
  unfold chainHeight rampSum unitRamp
  fun_prop

/-- On an interval it is the zone. -/
theorem chainHeight_of_mem (hn : Monotone n) {j : Fin (m + 1)} {t : ℝ}
    (ht : t ∈ Icc (standardLo m j) (standardHi m j)) : chainHeight n t = (n j : ℕ) := by
  have hk := intervalKnot_lt (m := m) standardLo_lt_standardHi standard_separated
  have h₁ : chainHeight n (standardLo m j) = (n j : ℕ) := by
    have h := rampSum_knot (N := 2 * m + 1)
      (y := intervalKnot (fun j ↦ ((n j : ℕ) : ℝ)) fun j ↦ ((n j : ℕ) : ℝ)) hk
      (m := 2 * (j : ℕ)) (by omega)
    rw [intervalKnot_two_mul, intervalKnot_two_mul] at h
    exact h
  have h₂ : chainHeight n (standardHi m j) = (n j : ℕ) := by
    have h := rampSum_knot (N := 2 * m + 1)
      (y := intervalKnot (fun j ↦ ((n j : ℕ) : ℝ)) fun j ↦ ((n j : ℕ) : ℝ)) hk
      (m := 2 * (j : ℕ) + 1) (by omega)
    rw [intervalKnot_two_mul_add_one, intervalKnot_two_mul_add_one] at h
    exact h
  exact le_antisymm (h₂ ▸ monotone_chainHeight hn ht.2) (h₁ ▸ monotone_chainHeight hn ht.1)

/-- Between intervals of different zones it rises strictly. -/
theorem strictMonoOn_chainHeight (hn : Monotone n) {i : Fin m} (hne : n i.castSucc ≠ n i.succ) :
    StrictMonoOn (chainHeight n) (Icc (standardHi m i.castSucc) (standardLo m i.succ)) := by
  have hk := intervalKnot_lt (m := m) standardLo_lt_standardHi standard_separated
  intro u hu t ht hut
  have h₀ : 2 * (i : ℕ) + 1 + 1 = 2 * (i.succ : ℕ) := by simp; omega
  have h₁ : 2 * (i : ℕ) + 1 = 2 * (i.castSucc : ℕ) + 1 := by simp
  refine rampSum_lt hk (chainKnot_le hn) (k := 2 * (i : ℕ) + 1) (by omega) ?_ ?_ ?_ hut
  · rw [h₀, h₁, intervalKnot_two_mul_add_one, intervalKnot_two_mul]
    exact Nat.cast_lt.2 (lt_of_le_of_ne (hn (Fin.castSucc_le_succ i)) (Fin.val_ne_iff.2 hne))
  · rw [h₁, intervalKnot_two_mul_add_one]
    exact hu.1
  · rw [h₀, intervalKnot_two_mul]
    exact hut.trans_le ht.2

/-- A whole number is no middle. -/
private theorem not_isMiddle_natCast (j : ℕ) : ¬ IsMiddle c (j : ℝ) :=
  not_isMiddle_of_mem_beadZone (natCast_mem_beadZone c j)

/-- **The standard height is a height of its chain.** -/
theorem isLineHeight_chainHeight (hn : Monotone n) :
    IsLineHeight c (standardLo m) (standardHi m) n (chainHeight n) := by
  refine ⟨(continuous_chainHeight n).continuousOn, fun t ht hm ↦ ?_, fun t _ hm j hj ↦ ?_,
    fun j ↦ ?_⟩
  · obtain ⟨k, hk, hk₁, hk₂⟩ := exists_knot_segment (N := 2 * m + 1)
      (x := intervalKnot (standardLo m) (standardHi m)) (t := t)
      (by
        rw [show (0 : ℕ) = 2 * ((0 : Fin (m + 1)) : ℕ) from rfl, intervalKnot_two_mul]
        exact ht.1.le)
      (by
        rw [show 2 * m + 1 = 2 * (Fin.last m : ℕ) + 1 from rfl, intervalKnot_two_mul_add_one]
        exact ht.2)
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have hj : j < m + 1 := by omega
      rw [intervalKnot_two_mul _ _ ⟨j, hj⟩] at hk₁
      rw [intervalKnot_two_mul_add_one _ _ ⟨j, hj⟩] at hk₂
      rw [chainHeight_of_mem hn ⟨hk₁, hk₂.le⟩] at hm
      exact absurd hm (not_isMiddle_natCast _)
    have hj : j < m := by omega
    set i : Fin m := ⟨j, hj⟩
    rw [show 2 * j + 1 = 2 * (i.castSucc : ℕ) + 1 from rfl, intervalKnot_two_mul_add_one] at hk₁
    rw [show 2 * j + 1 + 1 = 2 * (i.succ : ℕ) from rfl, intervalKnot_two_mul] at hk₂
    have hval₁ := chainHeight_of_mem hn (j := i.castSucc)
      (right_mem_Icc.2 (standardLo_lt_standardHi _).le)
    have hval₂ := chainHeight_of_mem hn (j := i.succ)
      (left_mem_Icc.2 (standardLo_lt_standardHi _).le)
    by_cases hne : n i.castSucc = n i.succ
    · have hconst : chainHeight n t = (n i.castSucc : ℕ) := le_antisymm
        ((monotone_chainHeight hn hk₂.le).trans (by rw [hval₂, hne]))
        (hval₁ ▸ monotone_chainHeight hn hk₁)
      rw [hconst] at hm
      exact absurd hm (not_isMiddle_natCast _)
    · have hlt : standardHi m i.castSucc < t := lt_of_le_of_ne hk₁ fun e ↦ by
        rw [← e, hval₁] at hm
        exact not_isMiddle_natCast _ hm
      have hs := strictMonoOn_chainHeight hn hne
      filter_upwards [Icc_mem_nhds hlt hk₂] with t' ht'
      exact ⟨fun hl ↦ hs ht' ⟨hk₁, hk₂.le⟩ hl, fun hl ↦ hs ⟨hk₁, hk₂.le⟩ ht' hl⟩
  · rw [chainHeight_of_mem hn hj] at hm
    exact not_isMiddle_natCast _ hm
  · rw [chainHeight_of_mem hn (j := j) ⟨by linarith [standardLo_lt_standardHi j],
      by linarith [standardLo_lt_standardHi j]⟩]
    exact zoneOf_of_mem_beadZone (natCast_mem_beadZone c _)

end HigherFusion.Bead

end
