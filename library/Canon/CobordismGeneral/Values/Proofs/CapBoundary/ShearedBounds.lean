import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Hemisphere

/-!
# A position of the moving cap next to its last time

Over the box the positions of the moving cap stay below two, and over the interval about zero of
its last time a position which is at most a quarter in size moves independently of the last time:
there the two together are a submersion.  So half a position may be written as a time before the
last and cut about zero.

## Main results

* `CobordismGeneral.Values.abs_capPosition_lt_two`.
* `CobordismGeneral.Values.exists_deriv_cap_eq`: the submersion.
-/

open Set Function Matrix
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ}

/-- The square of a coordinate is at most the square of the radius. -/
theorem sq_le_squareSum' (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : y i ^ 2 ≤ squareSum y := by
  rw [sq]
  exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (y j)) (Finset.mem_univ i)

/-- Positions over the box stay below two. -/
theorem abs_capPosition_lt_two {q : (Fin (n + 1) → ℝ) × I}
    (h : capHeight (q.2 : ℝ) (squareSum q.1) < 1 / 2) (i : Fin (n + 1)) :
    |capPosition q i| < 2 := by
  obtain ⟨h₀, h₁⟩ := q.2.2
  have hX := squareSum_nonneg q.1
  have h3 := lt_three_of_capHeight_lt q.2.2 h
  have hi := sq_le_squareSum' q.1 i
  have habs : |q.1 i| ^ 2 = q.1 i ^ 2 := sq_abs _
  have hy : |q.1 i| < 2 := by nlinarith [abs_nonneg (q.1 i)]
  have hone : |q.1 i| * (2 / (1 + squareSum q.1)) ≤ 1 := by
    rw [mul_div_assoc', div_le_one (by linarith)]
    nlinarith [sq_nonneg (|q.1 i| - 1)]
  rw [capPosition, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (capScale_pos q.2.2 hX), capScale]
  nlinarith [mul_le_mul_of_nonneg_left hone h₀, mul_le_mul_of_nonneg_left hy.le (sub_nonneg.2 h₁),
    abs_nonneg (q.1 i)]

/-- Over the interval about zero of the last time the radius is at least that of one third. -/
theorem one_third_le_of_le_capHeight {u x : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ x)
    (h : -(1 / 2) ≤ capHeight u x) : 1 / 3 ≤ x := by
  by_contra hc
  push Not at hc
  have h₂ : (x - 1) / (1 + x) < -(1 / 2) := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  rw [capHeight] at h
  rcases hu.1.eq_or_lt with rfl | hu0
  · linarith
  · nlinarith [mul_lt_mul_of_pos_left h₂ hu0,
      mul_le_mul_of_nonneg_left (show x - 1 ≤ -(2 / 3) by linarith) (sub_nonneg.2 hu.2)]

/-- Where the last time is about zero and a position is small, another coordinate is not zero. -/
theorem exists_ne_zero_of_band {q : (Fin (n + 1) → ℝ) × I}
    (hlo : -(1 / 2) ≤ capHeight (q.2 : ℝ) (squareSum q.1))
    (hhi : capHeight (q.2 : ℝ) (squareSum q.1) < 1 / 2) {i : Fin (n + 1)}
    (hi : |capPosition q i| ≤ 1 / 4) : ∃ k ≠ i, q.1 k ≠ 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨h₀, h₁⟩ := q.2.2
  have hX : squareSum q.1 = q.1 i * q.1 i := by
    rw [squareSum, dotProduct]
    exact Finset.sum_eq_single i (fun k _ hk ↦ by simp [hne k hk]) fun h ↦
      absurd (Finset.mem_univ i) h
  have hlow := one_third_le_of_le_capHeight q.2.2 (squareSum_nonneg q.1) hlo
  have h3 := lt_three_of_capHeight_lt q.2.2 hhi
  have hs : 1 / 2 ≤ capScale (q.2 : ℝ) (squareSum q.1) := by
    have hh : (1 : ℝ) / 2 ≤ 2 / (1 + squareSum q.1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    rw [capScale]
    nlinarith [mul_le_mul_of_nonneg_left hh h₀]
  rw [capPosition, Pi.smul_apply, smul_eq_mul] at hi
  have hsq : (capScale (q.2 : ℝ) (squareSum q.1) * q.1 i) ^ 2 ≤ (1 / 4) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hs 2)
    (mul_self_nonneg (q.1 i))]

/-- **A small position and the last time about zero are a submersion.** -/
theorem exists_deriv_cap_eq {q : (Fin (n + 1) → ℝ) × I}
    (hlo : -(1 / 2) ≤ capHeight (q.2 : ℝ) (squareSum q.1))
    (hhi : capHeight (q.2 : ℝ) (squareSum q.1) < 1 / 2) {i : Fin (n + 1)}
    (hi : |capPosition q i| ≤ 1 / 4) (a b : ℝ) :
    ∃ v, ((capPatches n).deriv (0 : Fin 1) q v).1 i = a ∧
      ((capPatches n).deriv (0 : Fin 1) q v).2 (Fin.last n) = b := by
  obtain ⟨k, hk, hyk⟩ := exists_ne_zero_of_band hlo hhi hi
  have hX := squareSum_nonneg q.1
  have hs := (capScale_pos q.2.2 hX).ne'
  have hsl := (capSlope_pos q.2.2 hX).ne'
  set D := b / (capSlope (q.2 : ℝ) (squareSum q.1) * 2)
  set A := (a - -(2 * (q.2 : ℝ) / (1 + squareSum q.1) ^ 2) * (2 * D) * q.1 i) /
    capScale (q.2 : ℝ) (squareSum q.1)
  refine ⟨Pi.single i A + Pi.single k ((D - q.1 i * A) / q.1 k), ?_⟩
  have hv : q.1 ⬝ᵥ (Pi.single i A + Pi.single k ((D - q.1 i * A) / q.1 k)) = D := by
    rw [dotProduct_add, dotProduct_single, dotProduct_single, mul_div_cancel₀ _ hyk]
    ring
  rw [deriv_cap, hv]
  refine ⟨?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne hk.symm, add_zero, A]
    field_simp
    ring
  · simp only [Pi.single_eq_same, D]
    field_simp

end CobordismGeneral.Values
