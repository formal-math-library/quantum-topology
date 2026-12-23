/-
The absolute values of the invariants of the unknots.
-/
import Canon.Lemmas.Disproofs.LogarithmicGrowth.GaussSum
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The absolute values of the invariants of the unknots

The sums `∑ ζ ^ (f k (k + 2)) [k + 1] ^ 2` for the framings `f = 1, -1` and `0`, over the colours of
the Kirby colour of `sl₂` at a primitive root of unity `ζ` of the order `4 r`.
-/

namespace Disproofs

open Finset

section Algebra

variable {K : Type*} [Field K] {r : ℕ}

/-- The invariant of the unknot with the framing `0`. -/
theorem mul_sum_sq {q : K} (hr : 2 ≤ r) (hq : IsPrimitiveRoot q (2 * r)) (D : ℕ → K)
    (hD : ∀ k : ℕ, (q ^ (1 : ℤ) - q ^ (-1 : ℤ)) * D k = q ^ ((k : ℤ) + 1) - q ^ (-((k : ℤ) + 1))) :
    (q ^ (1 : ℤ) - q ^ (-1 : ℤ)) ^ 2 * ∑ k ∈ range (4 * r), D k ^ 2 = -(8 * r) := by
  have h0 := hq.ne_zero (by omega : 2 * r ≠ 0)
  have h1 : ∀ k : ℕ, (q ^ (1 : ℤ) - q ^ (-1 : ℤ)) ^ 2 * D k ^ 2 =
      q ^ (2 : ℤ) * q ^ (2 * (1 : ℤ) * k) + q ^ (-2 : ℤ) * q ^ (2 * (-1 : ℤ) * k) - 2 := by
    intro k
    rw [← mul_pow, hD, ← zpow_add₀ h0, ← zpow_add₀ h0]
    have h2 : q ^ ((k : ℤ) + 1) * q ^ (-((k : ℤ) + 1)) = 1 := by
      rw [← zpow_add₀ h0, add_neg_cancel, zpow_zero]
    have h3 : q ^ (2 + 2 * (1 : ℤ) * k) = q ^ ((k : ℤ) + 1) * q ^ ((k : ℤ) + 1) := by
      rw [← zpow_add₀ h0]
      congr 1
      ring
    have h4 : q ^ (-2 + 2 * (-1 : ℤ) * k) = q ^ (-((k : ℤ) + 1)) * q ^ (-((k : ℤ) + 1)) := by
      rw [← zpow_add₀ h0]
      congr 1
      ring
    rw [h3, h4]
    linear_combination -2 * h2
  have h5 : ¬ (r : ℤ) ∣ 1 := fun h => by
    have := Int.le_of_dvd one_pos h
    omega
  rw [mul_sum, sum_congr rfl fun k _ => h1 k, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    ← mul_sum, sum_range_zpow hq, sum_range_zpow hq, if_neg h5,
    if_neg fun h => h5 (by simpa using h)]
  simp
  ring

/-- The invariant of the unknot with the framing `1`. -/
theorem mul_sum_kink {ζ : K} (hr : 2 ≤ r) (hζ : IsPrimitiveRoot ζ (2 * (2 * r))) (D : ℕ → K)
    (hD : ∀ k : ℕ, ((ζ ^ 2) ^ (1 : ℤ) - (ζ ^ 2) ^ (-1 : ℤ)) * D k =
      (ζ ^ 2) ^ ((k : ℤ) + 1) - (ζ ^ 2) ^ (-((k : ℤ) + 1))) :
    ((ζ ^ 2) ^ (1 : ℤ) - (ζ ^ 2) ^ (-1 : ℤ)) ^ 2 *
        (2 * ∑ k ∈ range (4 * r), ζ ^ ((k : ℤ) * (k + 2)) * D k ^ 2) =
      2 * ζ ^ (-1 : ℤ) * (ζ ^ (-4 : ℤ) - 1) * gaussSum ζ (2 * r) 0 := by
  have h0 := hζ.ne_zero (by omega : 2 * (2 * r) ≠ 0)
  have hq : ∀ n : ℤ, (ζ ^ 2) ^ n = ζ ^ (2 * n) := fun n => by
    rw [zpow_mul]
    norm_cast
  -- the summand as a function of `d = k + 1`
  set F : ℤ → K := fun d => ζ ^ (-1 : ℤ) *
    (ζ ^ (d * d + 4 * d) + ζ ^ (d * d + -4 * d) - 2 * ζ ^ (d * d + 0 * d)) with hF
  have hper : Function.Periodic F ((4 * r : ℕ) : ℤ) := by
    intro d
    have h1 : ∀ e n : ℤ, ζ ^ (e + 4 * r * n) = ζ ^ e := fun e n => by
      have h2 : ζ ^ (4 * r * n : ℤ) = 1 := (zpow_eq_one_iff hζ _).2 ⟨n, by push_cast; ring⟩
      rw [zpow_add₀ h0, h2, mul_one]
    have e1 := h1 (d * d + 4 * d) (2 * d + 4 * r + 4)
    have e2 := h1 (d * d + -4 * d) (2 * d + 4 * r - 4)
    have e3 := h1 (d * d + 0 * d) (2 * d + 4 * r)
    simp only [hF]
    rw [← e1, ← e2, ← e3]
    push_cast
    ring_nf
  have h1 : ∀ k : ℕ, ((ζ ^ 2) ^ (1 : ℤ) - (ζ ^ 2) ^ (-1 : ℤ)) ^ 2 *
      (ζ ^ ((k : ℤ) * (k + 2)) * D k ^ 2) = F (k + 1) := by
    intro k
    rw [mul_left_comm, ← mul_pow, hD, hq, hq]
    have e0 : ζ ^ (2 * ((k : ℤ) + 1)) * ζ ^ (2 * -((k : ℤ) + 1)) = 1 := by
      rw [← zpow_add₀ h0, ← mul_add, add_neg_cancel, mul_zero, zpow_zero]
    have e1 : ζ ^ (((k : ℤ) + 1) * (k + 1) + 4 * (k + 1)) = ζ ^ (1 : ℤ) * ζ ^ ((k : ℤ) * (k + 2)) *
        (ζ ^ (2 * ((k : ℤ) + 1)) * ζ ^ (2 * ((k : ℤ) + 1))) := by
      rw [← zpow_add₀ h0, ← zpow_add₀ h0, ← zpow_add₀ h0]
      congr 1
      ring
    have e2 : ζ ^ (((k : ℤ) + 1) * (k + 1) + -4 * (k + 1)) = ζ ^ (1 : ℤ) * ζ ^ ((k : ℤ) * (k + 2)) *
        (ζ ^ (2 * -((k : ℤ) + 1)) * ζ ^ (2 * -((k : ℤ) + 1))) := by
      rw [← zpow_add₀ h0, ← zpow_add₀ h0, ← zpow_add₀ h0]
      congr 1
      ring
    have e3 : ζ ^ (((k : ℤ) + 1) * (k + 1) + 0 * (k + 1)) =
        ζ ^ (1 : ℤ) * ζ ^ ((k : ℤ) * (k + 2)) := by
      rw [← zpow_add₀ h0]
      congr 1
      ring
    have e4 : ζ ^ (-1 : ℤ) * ζ ^ (1 : ℤ) = 1 := by
      rw [← zpow_add₀ h0, neg_add_cancel, zpow_zero]
    simp only [hF]
    rw [e1, e2, e3]
    linear_combination (-2 * ζ ^ ((k : ℤ) * (k + 2))) * e0 - ζ ^ ((k : ℤ) * (k + 2)) *
      (ζ ^ (2 * ((k : ℤ) + 1)) * ζ ^ (2 * ((k : ℤ) + 1)) +
        ζ ^ (2 * -((k : ℤ) + 1)) * ζ ^ (2 * -((k : ℤ) + 1)) - 2) * e4
  have h2 : ∑ d ∈ range (4 * (2 * r)), F d = 2 * ∑ d ∈ range (4 * r), F d := by
    rw [show 4 * (2 * r) = 4 * r + 4 * r by ring, Finset.sum_range_add, two_mul]
    congr 1
    refine sum_congr rfl fun d _ => ?_
    rw [← hper d]
    congr 1
    push_cast
    ring
  have h3 : ∑ d ∈ range (4 * (2 * r)), F d = ζ ^ (-1 : ℤ) * (gaussSum ζ (2 * r) 4 +
      gaussSum ζ (2 * r) (-4) - 2 * gaussSum ζ (2 * r) 0) := by
    simp only [hF, gaussSum, ← mul_sum, sum_sub_distrib, sum_add_distrib]
  have h6 : gaussSum ζ (2 * r) 4 = ζ ^ (-4 : ℤ) * gaussSum ζ (2 * r) 0 := by
    rw [gaussSum_eq_mul_gaussSum_add_two (by omega) hζ 0, zero_add, zero_add,
      gaussSum_eq_mul_gaussSum_add_two (by omega) hζ 2, ← mul_assoc, ← mul_assoc, ← zpow_add₀ h0,
      ← zpow_add₀ h0]
    norm_num
  rw [mul_left_comm, mul_sum, sum_congr rfl fun k _ => h1 k, sum_range_translate hper 1, ← h2, h3,
    gaussSum_neg hζ, h6]
  ring

end Algebra

section Complex

variable {r : ℕ}

theorem norm_gaussSum_sq {q : ℂ} (hr : 2 ≤ r) (hq : IsPrimitiveRoot q (2 * r)) {k : ℤ}
    (hk : (2 : ℤ) ∣ r + k) : ‖gaussSum q r k‖ ^ 2 = 16 * r := by
  have h1 := gaussSum_mul_gaussSum_inv hr hq k
  have h2 : gaussSum q⁻¹ r k = (starRingEnd ℂ) (gaussSum q r k) := by
    unfold gaussSum
    rw [map_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [map_zpow₀, Complex.inv_eq_conj (hq.norm'_eq_one (by omega))]
  rw [if_pos hk, h2, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
  exact_mod_cast h1

/-- The absolute values of the invariants of the unknots with the framings `1` and `-1`. -/
theorem norm_mul_norm_kink {ζ : ℂ} (hr : 2 ≤ r) (hζ : IsPrimitiveRoot ζ (2 * (2 * r))) (D : ℕ → ℂ)
    (hD : ∀ k : ℕ, ((ζ ^ 2) ^ (1 : ℤ) - (ζ ^ 2) ^ (-1 : ℤ)) * D k =
      (ζ ^ 2) ^ ((k : ℤ) + 1) - (ζ ^ 2) ^ (-((k : ℤ) + 1))) (b : Bool) :
    ‖(ζ ^ 2) ^ (1 : ℤ) - (ζ ^ 2) ^ (-1 : ℤ)‖ *
        ‖∑ k ∈ range (4 * r), ζ ^ ((if b then 1 else -1) * ((k : ℤ) * (k + 2))) * D k ^ 2‖ =
      √(32 * r) := by
  -- the case of a positive framing, for every such root of unity
  have main : ∀ {ζ : ℂ} (_ : IsPrimitiveRoot ζ (2 * (2 * r))) (_ : ∀ k : ℕ,
      ((ζ ^ 2) ^ (1 : ℤ) - (ζ ^ 2) ^ (-1 : ℤ)) * D k =
        (ζ ^ 2) ^ ((k : ℤ) + 1) - (ζ ^ 2) ^ (-((k : ℤ) + 1))),
      ‖(ζ ^ 2) ^ (1 : ℤ) - (ζ ^ 2) ^ (-1 : ℤ)‖ *
        ‖∑ k ∈ range (4 * r), ζ ^ ((k : ℤ) * (k + 2)) * D k ^ 2‖ = √(32 * r) := by
    intro ζ hζ hD
    have h0 := hζ.ne_zero (by omega : 2 * (2 * r) ≠ 0)
    have h1 := congrArg norm (mul_sum_kink hr hζ D hD)
    have hnorm : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
    have h2 : ‖ζ ^ (-4 : ℤ) - 1‖ = ‖(ζ ^ 2) ^ (1 : ℤ) - (ζ ^ 2) ^ (-1 : ℤ)‖ := by
      have h3 : ζ ^ (-4 : ℤ) - 1 = -(ζ ^ (-2 : ℤ) * ((ζ ^ 2) ^ (1 : ℤ) - (ζ ^ 2) ^ (-1 : ℤ))) := by
        field_simp
        ring
      rw [h3, norm_neg, norm_mul, norm_zpow, hnorm, one_zpow, one_mul]
    have h4 : 0 < ‖(ζ ^ 2) ^ (1 : ℤ) - (ζ ^ 2) ^ (-1 : ℤ)‖ := by
      have h3 : IsPrimitiveRoot (ζ ^ 2) (2 * r) := hζ.pow (by omega) rfl
      exact norm_pos_iff.2 (zpow_sub_zpow_neg_ne_zero hr h3)
    have h5 := norm_gaussSum_sq (by omega) hζ (k := 0) ⟨r, by push_cast; ring⟩
    have h6 : √(32 * r) = ‖gaussSum ζ (2 * r) 0‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (gaussSum ζ (2 * r) 0)), h5]
      congr 1
      push_cast
      ring
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_zpow, hnorm, h2, one_zpow,
      mul_one, Complex.norm_ofNat] at h1
    rw [h6]
    refine mul_left_cancel₀ h4.ne' (mul_left_cancel₀ (two_ne_zero (α := ℝ)) ?_)
    linear_combination h1
  cases b
  · have h1 : ∀ n : ℤ, (ζ⁻¹ ^ 2) ^ n = (ζ ^ 2) ^ (-n) := fun n => by
      rw [inv_pow, inv_zpow']
    have h2 := main hζ.inv fun k => by
      rw [h1, h1, h1, h1, neg_neg, neg_neg]
      linear_combination -hD k
    rw [h1, h1, neg_neg, norm_sub_rev] at h2
    rw [← h2]
    congr 2
    refine sum_congr rfl fun k _ => ?_
    rw [inv_zpow', if_neg Bool.false_ne_true, neg_one_mul]
  · simpa using main hζ hD

end Complex

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
