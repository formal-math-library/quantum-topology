import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Weighted counts of partitions with parts in an interval

For a decay rate `t > 0`, the sum of `exp (-t * weight)` over the ways of giving each part in
`Finset.Icc a K` a multiplicity at most `R` factors into truncated geometric series. This file
bounds its logarithm from both sides by `π² / 6 / t`, up to explicit errors, and deduces that for
`c < π √(2/3)` more than `exp (c √n)` multiplicity functions have weight at most `θ n` for some
`θ < 1`.
-/

open Real Finset Filter Topology

namespace PartitionBox

variable {a K R : ℕ}

/-- The weight of a multiplicity function on the parts in `Finset.Icc a K`: the number that it
partitions. -/
def weight (f : ↥(Finset.Icc a K) → Fin (R + 1)) : ℕ := ∑ j : ↥(Finset.Icc a K), (j : ℕ) * (f j : ℕ)

/-- The sum of `exp (-t * weight)` over multiplicity functions is the product of the truncated
geometric series in `exp (-t * j)`. -/
theorem sum_exp_neg_weight (a K R : ℕ) (t : ℝ) :
    ∑ f : ↥(Finset.Icc a K) → Fin (R + 1), exp (-(t * weight f)) =
      ∏ j ∈ Finset.Icc a K, ∑ m ∈ range (R + 1), exp (-(t * j)) ^ m := by
  rw [← Finset.prod_attach (Finset.Icc a K)]
  calc ∑ f : ↥(Finset.Icc a K) → Fin (R + 1), exp (-(t * weight f))
      = ∑ f : ↥(Finset.Icc a K) → Fin (R + 1), ∏ j : ↥(Finset.Icc a K),
          exp (-(t * (j : ℕ))) ^ (f j : ℕ) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        simp only [← Real.exp_nat_mul, ← Real.exp_sum]
        congr 1
        simp only [weight, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∏ j : ↥(Finset.Icc a K), ∑ m : Fin (R + 1), exp (-(t * (j : ℕ))) ^ (m : ℕ) :=
        (Fintype.prod_sum fun (j : ↥(Finset.Icc a K)) (m : Fin (R + 1)) =>
          exp (-(t * (j : ℕ))) ^ (m : ℕ)).symm
    _ = _ := by
        rw [Finset.univ_eq_attach]
        exact Finset.prod_congr rfl fun j _ =>
          Fin.sum_univ_eq_sum_range (fun m => exp (-(t * ((j : ℕ) : ℝ))) ^ m) (R + 1)

/-- The power sum `∑ (exp (-t * j)) ^ k` over positive `j` is at most `1 / (k * t)`. -/
theorem sum_exp_pow_le (ha : 1 ≤ a) (K : ℕ) {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    ∑ j ∈ Finset.Icc a K, exp (-(t * j)) ^ k ≤ 1 / (k * t) := by
  set y := exp (-(k * t)) with hy
  have hy0 : 0 < y := exp_pos _
  have hkt : 0 < (k : ℝ) * t := by positivity
  have hy1 : y < 1 := exp_lt_one_iff.2 (by linarith)
  have hpow : ∀ j : ℕ, exp (-(t * j)) ^ k = y ^ j := fun j => by
    rw [hy, ← exp_nat_mul, ← exp_nat_mul]; ring_nf
  simp only [hpow]
  have key : y / (1 - y) ≤ 1 / (k * t) := by
    rw [div_le_div_iff₀ (by linarith) hkt, one_mul]
    have h := add_one_le_exp ((k : ℝ) * t)
    have hmul : y * exp ((k : ℝ) * t) = 1 := by rw [hy, ← exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left h hy0.le]
  refine le_trans ?_ key
  calc ∑ j ∈ Finset.Icc a K, y ^ j ≤ ∑ j ∈ Finset.Ico 1 (K + 1), y ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => by simp only [Finset.mem_Icc, Finset.mem_Ico] at *; omega)
          fun j _ _ => pow_nonneg hy0.le j
    _ ≤ y / (1 - y) := by
        simpa using geom_sum_Ico_le_of_lt_one (m := 1) (n := K + 1) hy0.le hy1

/-- The product of the geometric series is at most `exp (π² / 6 / t)`. -/
theorem sum_exp_neg_weight_le (ha : 1 ≤ a) (K R : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ f : ↥(Finset.Icc a K) → Fin (R + 1), exp (-(t * weight f)) ≤ exp (π ^ 2 / 6 / t) := by
  rw [sum_exp_neg_weight]
  have hy : ∀ j ∈ Finset.Icc a K, exp (-(t * j)) < 1 := fun j hj => by
    have : (1 : ℝ) ≤ j := by exact_mod_cast ha.trans (Finset.mem_Icc.1 hj).1
    exact exp_lt_one_iff.2 (by nlinarith)
  calc ∏ j ∈ Finset.Icc a K, ∑ m ∈ range (R + 1), exp (-(t * j)) ^ m
      ≤ ∏ j ∈ Finset.Icc a K, exp (-log (1 - exp (-(t * j)))) := by
        refine Finset.prod_le_prod (fun j _ => Finset.sum_nonneg fun m _ => by positivity)
          fun j hj => ?_
        have h1 : 0 < 1 - exp (-(t * j)) := by linarith [hy j hj]
        rw [exp_neg (log _), exp_log h1, Finset.range_eq_Ico]
        simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := R + 1) (exp_pos _).le (hy j hj)
    _ ≤ _ := by
        rw [← exp_sum]
        refine exp_le_exp.2 ?_
        have hl : HasSum (fun n : ℕ => ∑ j ∈ Finset.Icc a K, exp (-(t * j)) ^ (n + 1) / (n + 1))
            (∑ j ∈ Finset.Icc a K, -log (1 - exp (-(t * j)))) :=
          hasSum_sum fun j hj =>
            hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos (exp_pos _)]; exact hy j hj)
        have hu : HasSum (fun n : ℕ => (1 / ((n + 1 : ℕ) : ℝ) ^ 2) / t) (π ^ 2 / 6 / t) := by
          refine HasSum.div_const ?_ t
          simpa using
            (hasSum_nat_add_iff' (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).2 hasSum_zeta_two
        refine hasSum_le (fun n => ?_) hl hu
        rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
        refine (sum_exp_pow_le ha K (Nat.succ_pos n) ht).trans_eq ?_
        push_cast
        field_simp

/-- A lower bound for the sum of `exp (-t * weight)`, in terms of a partial sum of `∑ 1 / k²`,
when the parts reach at least `Q / t` and the multiplicities at least `log 2 / t`. -/
theorem le_log_sum_exp_neg_weight (ha : 1 ≤ a) (haK : a ≤ K + 1) (Q : ℕ) {t : ℝ} (ht : 0 < t)
    (hK : Q ≤ t * (K + 1)) (hR : exp (-(t * (R + 1))) ≤ 1 / 2) :
    exp (((∑ k ∈ Finset.Icc 1 Q, 1 / (k : ℝ) ^ 2) * (1 - exp (-Q))) / t - a * Q -
        2 * (K + 1) * exp (-(t * (R + 1)))) ≤
      ∑ f : ↥(Finset.Icc a K) → Fin (R + 1), exp (-(t * weight f)) := by
  rw [sum_exp_neg_weight]
  set e := exp (-(t * (R + 1))) with he
  have he0 : 0 < e := exp_pos _
  have hy : ∀ j ∈ Finset.Icc a K, exp (-(t * j)) < 1 := fun j hj => by
    have : (1 : ℝ) ≤ j := by exact_mod_cast ha.trans (Finset.mem_Icc.1 hj).1
    exact exp_lt_one_iff.2 (by nlinarith)
  have hjb : ∀ j ∈ Finset.Icc a K, exp (-(t * j)) ^ (R + 1) ≤ e := fun j hj => by
    have : (1 : ℝ) ≤ j := by exact_mod_cast ha.trans (Finset.mem_Icc.1 hj).1
    rw [he, ← exp_nat_mul]
    refine exp_le_exp.2 ?_
    push_cast
    nlinarith [mul_nonneg (mul_nonneg ht.le (by positivity : (0 : ℝ) ≤ R + 1))
      (sub_nonneg.2 this)]
  have hfac : ∀ j ∈ Finset.Icc a K,
      exp ((∑ k ∈ Finset.Icc 1 Q, exp (-(t * j)) ^ k / k) - 2 * e) ≤
        ∑ m ∈ range (R + 1), exp (-(t * j)) ^ m := fun j hj => by
    set y := exp (-(t * j)) with hyy
    have hy0 : 0 < y := exp_pos _
    have hy1 : y < 1 := hy j hj
    rw [sub_eq_add_neg, exp_add]
    have h1 : exp (∑ k ∈ Finset.Icc 1 Q, y ^ k / k) ≤ (1 - y)⁻¹ := by
      have hl := hasSum_pow_div_log_of_abs_lt_one (x := y) (by rwa [abs_of_pos hy0])
      rw [← exp_log (inv_pos.2 (by linarith : 0 < 1 - y)), log_inv]
      refine exp_le_exp.2 ?_
      have := sum_le_hasSum (range Q) (fun i _ => by positivity) hl
      refine le_trans (le_of_eq ?_) this
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr (by simp) fun i _ => ?_
      simp [add_comm]
    have h2 : exp (-(2 * e)) ≤ 1 - y ^ (R + 1) := by
      have hq : exp (-(2 * e)) ≤ 1 - e := by
        rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
        nlinarith [add_one_le_exp (2 * e)]
      linarith [hjb j hj]
    calc exp (∑ k ∈ Finset.Icc 1 Q, y ^ k / k) * exp (-(2 * e))
        ≤ (1 - y)⁻¹ * (1 - y ^ (R + 1)) := by gcongr
      _ = _ := by
          rw [geom_sum_eq hy1.ne]
          field_simp [sub_ne_zero.2 hy1.ne, sub_ne_zero.2 hy1.ne']
          ring
  refine le_trans ?_ (Finset.prod_le_prod (fun j _ => (exp_pos _).le) hfac)
  rw [← exp_sum]
  refine exp_le_exp.2 ?_
  rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hQ1 : ∀ k ∈ Finset.Icc 1 Q,
      (1 - exp (-(Q : ℝ))) / ((k : ℝ) ^ 2 * t) - a ≤
        ∑ j ∈ Finset.Icc a K, exp (-(t * j)) ^ k / k := fun k hk => by
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    set y := exp (-(k * t)) with hyk
    have hy0 : 0 < y := exp_pos _
    have hy1 : y < 1 := exp_lt_one_iff.2 (by nlinarith)
    have hpow : ∀ j : ℕ, exp (-(t * j)) ^ k = y ^ j := fun j => by
      rw [hyk, ← exp_nat_mul, ← exp_nat_mul]; ring_nf
    simp only [hpow, ← Finset.sum_div]
    rw [← Finset.Ico_add_one_right_eq_Icc, geom_sum_Ico' hy1.ne haK]
    have hhead : 1 - a * (k * t) ≤ y ^ a := by
      rw [hyk, ← exp_nat_mul]
      linarith [add_one_le_exp ((a : ℝ) * -(k * t))]
    have htail : y ^ (K + 1) ≤ exp (-(Q : ℝ)) := by
      rw [hyk, ← exp_nat_mul]
      refine exp_le_exp.2 ?_
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hkR (by positivity : (0 : ℝ) ≤ t * (K + 1))]
    have hden : 1 - y ≤ k * t := by
      rw [hyk]; linarith [add_one_le_exp (-((k : ℝ) * t))]
    have hnum : 0 ≤ y ^ a - y ^ (K + 1) :=
      sub_nonneg.2 (pow_le_pow_of_le_one hy0.le hy1.le haK)
    calc (1 - exp (-(Q : ℝ))) / ((k : ℝ) ^ 2 * t) - a
        ≤ (1 - a * (k * t) - exp (-(Q : ℝ))) / ((k : ℝ) ^ 2 * t) := by
          rw [div_sub' (by positivity)]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ a * t)
            (by positivity : (0 : ℝ) ≤ (k : ℝ))) (sub_nonneg.2 hkR)]
      _ ≤ (y ^ a - y ^ (K + 1)) / ((k : ℝ) ^ 2 * t) := by gcongr
      _ = (y ^ a - y ^ (K + 1)) / (k * t) / k := by rw [div_div]; ring_nf
      _ ≤ (y ^ a - y ^ (K + 1)) / (1 - y) / k := by
          gcongr
  have hsum := Finset.sum_le_sum hQ1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
  simp only [Nat.add_sub_cancel] at hsum
  have hcard : ((K + 1 - a : ℕ) : ℝ) ≤ K + 1 := by exact_mod_cast Nat.sub_le (K + 1) a
  have hsq : ((∑ k ∈ Finset.Icc 1 Q, 1 / (k : ℝ) ^ 2) * (1 - exp (-Q))) / t =
      ∑ k ∈ Finset.Icc 1 Q, (1 - exp (-(Q : ℝ))) / ((k : ℝ) ^ 2 * t) := by
    rw [Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by rw [one_div_mul_eq_div, div_div]
  rw [hsq]
  nlinarith [mul_le_mul_of_nonneg_right hcard he0.le]

end PartitionBox
