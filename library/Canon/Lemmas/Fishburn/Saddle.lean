import Canon.Lemmas.Fishburn.CircleBound
import Canon.Lemmas.Fishburn.ProductBound
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The saddle point bound for `∑ (1 + s) ^ (m + 1) ∏ ((1 + s) ^ i - 1) ^ 2`

The coefficient of `s ^ N` in the `m`-th term is bounded on the circle `(1 + r) ^ m = 2`. With
`x = π ^ 2 m / (6 N log 2)` this is `√N (6 N / (π ^ 2 e)) ^ N (x e ^ (1 - x)) ^ N`, and the sum
over `m` gives another factor `√N`.

* `Fishburn.saddlePoly`: the terms of the series.
* `Fishburn.sum_coeff_saddlePoly_le`: the bound.
-/

namespace Fishburn

open Finset Polynomial Real

/-- The polynomial `(1 + s) ^ (m + 1) ∏ ((1 + s) ^ i - 1) ^ 2`, the product over `1 ≤ i ≤ m`. -/
noncomputable def saddlePoly (R : Type*) [CommRing R] (m : ℕ) : R[X] :=
  (1 + X) ^ (m + 1) * (∏ i ∈ range m, ((1 + X) ^ (i + 1) - 1)) ^ 2

/-- The terms are divisible by `s ^ (2 m)`. -/
theorem X_pow_dvd_saddlePoly (R : Type*) [CommRing R] (m : ℕ) :
    (X : R[X]) ^ (2 * m) ∣ saddlePoly R m := by
  refine Dvd.dvd.mul_left ?_ _
  rw [mul_comm, pow_mul]
  refine pow_dvd_pow_of_dvd ?_ 2
  have h : ∏ _i ∈ range m, (X : R[X]) ∣ ∏ i ∈ range m, ((1 + X) ^ (i + 1) - 1) :=
    prod_dvd_prod_of_dvd _ _ fun i _ => by
      have h' := sub_dvd_pow_sub_pow (1 + X : R[X]) 1 (i + 1)
      rwa [show (1 + X : R[X]) - 1 = X by ring, one_pow] at h'
  simpa using h

/-- The coefficient of `s ^ N` vanishes for `N < 2 m`. -/
theorem coeff_saddlePoly_of_lt (R : Type*) [CommRing R] {m N : ℕ} (h : N < 2 * m) :
    (saddlePoly R m).coeff N = 0 :=
  X_pow_dvd_iff.1 (X_pow_dvd_saddlePoly R m) N h

/-- The norm of a term on the circle `(1 + r) ^ m = 2`, at the angle `θ`. -/
theorem exists_norm_aeval_saddlePoly_le : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ (m : ℕ) (θ : ℝ), 0 < m →
    ‖aeval ((exp (log 2 / m) - 1 : ℝ) * Complex.exp (θ * Complex.I)) (saddlePoly ℝ m)‖ ≤
      C * m * exp (-(π ^ 2 / (6 * log 2)) * m) * exp (-(δ * m) * (1 - cos θ)) := by
  obtain ⟨K, hK0, hK⟩ := prod_exp_sub_one_le
  set L := log 2 with hL
  have hL0 : 0 < L := log_pos one_lt_two
  refine ⟨4 * exp (L ^ 3 / 32) ^ 4 * K ^ 2, L ^ 3 / 32, by positivity, by positivity, ?_⟩
  intro m θ hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set r := exp (L / m) - 1 with hrd
  set δ := L ^ 3 / 32 with hδ
  have hrL : L / m ≤ r := by rw [hrd]; linarith [add_one_le_exp (L / m)]
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hrL
  have hpow : ∀ i : ℕ, (1 + r) ^ i = exp (i * (L / m)) := fun i => by
    rw [hrd, add_sub_cancel, exp_nat_mul]
  set w := (r : ℂ) * Complex.exp (θ * Complex.I) with hw
  have hwn : ‖w‖ = r := by
    rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, norm_of_nonneg hr.le,
      mul_one]
  have hw1 : ‖1 + w‖ ≤ 1 + r := (norm_add_le _ _).trans (by rw [norm_one, hwn])
  have hc0 : 0 ≤ 1 - cos θ := sub_nonneg.2 (cos_le_one θ)
  have hfac : ∀ i ∈ range m, ‖(1 + w) ^ (i + 1) - 1‖ ≤
      ((1 + r) ^ (i + 1) - 1) *
        if i ∈ Ico (max 1 (m / 2)) m then exp (-δ * (1 - cos θ)) else 1 := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hS : (1 + r) ^ (i + 1) - 1 ≤ 1 := by
      rw [hpow, sub_le_iff_le_add]
      norm_num
      refine le_trans (exp_le_exp.2 ?_) (le_of_eq (exp_log two_pos))
      rw [← mul_div_assoc, div_le_iff₀ hmR, ← hL, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hL0.le
    split_ifs with hin
    · rw [mem_Ico] at hin
      refine (norm_one_add_pow_sub_one_le hr.le θ (by omega) hS).trans ?_
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hc0))
        (sub_nonneg.2 (one_le_pow₀ (by linarith)))
      have h1 : (m : ℝ) ≤ 2 * (i + 1 : ℕ) := by
        exact_mod_cast (show m ≤ 2 * (i + 1) by omega)
      have h2 : (2 : ℝ) ≤ (i + 1 : ℕ) := by exact_mod_cast (show 2 ≤ i + 1 by omega)
      have hLm : L ≤ r * m := (div_le_iff₀ hmR).1 hrL
      have hir : L / 2 ≤ (i + 1 : ℕ) * r := by nlinarith [mul_le_mul_of_nonneg_left h1 hr.le]
      have hch : ((i + 1 : ℕ) : ℝ) ^ 2 / 4 ≤ ((i + 1).choose 2 : ℕ) := by
        rw [Nat.cast_choose_two]
        nlinarith [mul_nonneg (sub_nonneg.2 h2) (Nat.cast_nonneg (α := ℝ) (i + 1))]
      have hb : L ^ 2 / 16 ≤ ((i + 1).choose 2 : ℕ) * r ^ 2 := by
        calc L ^ 2 / 16 = (L / 2) ^ 2 / 4 := by ring
          _ ≤ ((i + 1 : ℕ) * r) ^ 2 / 4 := by gcongr
          _ ≤ _ := by
              rw [mul_pow, mul_div_right_comm]
              exact mul_le_mul_of_nonneg_right hch (sq_nonneg r)
      rw [neg_le_neg_iff, hδ, show L ^ 3 / 32 = L / 2 * (L ^ 2 / 16) by ring]
      exact mul_le_mul hir hb (by positivity) (by positivity)
    · rw [mul_one]
      have hexp : ∀ {R : Type} [CommRing R] (x : R), (x + 1) ^ (i + 1) - 1 =
          ∑ j ∈ range (i + 1), x ^ (j + 1) * ((i + 1).choose (j + 1) : R) := by
        intro R _ x
        rw [add_pow, sum_range_succ']
        simp
      rw [add_comm (1 : ℂ), add_comm (1 : ℝ), hexp w, hexp r]
      exact norm_sum_le_of_le _ fun j _ => by simp [hwn]
  have hprod : ∏ i ∈ range m, ‖(1 + w) ^ (i + 1) - 1‖ ≤
      (∏ i ∈ range m, ((1 + r) ^ (i + 1) - 1)) *
        exp (-δ * (1 - cos θ)) ^ (m - max 1 (m / 2)) := by
    refine (Finset.prod_le_prod (fun i _ => norm_nonneg _) hfac).trans ?_
    rw [prod_mul_distrib, prod_ite_mem, prod_const]
    rw [show range m ∩ Ico (max 1 (m / 2)) m = Ico (max 1 (m / 2)) m by
      ext j; simp only [Finset.mem_inter, Finset.mem_range, mem_Ico]; omega, Nat.card_Ico]
  have hP : ∏ i ∈ range m, ((1 + r) ^ (i + 1) - 1) ≤
      K * √m * exp (-(π ^ 2 / (12 * L)) * m) :=
    le_trans (le_of_eq (prod_congr rfl fun i _ => by rw [hpow])) (hK m hm)
  have hP0 : 0 ≤ ∏ i ∈ range m, ((1 + r) ^ (i + 1) - 1) :=
    prod_nonneg fun i _ => sub_nonneg.2 (one_le_pow₀ (by linarith))
  have hpre : ‖1 + w‖ ^ (m + 1) ≤ 4 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hw1 _).trans ?_
    rw [hpow, show (4 : ℝ) = exp (2 * L) by rw [two_mul, exp_add, hL, exp_log two_pos]; norm_num]
    refine exp_le_exp.2 ?_
    rw [← mul_div_assoc, div_le_iff₀ hmR]
    have : ((m + 1 : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast (show m + 1 ≤ 2 * m by omega)
    nlinarith
  have hdec : (exp (-δ * (1 - cos θ)) ^ (m - max 1 (m / 2))) ^ 2 ≤
      exp δ ^ 4 * exp (-(δ * m) * (1 - cos θ)) := by
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    refine exp_le_exp.2 ?_
    have hn : (m : ℝ) ≤ 2 * (m - max 1 (m / 2) : ℕ) + 2 := by
      exact_mod_cast (show m ≤ 2 * (m - max 1 (m / 2)) + 2 by omega)
    have hd : 0 < δ := by positivity
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hn (mul_nonneg hd.le hc0),
      mul_le_mul_of_nonneg_left (show 1 - cos θ ≤ 2 by linarith [neg_one_le_cos θ]) hd.le]
  calc ‖aeval w (saddlePoly ℝ m)‖
      = ‖1 + w‖ ^ (m + 1) * (∏ i ∈ range m, ‖(1 + w) ^ (i + 1) - 1‖) ^ 2 := by
        simp [saddlePoly, norm_prod]
    _ ≤ 4 * ((∏ i ∈ range m, ((1 + r) ^ (i + 1) - 1)) *
          exp (-δ * (1 - cos θ)) ^ (m - max 1 (m / 2))) ^ 2 :=
        mul_le_mul hpre (pow_le_pow_left₀ (prod_nonneg fun i _ => norm_nonneg _) hprod 2)
          (by positivity) (by norm_num)
    _ ≤ 4 * ((K * √m * exp (-(π ^ 2 / (12 * L)) * m)) ^ 2 *
          (exp δ ^ 4 * exp (-(δ * m) * (1 - cos θ)))) := by
        rw [mul_pow]
        gcongr
    _ = _ := by
        rw [mul_pow, mul_pow, sq_sqrt hmR.le, ← exp_nat_mul _ 2]
        push_cast
        rw [show (2 : ℝ) * (-(π ^ 2 / (12 * L)) * m) = -(π ^ 2 / (6 * L)) * m by ring]
        ring

/-- The coefficient of `s ^ N` in the `m`-th term is at most
`C √m exp (-π ^ 2 m / (6 log 2)) (m / log 2) ^ N`. -/
theorem exists_coeff_saddlePoly_le : ∃ C : ℝ, 0 < C ∧ ∀ m N : ℕ, 0 < m →
    (saddlePoly ℝ m).coeff N ≤
      C * √m * exp (-(π ^ 2 / (6 * log 2)) * m) * ((m : ℝ) / log 2) ^ N := by
  obtain ⟨C, δ, hC, hδ, hb⟩ := exists_norm_aeval_saddlePoly_le
  refine ⟨C * (2 + 4 / √(8 * δ)), by positivity, fun m N hm => ?_⟩
  have hL0 : 0 < log 2 := log_pos one_lt_two
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set r := exp (log 2 / m) - 1 with hrd
  have hrL : log 2 / m ≤ r := by rw [hrd]; linarith [add_one_le_exp (log 2 / m)]
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hrL
  set M := max (max ((saddlePoly ℝ m).natDegree + 1) (N + 1)) m with hMd
  have hM : 0 < M := lt_of_lt_of_le hm (le_max_right _ _)
  have hMR : (m : ℝ) ≤ M := Nat.cast_le.2 (le_max_right _ _)
  have h1 := coeff_mul_pow_le_sum_norm (saddlePoly ℝ m) (r := r) (M := M) (N := N) hr.le
    (by omega) (by omega)
  have h2 : ∀ k ∈ range M,
      ‖aeval ((r : ℂ) * Complex.exp (2 * π * Complex.I / M) ^ k) (saddlePoly ℝ m)‖ ≤
        C * m * exp (-(π ^ 2 / (6 * log 2)) * m) *
          exp (-(δ * m) * (1 - cos (2 * π * k / M))) := by
    intro k _
    refine le_trans (le_of_eq ?_) (hb m (2 * π * k / M) hm)
    rw [← Complex.exp_nat_mul]
    congr 4
    push_cast
    ring
  have h3 : (M : ℝ) * ((saddlePoly ℝ m).coeff N * r ^ N) ≤
      C * m * exp (-(π ^ 2 / (6 * log 2)) * m) * ((2 + 4 / √(8 * δ)) * (M / √m)) := by
    refine h1.trans ((sum_le_sum h2).trans ?_)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((sum_exp_neg_one_sub_cos_le (by positivity) hM).trans ?_)
      (by positivity)
    rw [add_mul, show 8 * (δ * m) = 8 * δ * m by ring, sqrt_mul (by positivity)]
    refine add_le_add ?_ (le_of_eq (by field_simp))
    have : √(m : ℝ) ≤ M := (sqrt_le_left (Nat.cast_nonneg _)).2 (by nlinarith)
    exact le_mul_of_one_le_right zero_le_two ((one_le_div (by positivity)).2 this)
  have h4 : (saddlePoly ℝ m).coeff N * r ^ N ≤
      C * (2 + 4 / √(8 * δ)) * √m * exp (-(π ^ 2 / (6 * log 2)) * m) := by
    refine le_of_mul_le_mul_left (h3.trans_eq ?_) (Nat.cast_pos.2 hM)
    field_simp
    rw [sq_sqrt (by positivity)]
  rw [← le_div_iff₀ (pow_pos hr N)] at h4
  refine h4.trans ?_
  rw [div_eq_mul_inv, ← inv_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) (by positivity)
  rw [inv_le_comm₀ hr (by positivity), inv_div]
  exact hrL

/-- `x e ^ (1 - x) ≤ exp (-(x - 1) ^ 2 / 6)` for `0 < x ≤ 2`. -/
theorem mul_exp_one_sub_le {x : ℝ} (h0 : 0 < x) (h2 : x ≤ 2) :
    x * exp (1 - x) ≤ exp (-((x - 1) ^ 2 / 6)) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ s ^ 2 = x := ⟨√x, sqrt_pos.2 h0, sq_sqrt h0.le⟩
  have h : s ≤ exp (s - 1) := by linarith [add_one_le_exp (s - 1)]
  calc s ^ 2 * exp (1 - s ^ 2) ≤ exp (s - 1) ^ 2 * exp (1 - s ^ 2) := by gcongr
    _ = exp (-(s - 1) ^ 2) := by rw [← exp_nat_mul, ← exp_add]; push_cast; congr 1; ring
    _ ≤ _ := by
        refine exp_le_exp.2 ?_
        nlinarith [sq_nonneg (s - 3 / 2), sq_nonneg (s - 1), mul_le_mul_of_nonneg_left
          (show (s + 1) ^ 2 ≤ 6 by nlinarith [sq_nonneg (s - 3 / 2)]) (sq_nonneg (s - 1))]

/-- **The saddle point bound.** -/
theorem sum_coeff_saddlePoly_le : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
    ∑ m ∈ range (N + 1), (saddlePoly ℝ m).coeff N ≤
      C * N * (6 * N / (π ^ 2 * exp 1)) ^ N := by
  obtain ⟨C, hC, hb⟩ := exists_coeff_saddlePoly_le
  set L := log 2 with hL
  have hL0 : 0 < L := log_pos one_lt_two
  set κ := π ^ 2 / (6 * L) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ4 : κ ≤ 4 := by
    rw [hκ, div_le_iff₀ (by positivity)]
    nlinarith [pi_lt_d2, pi_pos, log_two_gt_d9]
  refine ⟨π ^ 2 * exp 1 / 6 + C * (2 + 4 * (3 / κ)), by positivity, fun N hN => ?_⟩
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set B := (6 * (N : ℝ) / (π ^ 2 * exp 1)) ^ N with hB
  have hB0 : 0 ≤ B := by positivity
  rw [sum_range_succ']
  have h0 : (saddlePoly ℝ 0).coeff N ≤ π ^ 2 * exp 1 / 6 * N * B := by
    rcases Nat.lt_or_ge N 2 with h | h
    · obtain rfl : N = 1 := by omega
      simp [saddlePoly, hB, coeff_one]
    · have : (saddlePoly ℝ 0).coeff N = 0 := by
        simp [saddlePoly, coeff_one, coeff_X]
        rw [if_neg (by omega), if_neg (by omega), add_zero]
      rw [this]
      positivity
  have hterm : ∀ m ∈ range N, (saddlePoly ℝ (m + 1)).coeff N ≤
      C * √N * B * (1 + (((m + 1 : ℕ) : ℝ) - N / κ) ^ 2 / (3 / κ * √N) ^ 2)⁻¹ := by
    intro m _
    set k := m + 1 with hk
    rcases Nat.lt_or_ge N (2 * k) with h | h
    · rw [coeff_saddlePoly_of_lt _ h]
      positivity
    have hkR : (0 : ℝ) < k := by positivity
    have hkN : 2 * (k : ℝ) ≤ N := by exact_mod_cast h
    set x := κ * k / N with hx
    have hx0 : 0 < x := by positivity
    have hx2 : x ≤ 2 := by
      rw [hx, div_le_iff₀ (by positivity)]
      nlinarith
    refine (hb k N (Nat.succ_pos m)).trans ?_
    have hid : exp (-κ * k) * ((k : ℝ) / L) ^ N = B * (x * exp (1 - x)) ^ N := by
      rw [hB, ← mul_pow, show -κ * (k : ℝ) = N * -x by rw [hx]; field_simp, exp_nat_mul,
        ← mul_pow, exp_sub, exp_neg]
      congr 1
      rw [hx, hκ]
      field_simp
    rw [mul_assoc, hid]
    have hd : (x * exp (1 - x)) ^ N ≤
        (1 + ((k : ℝ) - N / κ) ^ 2 / (3 / κ * √N) ^ 2)⁻¹ := by
      refine (pow_le_pow_left₀ (by positivity) (mul_exp_one_sub_le hx0 hx2) N).trans ?_
      rw [← exp_nat_mul, mul_neg, exp_neg]
      refine inv_anti₀ (by positivity) (le_trans ?_ (add_one_le_exp _))
      rw [add_comm]
      refine add_le_add ?_ le_rfl
      rw [mul_pow, sq_sqrt (by positivity), hx]
      field_simp
      nlinarith [sq_nonneg ((k : ℝ) * κ - N)]
    calc C * √(k : ℝ) * (B * (x * exp (1 - x)) ^ N)
        ≤ C * √(N : ℝ) * (B * (1 + ((k : ℝ) - N / κ) ^ 2 / (3 / κ * √N) ^ 2)⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) hC.le)
            (mul_le_mul_of_nonneg_left hd hB0) (by positivity) (by positivity)
      _ = _ := by ring
  have h5 : ∑ m ∈ range N, (1 + (((m + 1 : ℕ) : ℝ) - N / κ) ^ 2 / (3 / κ * √N) ^ 2)⁻¹ ≤
      (2 + 4 * (3 / κ)) * √N := by
    simp_rw [← div_pow]
    rw [← sum_image (g := Nat.succ)
      (f := fun m : ℕ => (1 + (((m : ℝ) - N / κ) / (3 / κ * √N)) ^ 2)⁻¹)
      fun x _ y _ h => Nat.succ_injective h]
    refine (sum_inv_one_add_sq_center_le (by positivity) _ _).trans ?_
    nlinarith [one_le_sqrt.2 hNR]
  have h6 : C * √N * B * ((2 + 4 * (3 / κ)) * √N) = C * (2 + 4 * (3 / κ)) * N * B := by
    linear_combination C * B * (2 + 4 * (3 / κ)) * mul_self_sqrt (Nat.cast_nonneg (α := ℝ) N)
  have h7 := (sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
  have h8 := h7.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
  linarith

end Fishburn
