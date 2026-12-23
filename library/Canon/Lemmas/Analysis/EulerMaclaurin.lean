import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The Euler–Maclaurin formula to all orders

A function is given together with an antiderivative and its derivatives as a sequence `F`, so
that `F (i + 1)` is the derivative of `F i` and `F 1` is the function to sum.  Then the sum of
`F 1` over an arithmetic progression is `∑ i ≤ m, B i / i !` times the increments of `F i`, with
an error controlled by `F (m + 1)`.

## Main results

* `EulerMaclaurin.exists_abs_apply_sub_le`: one interval of the formula.
* `EulerMaclaurin.exists_abs_mul_sum_sub_le`: the formula for `N` intervals of length `h`.
* `EulerMaclaurin.exists_abs_sum_Ico_sub_sub_le`: the asymptotic formula with its constant, for
  a function on `[1, ∞)` whose high derivative decays.
-/

noncomputable section

open Set Finset MeasureTheory intervalIntegral
open scoped Nat Interval

namespace EulerMaclaurin

/-- The Euler–Maclaurin main term of order `m` of the sequence `F` at the point `x`, with
step `h`. -/
def mainTerm (F : ℕ → ℝ → ℝ) (h : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), (bernoulli i : ℝ) / i ! * h ^ i * F i x

/-- The divided Bernoulli polynomial of order `m + 1` is an antiderivative of that of order
`m`. -/
theorem hasDerivAt_bernoulliFun_div_factorial (m : ℕ) (x : ℝ) :
    HasDerivAt (fun x ↦ bernoulliFun (m + 1) x / (m + 1) !) (bernoulliFun m x / m !) x := by
  refine ((hasDerivAt_bernoulliFun (m + 1) x).div_const _).congr_deriv ?_
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  field_simp

/-- The Euler–Maclaurin identity on the unit interval. -/
theorem apply_zero_eq_mainTerm_add_integral {G : ℕ → ℝ → ℝ} {m : ℕ} (hm : m ≠ 0)
    (hG : ∀ i ≤ m + 1, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (G i) (G (i + 1) x) x) :
    G 1 0 = mainTerm G 1 m 1 - mainTerm G 1 m 0 +
      (-1) ^ (m + 1) * ∫ x in (0 : ℝ)..1, bernoulliFun m x / m ! * G (m + 1) x := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction n with
  | zero =>
    have hc : IntervalIntegrable (G 2) volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        fun x hx ↦ (hG 2 (by omega) x hx).continuousAt.continuousWithinAt
    have hc1 : IntervalIntegrable (G 1) volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        fun x hx ↦ (hG 1 (by omega) x hx).continuousAt.continuousWithinAt
    have hI := integral_mul_deriv_eq_deriv_mul (u := fun x : ℝ ↦ x - 1 / 2) (u' := fun _ ↦ 1)
      (v := G 1) (v' := G 2) (a := 0) (b := 1)
      (fun x _ ↦ (hasDerivAt_id x).sub_const _)
      (fun x hx ↦ hG 1 (by omega) x (by rwa [Set.uIcc_of_le zero_le_one] at hx))
      intervalIntegrable_const hc
    have hJ : ∫ x in (0 : ℝ)..1, G 1 x = G 0 1 - G 0 0 :=
      integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ hG 0 (by omega) x (by rwa [Set.uIcc_of_le zero_le_one] at hx)) hc1
    simp only [one_mul, hJ] at hI
    have hu : ∀ x : ℝ, bernoulliFun (0 + 1) x / (0 + 1) ! = x - 1 / 2 := fun x ↦ by simp
    simp only [hu]
    rw [hI]
    simp [mainTerm, Finset.sum_range_succ]
    ring
  | succ n ih =>
    have ih' := ih fun i hi ↦ hG i (by omega)
    have hc : IntervalIntegrable (G (n + 1 + 2)) volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        fun x hx ↦ (hG _ (by omega) x hx).continuousAt.continuousWithinAt
    have hI := integral_mul_deriv_eq_deriv_mul
      (u := fun x ↦ bernoulliFun (n + 1 + 1) x / (n + 1 + 1) !)
      (u' := fun x ↦ bernoulliFun (n + 1) x / (n + 1) !)
      (v := G (n + 1 + 1)) (v' := G (n + 1 + 2)) (a := 0) (b := 1)
      (fun x _ ↦ hasDerivAt_bernoulliFun_div_factorial _ x)
      (fun x hx ↦ hG (n + 1 + 1) (by omega) x (by rwa [Set.uIcc_of_le zero_le_one] at hx))
      (((continuous_bernoulliFun _).div_const _).intervalIntegrable _ _) hc
    rw [bernoulliFun_endpoints_eq_of_ne_one (by omega), bernoulliFun_eval_zero] at hI
    have hs : (-1 : ℝ) ^ (n + 1 + 1) * (bernoulli (n + 1 + 1) : ℝ) = bernoulli (n + 1 + 1) := by
      rcases Nat.even_or_odd (n + 1 + 1) with he | ho
      · rw [he.neg_one_pow, one_mul]
      · simp [bernoulli_eq_zero_of_odd ho (by omega)]
    have hM : ∀ x, mainTerm G 1 (n + 1 + 1) x =
        mainTerm G 1 (n + 1) x + (bernoulli (n + 1 + 1) : ℝ) / (n + 1 + 1) ! * G (n + 1 + 1) x :=
      fun x ↦ by simp [mainTerm, Finset.sum_range_succ _ (n + 1 + 1)]
    rw [hM, hM, hI, ih']
    linear_combination ((G (n + 1 + 1) 0 - G (n + 1 + 1) 1) / (n + 1 + 1) !) * (-hs)

/-- The bound of the error of order `m` on one interval. -/
theorem exists_abs_bernoulliFun_div_factorial_le (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (0 : ℝ) 1, |bernoulliFun m x / m !| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun x : ℝ ↦ bernoulliFun m x / m !) (s := Icc (0 : ℝ) 1)
    ((continuous_bernoulliFun m).div_const _).continuousOn
  exact ⟨M, (norm_nonneg _).trans (hM 0 (left_mem_Icc.2 zero_le_one)), fun x hx ↦ hM x hx⟩

/-- The Euler–Maclaurin formula on one interval `[c, c + h]`, with a bound of its error. -/
theorem exists_abs_apply_sub_le {m : ℕ} (hm : m ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (F : ℕ → ℝ → ℝ) (c h K : ℝ), 0 ≤ h →
      (∀ i ≤ m + 1, ∀ x ∈ Icc c (c + h), HasDerivAt (F i) (F (i + 1) x) x) →
      (∀ x ∈ Icc c (c + h), |F (m + 1) x| ≤ K) →
      |h * F 1 c - (mainTerm F h m (c + h) - mainTerm F h m c)| ≤ M * (h ^ (m + 1) * K) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_bernoulliFun_div_factorial_le m
  refine ⟨M, hM0, fun F c h K hh hF hK ↦ ?_⟩
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1, c + x * h ∈ Icc c (c + h) := fun x hx ↦
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  set G : ℕ → ℝ → ℝ := fun i x ↦ h ^ i * F i (c + x * h) with hGdef
  have hG : ∀ i ≤ m + 1, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (G i) (G (i + 1) x) x := fun i hi x hx ↦ by
    have := ((hF i hi _ (hmem x hx)).comp x (((hasDerivAt_id x).mul_const h).const_add c)).const_mul
      (h ^ i)
    refine this.congr_deriv ?_
    simp [hGdef, pow_succ]
    ring
  have key := apply_zero_eq_mainTerm_add_integral hm hG
  have h0 : mainTerm G 1 m 0 = mainTerm F h m c := by
    simp [mainTerm, hGdef, mul_assoc]
  have h1 : mainTerm G 1 m 1 = mainTerm F h m (c + h) := by
    simp [mainTerm, hGdef, mul_assoc]
  have hb : ∀ x ∈ Ι (0 : ℝ) 1, ‖bernoulliFun m x / m ! * G (m + 1) x‖ ≤ M * (h ^ (m + 1) * K) := by
    intro x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, hGdef, abs_mul,
      abs_of_nonneg (pow_nonneg hh _)]
    exact mul_le_mul (hM x hx') (mul_le_mul_of_nonneg_left (hK _ (hmem x hx')) (pow_nonneg hh _))
      (by positivity) hM0
  have hint := norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hint
  rw [h0, h1] at key
  simp only [hGdef, pow_one, zero_mul, add_zero] at key
  simp only [hGdef] at hint
  rw [key, add_sub_cancel_left, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hint

/-- The Euler–Maclaurin formula for `N` intervals of length `h` from `a`. -/
theorem exists_abs_mul_sum_sub_le {m : ℕ} (hm : m ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (F : ℕ → ℝ → ℝ) (a h K : ℝ) (N : ℕ), 0 ≤ h →
      (∀ i ≤ m + 1, ∀ x ∈ Icc a (a + N * h), HasDerivAt (F i) (F (i + 1) x) x) →
      (∀ x ∈ Icc a (a + N * h), |F (m + 1) x| ≤ K) →
      |h * ∑ j ∈ Finset.range N, F 1 (a + j * h) -
        (mainTerm F h m (a + N * h) - mainTerm F h m a)| ≤ M * (N * (h ^ (m + 1) * K)) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_apply_sub_le hm
  refine ⟨M, hM0, fun F a h K N hh hF hK ↦ ?_⟩
  have htel : mainTerm F h m (a + N * h) - mainTerm F h m a = ∑ j ∈ Finset.range N,
      (mainTerm F h m (a + j * h + h) - mainTerm F h m (a + j * h)) := by
    have := Finset.sum_range_sub (fun j : ℕ ↦ mainTerm F h m (a + j * h)) N
    simpa [add_mul, add_assoc] using this.symm
  rw [htel, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _j ∈ Finset.range N, M * (h ^ (m + 1) * K) := sum_le_sum fun j hj ↦ by
        have hjN : (j : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hj
        have hsub : Icc (a + j * h) (a + j * h + h) ⊆ Icc a (a + N * h) :=
          Icc_subset_Icc (le_add_of_nonneg_right (by positivity)) (by nlinarith)
        exact hM F _ h K hh (fun i hi x hx ↦ hF i hi x (hsub hx)) fun x hx ↦ hK x (hsub hx)
    _ = M * (N * (h ^ (m + 1) * K)) := by
      rw [sum_const, Finset.card_range, nsmul_eq_mul]
      ring

/-- The asymptotic Euler–Maclaurin formula: if `F (m + 1) x` is at most `K / x ^ (p + 2)` for
`x ≥ 1`, then the sum of `F 1` over `1 ≤ j < N` is the main term at `N` plus a constant, up to
`O (N ^ (-p))`. -/
theorem exists_abs_sum_Ico_sub_sub_le {F : ℕ → ℝ → ℝ} {m p : ℕ} {K : ℝ} (hm : m ≠ 0)
    (hF : ∀ i ≤ m + 1, ∀ x, 1 ≤ x → HasDerivAt (F i) (F (i + 1) x) x)
    (hK : ∀ x, 1 ≤ x → |F (m + 1) x| ≤ K / x ^ (p + 2)) :
    ∃ C K' : ℝ, ∀ N : ℕ, 1 ≤ N →
      |∑ j ∈ Finset.Ico 1 N, F 1 j - mainTerm F 1 m N - C| ≤ K' / (N : ℝ) ^ p := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_apply_sub_le hm
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 1 le_rfl)
  set S : ℕ → ℝ := fun N ↦ ∑ j ∈ Finset.Ico 1 N, F 1 j - mainTerm F 1 m N with hS
  set r : ℕ → ℝ := fun k ↦ S (k + 2) - S (k + 1) with hr
  have hrb : ∀ k : ℕ, |r k| ≤ M * K * (1 / ((k : ℝ) + 1) ^ (p + 2)) := by
    intro k
    have hk : (1 : ℝ) ≤ (k + 1 : ℝ) := le_add_of_nonneg_left k.cast_nonneg
    have := hM F (k + 1) 1 (K / ((k : ℝ) + 1) ^ (p + 2)) zero_le_one
      (fun i hi x hx ↦ hF i hi x (hk.trans hx.1))
      fun x hx ↦ (hK x (hk.trans hx.1)).trans
        (div_le_div_of_nonneg_left hK0 (by positivity)
          (pow_le_pow_left₀ (by positivity) hx.1 _))
    rw [one_mul, one_pow, one_mul] at this
    refine (le_of_eq ?_).trans (this.trans_eq (by ring))
    simp only [hr, hS, sum_Ico_succ_top (show 1 ≤ k + 1 by omega)]
    push_cast
    ring_nf
  have hsumB : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
    simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  have hle : ∀ n k : ℕ, |r (k + n)| ≤ M * K / ((n : ℝ) + 1) ^ p * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro n k
    refine (hrb (k + n)).trans ?_
    have h1 : ((n : ℝ) + 1) ^ p ≤ (((k + n : ℕ) : ℝ) + 1) ^ p :=
      pow_le_pow_left₀ (by positivity) (by push_cast; linarith [k.cast_nonneg (α := ℝ)]) _
    have h2 : ((k : ℝ) + 1) ^ 2 ≤ (((k + n : ℕ) : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by push_cast; linarith [n.cast_nonneg (α := ℝ)]) _
    rw [div_mul_div_comm, mul_one, mul_one_div, pow_add]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul h1 h2 (by positivity) (by positivity))
  have hr' : Summable r :=
    Summable.of_norm_bounded (hsumB.mul_left (M * K)) fun k ↦ by simpa using hle 0 k
  refine ⟨S 1 + ∑' k, r k, M * K * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2, fun N hN ↦ ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have htel : S (n + 1) = S 1 + ∑ k ∈ Finset.range n, r k := by
    rw [Finset.sum_range_sub (fun k ↦ S (k + 1)) n]
    ring
  have hsplit := hr'.sum_add_tsum_nat_add n
  have key : S (n + 1) - (S 1 + ∑' k, r k) = -∑' k, r (k + n) := by
    rw [htel]
    linarith
  show |S (n + 1) - _| ≤ _
  rw [key, abs_neg]
  calc |∑' k, r (k + n)| ≤ ∑' k : ℕ, M * K / ((n : ℝ) + 1) ^ p * (1 / ((k : ℝ) + 1) ^ 2) :=
        tsum_of_norm_bounded (f := fun k ↦ r (k + n)) (hsumB.mul_left _).hasSum
          fun k ↦ hle n k
    _ = _ := by
      rw [tsum_mul_left]
      push_cast
      ring

end EulerMaclaurin
