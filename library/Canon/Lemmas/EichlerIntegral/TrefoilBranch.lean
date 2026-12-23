/-
The radial values of the Eichler integral of the trefoil are unbounded near every integer multiple
of 24, and single out the boundary value of the half-integral power.
-/
import Canon.Lemmas.EichlerIntegral.ShearLaw
import Canon.Lemmas.EichlerIntegral.TorusKashaev
import Canon.Lemmas.EichlerIntegral.TorusModular

/-!
# The branch of the trefoil's quantum modular law

The radial limit of the trefoil's weight `3/2` Eichler integral at `a/N` is a sum of Bernoulli
polynomials over a period.  A finite Fourier coefficient of these values grows quadratically in
`N`, so they are unbounded, hence agree with no continuous function near `0`.  It follows that
the law of modularity fails for the power with the other boundary value.
-/

open Filter Topology Complex Finset Real
open scoped MatrixGroups

noncomputable section

namespace EichlerIntegral

/-- The term `χ(n) exp (2πi a n² / (24 N))` of the trefoil at the rational number `a/N`. -/
def trefoilCoeff (a : ℤ) (N n : ℕ) : ℂ :=
  (torusSign 2 3 n : ℂ) * cexp (2 * π * I * a * (n : ℂ) ^ 2 / (24 * N))

/-- The sign of the trefoil vanishes off the residues `1`, `5`, `7`, `11` modulo `12`. -/
theorem torusSign_two_three (n : ℕ) : torusSign 2 3 n =
    if n % 12 = 1 ∨ n % 12 = 11 then 1 else if n % 12 = 5 ∨ n % 12 = 7 then -1 else 0 := by
  simp only [torusSign, residueInd]
  split_ifs <;> omega

/-- The coefficients at `a/N` have period `12 N`. -/
theorem trefoilCoeff_periodic (a : ℤ) {N : ℕ} (hN : 1 ≤ N) :
    Function.Periodic (trefoilCoeff a N) (12 * N) := fun n => by
  have hs : torusSign 2 3 (n + 12 * N) = torusSign 2 3 n := by
    rw [torusSign_two_three, torusSign_two_three, Nat.add_mul_mod_self_left]
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [trefoilCoeff, hs]
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  exact ⟨a * (n + 6 * N), by push_cast; field_simp; ring⟩

/-- The coefficients at `a/N` sum to zero over a period. -/
theorem sum_trefoilCoeff (a : ℤ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ range (12 * N), trefoilCoeff a N n = 0 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hzero := sum_torusSign_mul_eq_zero (p := 2) (q := 3) (K := 24 * N) le_rfl (by norm_num)
    (by norm_num) (by positivity) ⟨2 * N, by ring⟩
    (φ := fun n => cexp (2 * π * I * a * (n : ℂ) ^ 2 / (24 * N))) ?_
  · rw [show 24 * N = 12 * N + 12 * N by ring, sum_range_add] at hzero
    have hper : ∀ n, trefoilCoeff a N (12 * N + n) = trefoilCoeff a N n := fun n => by
      rw [add_comm]; exact trefoilCoeff_periodic a hN n
    simp only [trefoilCoeff] at hper ⊢
    simp only [hper] at hzero
    linear_combination hzero / 2
  · intro i j hij
    obtain ⟨c, hc⟩ : ((24 * N : ℕ) : ℤ) ∣ (i * i : ℕ) - (j * j : ℕ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [sub_eq_zero] using hij
    rw [exp_eq_exp_iff_exists_int]
    refine ⟨a * c, ?_⟩
    have hc' := congrArg (Int.cast : ℤ → ℂ) hc
    push_cast at hc' ⊢
    field_simp
    linear_combination (a : ℂ) * hc'

/-- **The value at a rational number.** The radial limit at `a/N` is
`-(1/(24 N)) ∑ (n² - 12 N n) χ(n) exp (2πi a n² / (24 N))` over `n < 12 N`. -/
theorem tendsto_trefoil_div (a : ℤ) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun y : ℝ => ∑' n : ℕ, (n : ℂ) * (torusSign 2 3 n : ℂ) *
        cexp (2 * π * I * ((((a : ℚ) / N : ℚ) : ℂ) + y * I) * (n : ℂ) ^ 2 / 24)) (𝓝[>] 0)
      (𝓝 (-(∑ n ∈ range (12 * N), ((n : ℂ) ^ 2 - 12 * N * n) * trefoilCoeff a N n) /
        (24 * N))) := by
  obtain ⟨hs, hcone⟩ := tendsto_torusRate (p := 2) (q := 3) le_rfl (by norm_num)
  have h := tendsto_tsum_mul_nat_mul_exp_sq (show 0 < 12 * N by omega)
    (trefoilCoeff_periodic a hN) (sum_trefoilCoeff a hN) one_pos hs hcone
  convert h using 2 with y
  · refine tsum_congr fun n => ?_
    rw [trefoilCoeff, mul_assoc, mul_assoc (torusSign 2 3 n : ℂ), mul_left_comm (n : ℂ)]
    congr 1
    rw [mul_left_comm]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
    linear_combination (24 * y * (n : ℂ) ^ 2 * N) * I_sq
  · push_cast; ring

/-- The sum of all `K`-th roots `exp (2πi a j/K)` over `a < K` is `K` if `K ∣ j` and else `0`. -/
theorem sum_exp_int_mul {K : ℕ} (hK : 0 < K) (j : ℤ) :
    ∑ a ∈ range K, cexp (2 * π * I * a * j / K) = if (K : ℤ) ∣ j then (K : ℂ) else 0 := by
  have hK' : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  set r := cexp (2 * π * I * j / K)
  have hr : ∀ a : ℕ, cexp (2 * π * I * a * j / K) = r ^ a := fun a => by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  simp only [hr]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have : r = 1 := exp_eq_one_iff.2 ⟨k, by push_cast; field_simp⟩
    simp [this]
  · have hne : r ≠ 1 := fun h1 => by
      obtain ⟨k, hk⟩ := exp_eq_one_iff.1 h1
      refine h ⟨k, ?_⟩
      have h2 : (j : ℂ) = ((K : ℤ) * k : ℤ) := by
        field_simp at hk
        push_cast
        exact hk
      exact_mod_cast h2
    have hpow : r ^ K = 1 := by
      rw [← Complex.exp_nat_mul]
      exact exp_eq_one_iff.2 ⟨j, by field_simp⟩
    rw [geom_sum_eq hne, hpow, sub_self, zero_div]

/-- The square roots of `1` modulo `24 N`, `N` a power of `13`, that lie below `12 N` and are
prime to `6`. -/
theorem mem_roots {N n k : ℕ} (h12 : N % 12 = 1) (hk : N = 13 ^ k) (hn : n < 12 * N)
    (hd : ((24 * N : ℕ) : ℤ) ∣ (n : ℤ) ^ 2 - 1) (hs : torusSign 2 3 n ≠ 0) :
    n = 1 ∨ n = 4 * N + 1 ∨ n = 6 * N + 1 ∨ n = 10 * N + 1 ∨
      n + 1 = 2 * N ∨ n + 1 = 6 * N ∨ n + 1 = 8 * N ∨ n + 1 = 12 * N := by
  have hp : Prime (13 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
  have hN' : (N : ℤ) = (13 : ℤ) ^ k := by simp [hk]
  have hdN : (13 : ℤ) ^ k ∣ ((n : ℤ) - 1) * ((n : ℤ) + 1) := by
    refine (Dvd.intro_left 24 ?_).trans (hd.trans (dvd_of_eq (by ring)))
    push_cast [hN']; ring
  have hn12 : n % 12 = 1 ∨ n % 12 = 11 ∨ n % 12 = 5 ∨ n % 12 = 7 := by
    by_contra h
    simp only [not_or] at h
    simp [torusSign_two_three, h] at hs
  clear hs hd
  have hN0 : (0 : ℤ) ≤ N := by positivity
  by_cases h13 : (13 : ℤ) ∣ (n : ℤ) - 1
  · have hnd : ¬ (13 : ℤ) ∣ (n : ℤ) + 1 := by omega
    obtain ⟨c, hc⟩ := hp.pow_dvd_of_dvd_mul_right k hnd hdN
    rw [← hN'] at hc
    clear hdN hN' hk hnd h13
    have hc0 : 0 ≤ c := by
      by_contra h
      have := mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) hN0
      omega
    have hc12 : c < 12 := by
      by_contra h
      have := mul_le_mul_of_nonneg_left (show (12 : ℤ) ≤ c by omega) hN0
      omega
    interval_cases c <;> omega
  · obtain ⟨c, hc⟩ := hp.pow_dvd_of_dvd_mul_left k h13 hdN
    rw [← hN'] at hc
    clear hdN hN' hk h13
    have hc0 : 1 ≤ c := by
      by_contra h
      have := mul_le_mul_of_nonneg_left (show c ≤ 0 by omega) hN0
      omega
    have hc12 : c ≤ 12 := by
      by_contra h
      have := mul_le_mul_of_nonneg_left (show (13 : ℤ) ≤ c by omega) hN0
      omega
    interval_cases c <;> omega

/-- The weighted sum over these square roots is `96 N²`. -/
theorem sum_roots {N : ℕ} (h1 : 1 < N) (h12 : N % 12 = 1) (k : ℕ) (hk : N = 13 ^ k) :
    ∑ n ∈ range (12 * N), (if ((24 * N : ℕ) : ℤ) ∣ (n : ℤ) ^ 2 - 1 then
      ((n : ℂ) ^ 2 - 12 * N * n) * (torusSign 2 3 n : ℂ) else 0) = 96 * (N : ℂ) ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, N = 12 * m + 1 := ⟨N / 12, by omega⟩
  set S : Finset ℕ :=
    {1, 4 * N + 1, 6 * N + 1, 10 * N + 1, 2 * N - 1, 6 * N - 1, 8 * N - 1, 12 * N - 1} with hS
  rw [← sum_subset (s₁ := S) (fun n hn => by
    simp only [hS, mem_insert, Finset.mem_singleton] at hn; rw [Finset.mem_range]; omega)
    fun n hn hnS => ?_]
  swap
  · split_ifs with hd
    · by_cases hs : torusSign 2 3 n = 0
      · simp [hs]
      · refine absurd ?_ hnS
        have := mem_roots h12 hk (Finset.mem_range.1 hn) hd hs
        simp only [hS, mem_insert, Finset.mem_singleton]
        omega
    · rfl
  have hW : ∀ n ∈ S, ((24 * N : ℕ) : ℤ) ∣ (n : ℤ) ^ 2 - 1 := by
    intro n hn
    simp only [hS, mem_insert, Finset.mem_singleton] at hn
    rw [show ((24 * N : ℕ) : ℤ) = 24 * (12 * m + 1) by rw [hm]; push_cast; ring]
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> subst hm
    · exact ⟨0, by norm_num⟩
    · exact ⟨8 * m + 1, by push_cast; ring⟩
    · exact ⟨18 * m + 2, by push_cast; ring⟩
    · exact ⟨50 * m + 5, by push_cast; ring⟩
    · exact ⟨2 * m, by rw [Nat.cast_sub (by omega)]; push_cast; ring⟩
    · exact ⟨18 * m + 1, by rw [Nat.cast_sub (by omega)]; push_cast; ring⟩
    · exact ⟨32 * m + 2, by rw [Nat.cast_sub (by omega)]; push_cast; ring⟩
    · exact ⟨72 * m + 5, by rw [Nat.cast_sub (by omega)]; push_cast; ring⟩
  rw [sum_congr rfl fun n hn => if_pos (hW n hn)]
  have ht : ∀ j r, j % 12 = r → torusSign 2 3 j =
      if r = 1 ∨ r = 11 then 1 else if r = 5 ∨ r = 7 then -1 else 0 := fun j r h => by
    rw [torusSign_two_three, h]
  simp only [hS]
  iterate 7 rw [sum_insert (by simp only [mem_insert, Finset.mem_singleton]; omega)]
  rw [sum_singleton, ht 1 1 (by omega), ht (4 * N + 1) 5 (by omega), ht (6 * N + 1) 7 (by omega),
    ht (10 * N + 1) 11 (by omega), ht (2 * N - 1) 1 (by omega), ht (6 * N - 1) 5 (by omega),
    ht (8 * N - 1) 7 (by omega), ht (12 * N - 1) 11 (by omega)]
  norm_num only
  push_cast [Nat.cast_sub (show 1 ≤ 2 * N by omega), Nat.cast_sub (show 1 ≤ 6 * N by omega),
    Nat.cast_sub (show 1 ≤ 8 * N by omega), Nat.cast_sub (show 1 ≤ 12 * N by omega)]
  simp
  ring

variable {f : ℚ → ℂ}

/-- The radial values of the trefoil are unbounded. -/
theorem trefoil_unbounded
    (hf : ∀ x : ℚ, Tendsto (fun y : ℝ => ∑' n : ℕ, (n : ℂ) * (torusSign 2 3 n : ℂ) *
      cexp (2 * π * I * ((x : ℂ) + y * I) * (n : ℂ) ^ 2 / 24)) (𝓝[>] 0) (𝓝 (f x))) (B : ℝ) :
    ∃ x, B < ‖f x‖ := by
  by_contra hB
  push Not at hB
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 13)
  set k := k₀ + 1
  have hk : B < (13 : ℝ) ^ k := hk₀.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  set N := 13 ^ k with hNdef
  have hN : 1 ≤ N := Nat.one_le_pow _ _ (by norm_num)
  have hN12 : N % 12 = 1 := by simp [hNdef, Nat.pow_mod]
  set W : ℕ → ℂ := fun n => if ((24 * N : ℕ) : ℤ) ∣ (n : ℤ) ^ 2 - 1 then
    ((n : ℂ) ^ 2 - 12 * N * n) * (torusSign 2 3 n : ℂ) else 0 with hW
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hfour : ∑ a ∈ range (24 * N), f ((a : ℤ) / N) * cexp (-(2 * π * I * a / (24 * N))) =
      -∑ n ∈ range (12 * N), W n := by
    have hval : ∀ a : ℕ, f ((a : ℤ) / N) =
        -(∑ n ∈ range (12 * N), ((n : ℂ) ^ 2 - 12 * N * n) * trefoilCoeff a N n) / (24 * N) :=
      fun a => tendsto_nhds_unique (hf _) (tendsto_trefoil_div a hN)
    simp only [hval, neg_div, neg_mul, sum_div, sum_mul, sum_neg_distrib]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    have hterm : ∀ a : ℕ, ((n : ℂ) ^ 2 - 12 * N * n) * trefoilCoeff a N n / (24 * N) *
        cexp (-(2 * π * I * a / (24 * N))) = ((n : ℂ) ^ 2 - 12 * N * n) *
          (torusSign 2 3 n : ℂ) / (24 * N) *
          cexp (2 * π * I * a * (((n : ℤ) ^ 2 - 1 : ℤ) : ℂ) / ((24 * N : ℕ) : ℂ)) := by
      intro a
      rw [show (2 * π * I * a * (((n : ℤ) ^ 2 - 1 : ℤ) : ℂ) / ((24 * N : ℕ) : ℂ)) =
        2 * π * I * (a : ℤ) * (n : ℂ) ^ 2 / (24 * N) + -(2 * π * I * a / (24 * N)) by
          push_cast; ring, Complex.exp_add, trefoilCoeff]
      ring
    simp only [hterm, ← mul_sum, sum_exp_int_mul (show 0 < 24 * N by omega), hW]
    split_ifs
    · push_cast; field_simp
    · simp
  have hsum : ∑ n ∈ range (12 * N), W n = 96 * (N : ℂ) ^ 2 :=
      sum_roots (Nat.one_lt_pow (by omega) (by norm_num)) hN12 k hNdef
  have hle := (norm_sum_le _ _).trans (sum_le_sum fun a (_ : a ∈ range (24 * N)) =>
    show ‖f ((a : ℤ) / N) * cexp (-(2 * π * I * a / (24 * N)))‖ ≤ B by
      rw [norm_mul, show (-(2 * π * I * (a : ℂ) / (24 * N))) =
        ((-(2 * π * a / (24 * N)) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, mul_one]
      exact hB _)
  rw [hfour, norm_neg, hsum, sum_const, card_range, nsmul_eq_mul, norm_mul, norm_pow,
    Complex.norm_natCast, Complex.norm_ofNat] at hle
  have hBN : B < N := by simpa [hNdef] using hk
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  push_cast at hle
  nlinarith

/-- The radial values of the trefoil have period `24`. -/
theorem trefoil_periodic
    (hf : ∀ x : ℚ, Tendsto (fun y : ℝ => ∑' n : ℕ, (n : ℂ) * (torusSign 2 3 n : ℂ) *
      cexp (2 * π * I * ((x : ℂ) + y * I) * (n : ℂ) ^ 2 / 24)) (𝓝[>] 0) (𝓝 (f x)))
    (x : ℚ) (k : ℤ) : f (x + 24 * k) = f x := by
  refine tendsto_nhds_unique (hf _) ((hf x).congr fun y => tsum_congr fun n => ?_)
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  exact ⟨-(k * n ^ 2), by push_cast; ring⟩

/-- The radial values of the trefoil obey the law of weight `3/2` at the lower shears by multiples
of `24`. -/
theorem hasShearLaw_trefoil
    (hf : ∀ x : ℚ, Tendsto (fun y : ℝ => ∑' n : ℕ, (n : ℂ) * (torusSign 2 3 n : ℂ) *
      cexp (2 * π * I * ((x : ℂ) + y * I) * (n : ℂ) ^ 2 / 24)) (𝓝[>] 0) (𝓝 (f x))) :
    HasShearLaw 3 24 f := by
  obtain ⟨ε, hε, hmod, -⟩ := exists_quantum_modular_torus (p := 2) (q := 3) le_rfl (by norm_num)
    (by norm_num) (f := f) fun x => by convert hf x using 7; norm_num
  exact hasShearLaw_of_gamma hε hmod

/-- **No continuity at `0`:** the radial values of the trefoil agree with no function continuous
at `0` on the rational numbers of a neighbourhood of `0`. -/
theorem trefoil_not_continuousAt_zero
    (hf : ∀ x : ℚ, Tendsto (fun y : ℝ => ∑' n : ℕ, (n : ℂ) * (torusSign 2 3 n : ℂ) *
      cexp (2 * π * I * ((x : ℂ) + y * I) * (n : ℂ) ^ 2 / 24)) (𝓝[>] 0) (𝓝 (f x)))
    {g : ℝ → ℂ} (hg : ContinuousAt g 0) :
    ¬ ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x : ℚ, (x : ℝ) = r → f x = g r :=
  (hasShearLaw_trefoil hf).not_continuousAt_zero (by norm_num) (trefoil_periodic hf)
    (trefoil_unbounded hf) hg

/-- **The principal power serves no subgroup of finite index:** there are no such subgroup and
constants `v` for which the values obey the law with the principal power `(cx + d) ^ (-3/2)` at
every element with `0 < c`. -/
theorem trefoil_no_principal_law
    (hf : ∀ x : ℚ, Tendsto (fun y : ℝ => ∑' n : ℕ, (n : ℂ) * (torusSign 2 3 n : ℂ) *
      cexp (2 * π * I * ((x : ℂ) + y * I) * (n : ℂ) ^ 2 / 24)) (𝓝[>] 0) (𝓝 (f x)))
    (Γ : Subgroup SL(2, ℤ)) (hΓ : Γ.FiniteIndex) (v : Γ → ℂ) :
    ¬ ∀ γ : Γ, 0 < γ.1.1 1 0 → ∃ h : ℝ → ℂ,
      AnalyticOnNhd ℝ h {x : ℝ | (γ.1.1 1 0 : ℝ) * x + γ.1.1 1 1 ≠ 0} ∧
        ∀ x : ℚ, (γ.1.1 1 0 : ℚ) * x + γ.1.1 1 1 ≠ 0 →
          h x = f x - v γ * (((γ.1.1 1 0 : ℝ) * x + γ.1.1 1 1 : ℝ) : ℂ) ^ (-((3 / 2 : ℝ) : ℂ)) *
            f (((γ.1.1 0 0 : ℚ) * x + γ.1.1 0 1) / ((γ.1.1 1 0 : ℚ) * x + γ.1.1 1 1)) :=
  fun hall => (hasShearLaw_trefoil hf).not_principal (by decide) (by norm_num)
    (trefoil_periodic hf) (trefoil_unbounded hf) Γ hΓ v fun γ hγ =>
      let ⟨h, hh, heq⟩ := hall γ hγ
      ⟨h, hh.continuousOn, heq⟩

end EichlerIntegral
