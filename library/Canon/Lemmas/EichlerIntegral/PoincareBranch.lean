/-
The radial limits of the false theta series of the Poincaré sphere are unbounded, and single out
the boundary value of the half-integral power.
-/
import Canon.Lemmas.EichlerIntegral.BrieskornGauss.PoincareRadial
import Canon.Lemmas.EichlerIntegral.PeriodicModular
import Canon.Lemmas.EichlerIntegral.TrefoilBranch

/-!
# The branch of the quantum modular law of the Poincaré sphere

The radial limit at `a/N` of the false theta series of weight `1/2` is a sum over a period.  For `N`
a power of `61` as many finite Fourier coefficients of these values as one likes are `4`, so by
Bessel's inequality the values are unbounded.  It follows that they agree with no continuous
function near `0`, and that their law of modularity fails for the principal power.

## Main results

* `EichlerIntegral.poincare_unbounded`: the radial limits are unbounded.
* `EichlerIntegral.poincare_no_principal_law`: the principal power obeys no law.
-/

open Filter Topology Complex Finset Real
open scoped MatrixGroups ComplexConjugate

noncomputable section

namespace EichlerIntegral

/-- The term `χ(n) exp (πi a n² / (60 N))` of the Poincaré sphere at the rational number `a/N`. -/
def poincareCoeff (a : ℤ) (N n : ℕ) : ℂ :=
  poincareSign ℂ n * cexp (2 * π * I * a * (n : ℂ) ^ 2 / (120 * N))

/-- The coefficients at `a/N` have period `60 N`. -/
theorem poincareCoeff_periodic (a : ℤ) {N : ℕ} (hN : 1 ≤ N) :
    Function.Periodic (poincareCoeff a N) (60 * N) := fun n => by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [poincareCoeff, poincareSign, Nat.add_mul_mod_self_left]
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  exact ⟨a * (n + 30 * N), by push_cast; field_simp; ring⟩

/-- The coefficients at `a/N` sum to zero over a period. -/
theorem sum_poincareCoeff (a : ℤ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ range (60 * N), poincareCoeff a N n = 0 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hrefl : ∀ n ∈ range (60 * N), poincareCoeff a N (60 * N - 1 - n) =
      -poincareCoeff a N (n + 1) := fun n hn => by
    have hn' := Finset.mem_range.1 hn
    rw [poincareCoeff, poincareCoeff, poincareSign_sub (R := ℂ) (m := n + 1) ⟨N, by omega⟩, neg_mul]
    congr 2
    rw [exp_eq_exp_iff_exists_int]
    refine ⟨a * (30 * N - (n + 1)), ?_⟩
    rw [show ((60 * N - 1 - n : ℕ) : ℂ) = 60 * N - (n + 1) by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring]
    push_cast
    field_simp
    ring
  have h1 := sum_range_reflect (poincareCoeff a N) (60 * N)
  rw [sum_congr rfl hrefl, sum_neg_distrib] at h1
  have h0 : poincareCoeff a N 0 = 0 := by simp [poincareCoeff, poincareSign]
  have h2 := sum_range_succ' (poincareCoeff a N) (60 * N)
  rw [sum_range_succ, show poincareCoeff a N (60 * N) = 0 by
    simpa [h0] using poincareCoeff_periodic a hN 0, h0, add_zero, add_zero] at h2
  rw [← h2] at h1
  linear_combination (-1 / 2 : ℂ) * h1

/-- **The value at a rational number.** The radial limit at `a/N` is
`-(1/(60 N)) ∑ n χ(n) exp (πi a n² / (60 N))` over `n < 60 N`. -/
theorem tendsto_poincare_div (a : ℤ) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun t : ℝ => ∑' n : ℕ, poincareSign ℂ n *
        cexp (π * I * (n : ℂ) ^ 2 * ((((a : ℚ) / N : ℚ) : ℂ) + t * I) / 60)) (𝓝[>] 0)
      (𝓝 (-(∑ n ∈ range (60 * N), (n : ℂ) * poincareCoeff a N n) / (60 * N))) := by
  have h := tendsto_tsum_mul_exp_sq (show 0 < 60 * N by omega) (poincareCoeff_periodic a hN)
    (sum_poincareCoeff a hN) one_pos (l := 𝓝[>] (0 : ℝ))
    (s := fun t : ℝ => ((π * t / 60 : ℝ) : ℂ))
    (((by fun_prop : Continuous fun t : ℝ => ((π * t / 60 : ℝ) : ℂ)).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds) (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have h : 0 < π * t / 60 := div_pos (mul_pos pi_pos ht) (by norm_num)
      rw [Complex.norm_real, ofReal_re, Real.norm_of_nonneg h.le, one_mul]
      exact ⟨h, le_rfl⟩)
  convert h using 2 with t
  · refine tsum_congr fun n => ?_
    rw [poincareCoeff, mul_assoc (poincareSign ℂ n), ← Complex.exp_add]
    congr 2
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
    linear_combination (120 * t * (n : ℂ) ^ 2 * N) * I_sq
  · push_cast; ring

/-- For a power `N` of `61` and `m ≡ 1` modulo `60 · 61` below `N`, the weighted sum of the signs
over the square roots of `m²` modulo `120 N` below `60 N` is `-240 N`. -/
theorem sum_poincare_roots {N m k : ℕ} (hN : N = 61 ^ k) (hm : m % 3660 = 1) (hmN : m < N) :
    ∑ n ∈ range (60 * N), (if ((120 * N : ℕ) : ℤ) ∣ (n : ℤ) ^ 2 - (m : ℤ) ^ 2 then
      (n : ℂ) * poincareSign ℂ n else 0) = -240 * N := by
  have hN60 : N % 60 = 1 := by simp [hN, Nat.pow_mod]
  have hp : Prime (61 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
  have hN' : (N : ℤ) = (61 : ℤ) ^ k := by simp [hN]
  set F : ℕ → ℂ := fun n => if ((120 * N : ℕ) : ℤ) ∣ (n : ℤ) ^ 2 - (m : ℤ) ^ 2 then
    (n : ℂ) * poincareSign ℂ n else 0 with hF
  -- the residues modulo `N`
  have hsplit : ∑ n ∈ range (60 * N), F n = ∑ s ∈ range N, ∑ i ∈ range 60, F (s + N * i) := by
    rw [mul_comm 60 N]
    have h := sum_range_mul_eq (fun n : ℤ => F n.toNat) N 60
    simpa only [Int.toNat_natCast, ← Nat.cast_mul, ← Nat.cast_add] using h
  -- on the residues `±m` the condition holds wherever the sign is not zero
  have hroot : ∀ s : ℕ, ((N : ℕ) : ℤ) ∣ (s : ℤ) ^ 2 - (m : ℤ) ^ 2 → ∀ i : ℕ,
      F (s + N * i) = ((s + N * i : ℕ) : ℂ) * poincareSign ℂ (s + N * i) := by
    intro s hs i
    simp only [hF]
    by_cases h0 : poincareSign ℂ (s + N * i) = 0
    · simp [h0]
    refine if_pos ?_
    have h1 : ((120 : ℕ) : ℤ) ∣ ((s + N * i : ℕ) : ℤ) ^ 2 - (m : ℤ) ^ 2 := by
      have h2 := sq_mod_of_poincareSign_ne_zero h0
      have h3 : m ^ 2 % 120 = 1 := by
        obtain ⟨c, hc⟩ : ∃ c, m = 3660 * c + 1 := ⟨m / 3660, by omega⟩
        rw [hc, show (3660 * c + 1) ^ 2 = 1 + 120 * (111630 * c ^ 2 + 61 * c) by ring,
          Nat.add_mul_mod_self_left]
      have : ((s + N * i) ^ 2 : ℕ) ≡ m ^ 2 [MOD 120] := h2.trans h3.symm
      have := (Nat.modEq_iff_dvd.1 this.symm)
      push_cast at this ⊢
      exact this
    have h2 : ((N : ℕ) : ℤ) ∣ ((s + N * i : ℕ) : ℤ) ^ 2 - (m : ℤ) ^ 2 := by
      have : ((s + N * i : ℕ) : ℤ) ^ 2 - (m : ℤ) ^ 2 =
          (s : ℤ) ^ 2 - (m : ℤ) ^ 2 + N * (2 * s * i + N * i ^ 2) := by push_cast; ring
      rw [this]
      exact dvd_add hs (dvd_mul_right _ _)
    have hco : IsCoprime ((120 : ℕ) : ℤ) ((N : ℕ) : ℤ) := by
      rw [Nat.isCoprime_iff_coprime, hN]
      exact Nat.Coprime.pow_right k (by norm_num)
    rw [Nat.cast_mul]
    exact hco.mul_dvd h1 h2
  have hodd : N ≠ 2 * m := by omega
  rw [hsplit, sum_eq_add_of_mem m (N - m) (Finset.mem_range.2 hmN) (Finset.mem_range.2 (by omega))
    (by omega) fun s hs hne => ?_]
  · have h1 : ∀ i ∈ range 60, F (m + N * i) = m * poincareSign ℂ (1 + i) +
        N * (i * poincareSign ℂ (1 + i)) := fun i _ => by
      rw [hroot m (by simp) i, show poincareSign ℂ (m + N * i) = poincareSign ℂ (1 + i) by
        simp only [poincareSign, Nat.add_mod, Nat.mul_mod, hN60, show m % 60 = 1 by omega, one_mul,
          Nat.mod_mod, Nat.one_mod]]
      push_cast; ring
    have h2 : ∀ i ∈ range 60, F (N - m + N * i) = (N - m) * poincareSign ℂ i +
        N * (i * poincareSign ℂ i) := fun i _ => by
      rw [hroot (N - m) ⟨N - 2 * m, by rw [Nat.cast_sub hmN.le]; ring⟩ i,
        show poincareSign ℂ (N - m + N * i) = poincareSign ℂ i by
        simp only [poincareSign, Nat.add_mod, Nat.mul_mod, hN60, show (N - m) % 60 = 0 by omega,
          one_mul, Nat.mod_mod, zero_add]]
      rw [Nat.cast_add, Nat.cast_sub hmN.le]
      push_cast; ring
    rw [sum_congr rfl h1, sum_congr rfl h2]
    simp only [sum_add_distrib, ← mul_sum]
    have e1 : ∑ i ∈ range 60, poincareSign ℂ (1 + i) = 0 := by
      simp [sum_range_succ, poincareSign]
    have e2 : ∑ i ∈ range 60, (i : ℂ) * poincareSign ℂ (1 + i) = -120 := by
      simp [sum_range_succ, poincareSign]; norm_num
    have e3 : ∑ i ∈ range 60, poincareSign ℂ i = 0 := by
      simp [sum_range_succ, poincareSign]
    have e4 : ∑ i ∈ range 60, (i : ℂ) * poincareSign ℂ i = -120 := by
      simp [sum_range_succ, poincareSign]; norm_num
    rw [e1, e2, e3, e4]
    ring
  -- on the other residues it fails
  · refine sum_eq_zero fun i _ => if_neg fun hd => ?_
    have hs' := Finset.mem_range.1 hs
    have h1 : (61 : ℤ) ^ k ∣ ((s : ℤ) - m) * ((s : ℤ) + m) := by
      have h2 : (N : ℤ) ∣ ((s + N * i : ℕ) : ℤ) ^ 2 - (m : ℤ) ^ 2 :=
        (Dvd.intro_left 120 (by push_cast; ring)).trans hd
      have h3 : ((s : ℤ) - m) * ((s : ℤ) + m) = ((s + N * i : ℕ) : ℤ) ^ 2 - (m : ℤ) ^ 2 -
          N * (2 * s * i + N * i ^ 2) := by push_cast; ring
      rw [h3, ← hN']
      exact dvd_sub h2 (dvd_mul_right _ _)
    by_cases h61 : (61 : ℤ) ∣ (s : ℤ) - m
    · have hnd : ¬ (61 : ℤ) ∣ (s : ℤ) + m := by omega
      obtain ⟨c, hc⟩ := hp.pow_dvd_of_dvd_mul_right k hnd h1
      rw [← hN'] at hc
      have hc1 : c < 1 := by
        by_contra h
        have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ c by omega) (Int.natCast_nonneg N)
        omega
      have hc2 : -1 < c := by
        by_contra h
        have := mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) (Int.natCast_nonneg N)
        omega
      obtain rfl : c = 0 := by omega
      exact hne.1 (by omega)
    · obtain ⟨c, hc⟩ := hp.pow_dvd_of_dvd_mul_left k h61 h1
      rw [← hN'] at hc
      have hc1 : c < 2 := by
        by_contra h
        have := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ c by omega) (Int.natCast_nonneg N)
        omega
      have hc2 : 0 < c := by
        by_contra h
        have := mul_le_mul_of_nonneg_left (show c ≤ 0 by omega) (Int.natCast_nonneg N)
        omega
      obtain rfl : c = 1 := by omega
      exact hne.2 (by omega)

variable {f : ℚ → ℂ}

/-- The finite Fourier coefficients of index `m²` of the values at the fractions `a/N` are `4`. -/
theorem sum_poincare_mul_exp
    (hf : ∀ x : ℚ, Tendsto (fun t : ℝ => ∑' n : ℕ, poincareSign ℂ n *
      cexp (π * I * (n : ℂ) ^ 2 * ((x : ℂ) + t * I) / 60)) (𝓝[>] 0) (𝓝 (f x)))
    {N m k : ℕ} (hN : N = 61 ^ k) (hm : m % 3660 = 1) (hmN : m < N) :
    ∑ a ∈ range (120 * N), f ((a : ℤ) / N) *
      cexp (2 * π * I * a * ((-(m : ℤ) ^ 2 : ℤ) : ℂ) / ((120 * N : ℕ) : ℂ)) = 4 * (120 * N) := by
  have hN1 : 1 ≤ N := by omega
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hval : ∀ a : ℕ, f ((a : ℤ) / N) =
      -(∑ n ∈ range (60 * N), (n : ℂ) * poincareCoeff a N n) / (60 * N) :=
    fun a => tendsto_nhds_unique (hf _) (tendsto_poincare_div a hN1)
  simp only [hval, neg_div, neg_mul, sum_div, sum_mul, sum_neg_distrib]
  rw [sum_comm]
  have hterm : ∀ n a : ℕ, (n : ℂ) * poincareCoeff a N n / (60 * N) *
      cexp (2 * π * I * a * ((-(m : ℤ) ^ 2 : ℤ) : ℂ) / ((120 * N : ℕ) : ℂ)) =
        (n : ℂ) * poincareSign ℂ n / (60 * N) *
        cexp (2 * π * I * a * (((n : ℤ) ^ 2 - (m : ℤ) ^ 2 : ℤ) : ℂ) / ((120 * N : ℕ) : ℂ)) := by
    intro n a
    rw [show (2 * π * I * a * (((n : ℤ) ^ 2 - (m : ℤ) ^ 2 : ℤ) : ℂ) / ((120 * N : ℕ) : ℂ)) =
      2 * π * I * (a : ℤ) * (n : ℂ) ^ 2 / (120 * N) +
        2 * π * I * a * ((-(m : ℤ) ^ 2 : ℤ) : ℂ) / ((120 * N : ℕ) : ℂ) by
        push_cast; ring, Complex.exp_add, poincareCoeff]
    ring
  simp only [hterm, ← mul_sum, sum_exp_int_mul (show 0 < 120 * N by omega)]
  have h := sum_poincare_roots hN hm hmN
  have h2 : ∀ n : ℕ, (n : ℂ) * poincareSign ℂ n / (60 * N) *
      (if ((120 * N : ℕ) : ℤ) ∣ (n : ℤ) ^ 2 - (m : ℤ) ^ 2 then ((120 * N : ℕ) : ℂ) else 0) =
        2 * (if ((120 * N : ℕ) : ℤ) ∣ (n : ℤ) ^ 2 - (m : ℤ) ^ 2 then
          (n : ℂ) * poincareSign ℂ n else 0) := fun n => by
    split_ifs
    · push_cast; field_simp; ring
    · simp
  simp only [h2, ← mul_sum, h]
  ring

/-- The radial limits of the false theta series of the Poincaré sphere are unbounded. -/
theorem poincare_unbounded
    (hf : ∀ x : ℚ, Tendsto (fun t : ℝ => ∑' n : ℕ, poincareSign ℂ n *
      cexp (π * I * (n : ℂ) ^ 2 * ((x : ℂ) + t * I) / 60)) (𝓝[>] 0) (𝓝 (f x))) (B : ℝ) :
    ∃ x, B < ‖f x‖ := by
  by_contra hB
  push Not at hB
  obtain ⟨X, hX⟩ := exists_nat_gt (B ^ 2 / 16)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((3660 * X + 1) ^ 2) (by norm_num : 1 < 61)
  set N := 61 ^ k with hN
  set K := 120 * N with hK
  have hK0 : 0 < K := by positivity
  set m : ℕ → ℕ := fun i => 3660 * i + 1 with hm
  have hmN : ∀ i ∈ range X, m i < N := fun i hi => by
    have := Finset.mem_range.1 hi
    simp only [hm]
    nlinarith
  set e : ℤ → ℕ → ℂ := fun j a => cexp (2 * π * I * a * (j : ℂ) / (K : ℂ)) with he
  have hee : ∀ i j a, e i a * e j a = e (i + j) a := fun i j a => by
    simp only [he]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hconj : ∀ j a, conj (e j a) = e (-j) a := fun j a => by
    simp only [he, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, conj_I, conj_ofReal, map_natCast, map_intCast, map_ofNat,
      Int.cast_neg]
    ring
  set g : ℕ → ℂ := fun a => ∑ i ∈ range X, e ((m i : ℤ) ^ 2) a with hg
  -- the inner products
  have h1 : ∑ a ∈ range K, f ((a : ℤ) / N) * conj (g a) = 4 * K * X := by
    simp only [hg, map_sum, hconj, mul_sum]
    rw [sum_comm, sum_congr rfl fun i hi =>
      sum_poincare_mul_exp hf hN (show m i % 3660 = 1 by simp only [hm]; omega) (hmN i hi)]
    simp only [sum_const, card_range, nsmul_eq_mul, hK]
    push_cast; ring
  have h2 : ∑ a ∈ range K, g a * conj (g a) = K * X := by
    simp only [hg, map_sum, hconj, sum_mul_sum, hee]
    rw [sum_comm]
    have h3 : ∀ i ∈ range X, ∑ a ∈ range K, ∑ j ∈ range X,
        e ((m i : ℤ) ^ 2 + -(m j : ℤ) ^ 2) a = K := fun i hi => by
      rw [sum_comm]
      simp only [he, sum_exp_int_mul hK0]
      rw [sum_eq_single_of_mem i hi fun j hj hji => if_neg fun hd => hji ?_]
      · simp
      · have hi' := Finset.mem_range.1 hi
        have hj' := Finset.mem_range.1 hj
        have hlt : |(m i : ℤ) ^ 2 + -(m j : ℤ) ^ 2| < (K : ℤ) := by
          have e1 : (m i : ℤ) ^ 2 < K := by
            have := hmN i hi
            have : m i ^ 2 < K := by simp only [hm, hK] at *; nlinarith
            exact_mod_cast this
          have e2 : (m j : ℤ) ^ 2 < K := by
            have : m j ^ 2 < K := by simp only [hm, hK] at *; nlinarith
            exact_mod_cast this
          rw [abs_lt]
          constructor <;> nlinarith [sq_nonneg (m i : ℤ), sq_nonneg (m j : ℤ)]
        have h0 := Int.eq_zero_of_abs_lt_dvd hd hlt
        have h4 : (m i : ℤ) ^ 2 = (m j : ℤ) ^ 2 := by linarith
        have h5 := (sq_eq_sq₀ (Int.natCast_nonneg _) (Int.natCast_nonneg _)).1 h4
        simp only [hm] at h5
        omega
    rw [sum_congr rfl h3]
    simp [mul_comm]
  -- Bessel's inequality
  have h3 : (0 : ℝ) ≤ ∑ a ∈ range K, normSq (f ((a : ℤ) / N) - 4 * g a) :=
    sum_nonneg fun a _ => normSq_nonneg _
  have h4 : ∀ a : ℕ, normSq (f ((a : ℤ) / N) - 4 * g a) = normSq (f ((a : ℤ) / N)) +
      16 * (g a * conj (g a)).re - 8 * (f ((a : ℤ) / N) * conj (g a)).re := fun a => by
    rw [normSq_sub, map_mul, mul_conj, ofReal_re, map_mul, normSq_ofNat]
    simp only [mul_re, conj_re, conj_im, map_ofNat, re_ofNat, im_ofNat, mul_im]
    ring
  have h5 : ∑ a ∈ range K, normSq (f ((a : ℤ) / N)) ≤ K * B ^ 2 := by
    refine (sum_le_sum fun a _ => ?_).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])
    rw [normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB _) 2
  simp only [h4, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← re_sum, h1, h2] at h3
  have hKr : (0 : ℝ) < K := Nat.cast_pos.2 hK0
  have e1 : ((K : ℂ) * X).re = K * X := by norm_cast
  have e2 : (4 * (K : ℂ) * X).re = 4 * K * X := by norm_cast
  rw [e1, e2] at h3
  have h6 : B ^ 2 < 16 * X := by linarith [(div_lt_iff₀ (by norm_num : (0 : ℝ) < 16)).1 hX]
  nlinarith

/-- The radial limits have period `120`. -/
theorem poincare_periodic
    (hf : ∀ x : ℚ, Tendsto (fun t : ℝ => ∑' n : ℕ, poincareSign ℂ n *
      cexp (π * I * (n : ℂ) ^ 2 * ((x : ℂ) + t * I) / 60)) (𝓝[>] 0) (𝓝 (f x)))
    (x : ℚ) (k : ℤ) : f (x + 120 * k) = f x := by
  refine tendsto_nhds_unique (hf _) ((hf x).congr fun t => tsum_congr fun n => ?_)
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  exact ⟨-(k * n ^ 2), by push_cast; ring⟩

/-- The radial limits obey the law of weight `1/2` at the lower shears by multiples of `120`. -/
theorem hasShearLaw_poincare
    (hf : ∀ x : ℚ, Tendsto (fun t : ℝ => ∑' n : ℕ, poincareSign ℂ n *
      cexp (π * I * (n : ℂ) ^ 2 * ((x : ℂ) + t * I) / 60)) (𝓝[>] 0) (𝓝 (f x))) :
    HasShearLaw 1 120 f := by
  have hval : ∀ n : ℕ, poincareSign ℂ ((n : ℤ) % 60).toNat = poincareSign ℂ n := fun n => by
    rw [show ((n : ℤ) % 60).toNat = n % 60 by omega]
    simp only [poincareSign, Nat.mod_mod]
  obtain ⟨ε, hε, hmod, -⟩ := exists_quantum_modular_odd (M := 60)
    (χ := fun n => poincareSign ℂ (n % 60).toNat) (by decide)
    (fun n => by simp only [Nat.cast_ofNat, Int.add_emod_right]) (fun n => by
      refine poincareSign_sub ⟨if n % 60 = 0 then 0 else 1, ?_⟩
      split_ifs <;> omega) (f := f) fun x => by simpa only [hval, Nat.cast_ofNat] using hf x
  exact hasShearLaw_of_gamma hε fun γ hγ => by simpa only [pow_one] using hmod γ hγ

/-- **The principal power obeys no law of the Poincaré sphere.**  For the function `f` on the
rational numbers which the finite sums `W` of the Poincaré sphere give
(`QuantumModular.lawrence_zagier_poincareSphere`) there are no subgroup of finite index and
multipliers `v` such that `f x - v γ (cx + d) ^ (-1/2) f (γ x)`, with the principal power on both
sides of the pole, extends to a continuous function off the pole for every `γ`. -/
theorem poincare_no_principal_law :
    let W : ℂ → ℂ := fun ζ => -ζ * ∑ n ∈ range (orderOf ζ),
      ζ ^ n * ∏ j ∈ Finset.Icc (n + 1) (2 * n + 1), (1 - ζ ^ j)
    let f : ℚ → ℂ := fun x => 2 * cexp (π * I * x / 60) * (1 - W (cexp (2 * π * I * x)))
    ¬ ∃ (Γ : Subgroup SL(2, ℤ)) (v : Γ → ℂ), Γ.FiniteIndex ∧ ∀ γ : Γ, ∃ h : ℝ → ℂ,
      ContinuousOn h {x : ℝ | (γ.1.1 1 0 : ℝ) * x + γ.1.1 1 1 ≠ 0} ∧
        ∀ x : ℚ, (γ.1.1 1 0 : ℚ) * x + γ.1.1 1 1 ≠ 0 →
          h x = f x - v γ * (((γ.1.1 1 0 : ℝ) * x + γ.1.1 1 1 : ℝ) : ℂ) ^ (-(1 / 2) : ℂ) *
            f (((γ.1.1 0 0 : ℚ) * x + γ.1.1 0 1) / ((γ.1.1 1 0 : ℚ) * x + γ.1.1 1 1)) := by
  intro W f
  have hf : ∀ x : ℚ, Tendsto (fun t : ℝ => ∑' n : ℕ, poincareSign ℂ n *
      cexp (π * I * (n : ℂ) ^ 2 * ((x : ℂ) + t * I) / 60)) (𝓝[>] 0) (𝓝 (f x)) := by
    intro x
    have hpi : Tendsto (fun t : ℝ => 2 * π * t) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto' 0 0
        (by simp)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t (ht : (0 : ℝ) < t) =>
          show (0 : ℝ) < 2 * π * t by positivity⟩
    have hpre : Tendsto (fun t : ℝ => cexp (π * I * ((x : ℂ) + t * I) / 60)) (𝓝[>] 0)
        (𝓝 (cexp (π * I * (x : ℂ) / 60))) :=
      ((by fun_prop : Continuous fun t : ℝ => cexp (π * I * ((x : ℂ) + t * I) / 60)).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
    have hfin : IsOfFinOrder (cexp (2 * π * I * (x : ℂ))) :=
      isOfFinOrder_iff_pow_eq_one.2
        ⟨x.den, x.den_pos, (Complex.isPrimitiveRoot_exp_rat x).pow_eq_one⟩
    have h := hpre.mul ((tendsto_poincareFalseTheta hfin).comp hpi)
    rw [show cexp (π * I * (x : ℂ) / 60) * (2 * (1 - W (cexp (2 * π * I * (x : ℂ))))) = f x by
      simp only [f]; ring] at h
    refine h.congr fun t => ?_
    rw [Function.comp_apply, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne (poincareSign ℂ n) 0 with h0 | h0
    · simp [h0]
    obtain ⟨m, hm⟩ : ∃ m, n ^ 2 = 120 * m + 1 :=
      ⟨n ^ 2 / 120, by have := sq_mod_of_poincareSign_ne_zero h0; omega⟩
    have hn : ((n : ℂ) ^ 2) = 120 * (m : ℂ) + 1 := by exact_mod_cast hm
    rw [show (n ^ 2 - 1) / 120 = m by omega, ← Complex.exp_add, ← Complex.exp_nat_mul,
      mul_left_comm, ← Complex.exp_add, hn]
    congr 2
    push_cast
    linear_combination (-(2 * π * t * m) : ℂ) * I_sq
  rintro ⟨Γ, v, hΓ, h⟩
  refine (hasShearLaw_poincare hf).not_principal odd_one (by norm_num) (poincare_periodic hf)
    (poincare_unbounded hf) Γ hΓ v fun γ _ => ?_
  simpa using h γ

end EichlerIntegral
