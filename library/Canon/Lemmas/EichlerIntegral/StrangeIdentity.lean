/-
The strange identity: the finite Kontsevich series at a root of unity as a radial limit.
-/
import Canon.Lemmas.EichlerIntegral.GaussianLimit
import Canon.Lemmas.EichlerIntegral.KontsevichSeries

/-!
# The strange identity

For a root of unity `ξ` of order `m` the series `-½ ∑ n χ(n) q^((n²-1)/24)`, which converges for
`|q| < 1`, tends to the finite sum `∑_{n<m} (ξ; ξ)_n` as `q` tends to `ξ` inside a sector at `ξ`.

* `EichlerIntegral.tendsto_strange_of_cone`: along `q = ξ exp (-s)`, `s → 0` in a cone;
* `EichlerIntegral.tendsto_strange`: radially.
-/

open Filter Topology Finset

namespace EichlerIntegral

/-- An odd square is `1` modulo `24` where the sign does not vanish. -/
theorem sq_sub_one_div_mul {n : ℕ} (hn : sign12 n ≠ 0) : 24 * ((n * n - 1) / 24) + 1 = n * n := by
  have h : n * n % 24 = 1 := by
    have hm : n % 12 = 1 ∨ n % 12 = 11 ∨ n % 12 = 5 ∨ n % 12 = 7 := by
      simp only [sign12] at hn
      split_ifs at hn <;> omega
    rw [Nat.mul_mod]
    obtain h | h | h | h | h | h | h | h : n % 24 = 1 ∨ n % 24 = 5 ∨ n % 24 = 7 ∨ n % 24 = 11 ∨
        n % 24 = 13 ∨ n % 24 = 17 ∨ n % 24 = 19 ∨ n % 24 = 23 := by omega
    all_goals rw [h]
  omega

/-- A sum over a range of even length, by the parity of the index. -/
theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (K : ℕ) :
    ∑ n ∈ range (2 * K), f n = ∑ j ∈ range K, (f (2 * j) + f (2 * j + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

variable {ξ : ℂ} {m : ℕ}

/-- The twisted signs `χ(n) ξ^((n²-1)/24)`. -/
noncomputable def strangeCoeff (ξ : ℂ) (n : ℕ) : ℂ := (sign12 n : ℂ) * ξ ^ ((n * n - 1) / 24)

/-- At odd numbers the twisted signs are the coefficients of the theta side. -/
theorem strangeCoeff_odd (ξ : ℂ) (j : ℕ) : strangeCoeff ξ (2 * j + 1) = thetaCoeff ξ j := by
  rw [strangeCoeff, thetaCoeff, show (2 * j + 1) * (2 * j + 1) - 1 = 4 * (j * (j + 1)) by
    rw [Nat.sub_eq_iff_eq_add (Nat.one_le_iff_ne_zero.2 (by positivity))]; ring,
    show 24 = 4 * 6 by norm_num, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 4)]

/-- At even numbers the twisted signs vanish. -/
theorem strangeCoeff_even (ξ : ℂ) (j : ℕ) : strangeCoeff ξ (2 * j) = 0 := by
  have : sign12 (2 * j) = 0 := by
    simp only [sign12]
    split_ifs <;> omega
  simp [strangeCoeff, this]

/-- The twisted signs are periodic with period `24 m`. -/
theorem strangeCoeff_periodic (hξ : IsPrimitiveRoot ξ m) :
    Function.Periodic (strangeCoeff ξ) (2 * (12 * m)) := by
  intro n
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show 2 * j + 2 * (12 * m) = 2 * (j + 12 * m) by ring, strangeCoeff_even, strangeCoeff_even]
  · rw [show 2 * j + 1 + 2 * (12 * m) = 2 * (j + 12 * m) + 1 by ring, strangeCoeff_odd,
      strangeCoeff_odd, thetaCoeff_periodic hξ j]

/-- **The strange identity in a sector.** -/
theorem tendsto_strange_of_cone (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) {ι : Type*}
    {l : Filter ι} {s : ι → ℂ} {C : ℝ} (hC : 0 < C) (hs : Tendsto s l (𝓝 0))
    (hcone : ∀ᶠ i in l, 0 < (s i).re ∧ ‖s i‖ ≤ C * (s i).re) :
    Tendsto (fun i => -(1 / 2 : ℂ) * ∑' n : ℕ,
        (n : ℂ) * (sign12 n : ℂ) * (ξ * Complex.exp (-s i)) ^ ((n * n - 1) / 24)) l
      (𝓝 (∑ n ∈ range m, ∏ i ∈ range n, (1 - ξ ^ (i + 1)))) := by
  set u := strangeCoeff ξ
  set L := 12 * m with hL
  have hb := sum_thetaCoeff_mul hξ hm
  have h0 : ∑ n ∈ range (2 * L), u n = 0 := by
    simp only [sum_range_two_mul, u, strangeCoeff_even, strangeCoeff_odd, zero_add]
    exact hb.1
  have hsum : ∑ n ∈ range (2 * L), ((n : ℂ) ^ 2 - ((2 * L : ℕ) : ℂ) * n) * u n =
      96 * m * ∑ n ∈ range m, ∏ i ∈ range n, (1 - ξ ^ (i + 1)) := by
    rw [sum_range_two_mul]
    simp only [u, strangeCoeff_even, strangeCoeff_odd, mul_zero, zero_add]
    rw [sum_congr rfl fun j _ => show (((2 * j + 1 : ℕ) : ℂ) ^ 2 -
        ((2 * L : ℕ) : ℂ) * ((2 * j + 1 : ℕ) : ℂ)) * thetaCoeff ξ j =
      4 * ((j : ℂ) ^ 2 * thetaCoeff ξ j) + (4 - 4 * (L : ℂ)) * ((j : ℂ) * thetaCoeff ξ j) +
        (1 - 2 * (L : ℂ)) * thetaCoeff ξ j by push_cast; ring,
      sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hb.1, hb.2.1, hb.2.2]
    ring
  have hs24 : Tendsto (fun i => s i / 24) l (𝓝 0) := by simpa using hs.div_const 24
  have hcone24 : ∀ᶠ i in l, 0 < (s i / 24).re ∧ ‖s i / 24‖ ≤ C * (s i / 24).re := by
    filter_upwards [hcone] with i ⟨h1, h2⟩
    simp only [Complex.div_ofNat_re, norm_div, Complex.norm_ofNat]
    constructor <;> linarith
  have hlim := tendsto_tsum_mul_nat_mul_exp_sq (by omega : 0 < 2 * L)
    (strangeCoeff_periodic hξ) h0 hC hs24 hcone24
  rw [hsum] at hlim
  have hexp : Tendsto (fun i => Complex.exp (s i / 24)) l (𝓝 1) := by
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp hs24
  have := (hexp.mul hlim).const_mul (-(1 / 2 : ℂ))
  rw [one_mul] at this
  have hval : -(1 / 2 : ℂ) * (-(96 * (m : ℂ) * ∑ n ∈ range m, ∏ i ∈ range n, (1 - ξ ^ (i + 1))) /
      (2 * ((2 * L : ℕ) : ℂ))) = ∑ n ∈ range m, ∏ i ∈ range n, (1 - ξ ^ (i + 1)) := by
    have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    rw [hL]
    push_cast
    field_simp
    ring
  rw [hval] at this
  refine this.congr fun i => ?_
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases hn : sign12 n = 0
  · simp [strangeCoeff, hn]
  · have h := congrArg (Nat.cast : ℕ → ℂ) (sq_sub_one_div_mul hn)
    push_cast at h
    simp only [strangeCoeff, mul_pow, ← Complex.exp_nat_mul]
    rw [show Complex.exp (((n * n - 1) / 24 : ℕ) * -s i) =
        Complex.exp (s i / 24) * Complex.exp (-(s i / 24) * (n : ℂ) ^ 2) by
      rw [← Complex.exp_add]; congr 1; linear_combination (-(s i) / 24) * h]
    ring

/-- **The strange identity**: radial limits at roots of unity. -/
theorem tendsto_strange (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) :
    Tendsto (fun t : ℝ => -(1 / 2 : ℂ) * ∑' n : ℕ,
        (n : ℂ) * (sign12 n : ℂ) * (ξ * Complex.exp (-t)) ^ ((n * n - 1) / 24)) (𝓝[>] 0)
      (𝓝 (∑ n ∈ range m, ∏ i ∈ range n, (1 - ξ ^ (i + 1)))) :=
  tendsto_strange_of_cone hξ hm one_pos
    ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds) <| by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : (0 : ℝ) < t := ht
      simp [abs_of_pos ht, ht]

end EichlerIntegral
