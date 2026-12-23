import Canon.Lemmas.Fishburn.Saddle
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# The two forms of the Fishburn series

With `v = 1 - t` and `u = 1 / v` the series `∑ ∏ (1 - v ^ i)` equals
`∑ u ^ (m + 1) ∏ (u ^ i - 1) ^ 2` (Andrews and Jelínek), as both obey one functional equation.
The second form has positive coefficients, and the saddle point bound makes the coefficient of
`t ^ n` at most a constant times `n! √n (6 / π ^ 2) ^ n`.

* `Fishburn.fishburnProd`: the terms of the series.
* `Fishburn.X_pow_dvd_sum_sub_sum_aeval`: the identity.
* `Fishburn.exists_coeff_sum_fishburnProd_le`: the bound on the coefficients.
-/

namespace Fishburn

open Finset PowerSeries

/-- The series `u = 1 / (1 - t)`. -/
noncomputable def geomSeries : ℤ⟦X⟧ := mk 1

/-- `u (1 - t) = 1`. -/
theorem geomSeries_mul_one_sub : geomSeries * (1 - X) = 1 :=
  mk_one_mul_one_sub_eq_one ℤ

/-- `u - 1 = t u`. -/
theorem geomSeries_sub_one : geomSeries - 1 = X * geomSeries := by
  linear_combination geomSeries_mul_one_sub

/-- The term `∏ (1 - (1 - t) ^ i)` of the Fishburn series, the product over `1 ≤ i ≤ m`. -/
noncomputable def fishburnProd (m : ℕ) : ℤ⟦X⟧ :=
  ∏ i ∈ range m, (1 - (1 - X) ^ (i + 1))

/-- `t` divides `1 - (1 - t) ^ i`. -/
theorem X_dvd_one_sub_pow (i : ℕ) : (X : ℤ⟦X⟧) ∣ 1 - (1 - X) ^ i := by
  have h := sub_dvd_pow_sub_pow (1 : ℤ⟦X⟧) (1 - X) i
  rwa [one_pow, sub_sub_cancel] at h

/-- `t` divides `u ^ i - 1`. -/
theorem X_dvd_geomSeries_pow_sub_one (i : ℕ) : (X : ℤ⟦X⟧) ∣ geomSeries ^ i - 1 :=
  (Dvd.intro geomSeries geomSeries_sub_one.symm).trans
    (by simpa using sub_dvd_pow_sub_pow geomSeries (1 : ℤ⟦X⟧) i)

/-- `t ^ m` divides a product of `m` series divisible by `t`. -/
theorem X_pow_dvd_prod {f : ℕ → ℤ⟦X⟧} (hf : ∀ i, (X : ℤ⟦X⟧) ∣ f i) (m : ℕ) :
    (X : ℤ⟦X⟧) ^ m ∣ ∏ i ∈ range m, f i := by
  have h := prod_dvd_prod_of_dvd (fun _ => (X : ℤ⟦X⟧)) f (s := range m) fun i _ => hf i
  simpa using h

/-- The product of the first terms `u ^ i - 1`, for `1 ≤ i ≤ m`. -/
noncomputable def prodA (m : ℕ) : ℤ⟦X⟧ := ∏ i ∈ range m, (geomSeries ^ (i + 1) - 1)

/-- The product of the `m` terms `u ^ (j + i) - 1`. -/
noncomputable def prodP (m j : ℕ) : ℤ⟦X⟧ := ∏ i ∈ range m, (geomSeries ^ (j + i) - 1)

/-- The first form of the series at the parameter `(1 - t) ^ j`, cut off after `K` terms. -/
noncomputable def formF (K j : ℕ) : ℤ⟦X⟧ :=
  ∑ m ∈ range K, ∏ i ∈ range m, (1 - (1 - X) ^ (j + i))

/-- The second form of the series at the parameter `(1 - t) ^ j`, cut off after `K` terms. -/
noncomputable def formG (K j : ℕ) : ℤ⟦X⟧ :=
  ∑ m ∈ range K, geomSeries ^ (j + m) * prodA m * prodP m j

/-- The functional equation of the first form. -/
theorem formF_eq (K j : ℕ) : formF K j = 1 + (1 - (1 - X) ^ j) * formF K (j + 1) -
    ∏ i ∈ range K, (1 - (1 - X) ^ (j + i)) := by
  have h : ∑ m ∈ range (K + 1), ∏ i ∈ range m, (1 - (1 - X : ℤ⟦X⟧) ^ (j + i)) =
      1 + (1 - (1 - X) ^ j) * formF K (j + 1) := by
    rw [sum_range_succ', formF, Finset.mul_sum, add_comm]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    rw [prod_range_succ', mul_comm, add_zero]
    exact congrArg₂ _ rfl (prod_congr rfl fun i _ => by rw [add_right_comm, add_assoc])
  rw [sum_range_succ] at h
  rw [← h, formF]
  ring

/-- The functional equation of the second form. -/
theorem formG_eq (K j : ℕ) : formG K j = 1 + (1 - (1 - X) ^ j) * formG K (j + 1) -
    prodA K * prodP K j := by
  have h : ∀ m, geomSeries ^ (j + m) * prodA m * prodP m j -
      (1 - (1 - X) ^ j) * (geomSeries ^ (j + 1 + m) * prodA m * prodP m (j + 1)) =
        prodA m * prodP m j - prodA (m + 1) * prodP (m + 1) j := by
    intro m
    have h1 : (geomSeries ^ j - 1) * prodP m (j + 1) =
        prodP m j * (geomSeries ^ (j + m) - 1) := by
      rw [prodP, prodP, ← prod_range_succ fun i => geomSeries ^ (j + i) - 1, prod_range_succ',
        mul_comm, add_zero]
      exact congrArg₂ _ (prod_congr rfl fun i _ => by rw [add_right_comm, add_assoc]) rfl
    have h2 : (1 - X : ℤ⟦X⟧) ^ j * geomSeries ^ j = 1 := by
      rw [← mul_pow, mul_comm, geomSeries_mul_one_sub, one_pow]
    have h3 : prodA (m + 1) = prodA m * (geomSeries ^ (m + 1) - 1) := prod_range_succ _ m
    have h4 : prodP (m + 1) j = prodP m j * (geomSeries ^ (j + m) - 1) := prod_range_succ _ m
    rw [h3, h4, pow_add geomSeries (j + 1) m, pow_add geomSeries j m]
    rw [pow_add geomSeries j m] at h1
    linear_combination (-(geomSeries * geomSeries ^ m * prodA m)) * h1 +
      (geomSeries * geomSeries ^ m * prodA m * prodP m (j + 1)) * h2
  have hs := sum_congr (s₁ := range K) rfl fun m _ => h m
  rw [sum_sub_distrib, ← Finset.mul_sum, sum_range_sub'] at hs
  rw [show prodA 0 * prodP 0 j = 1 by simp [prodA, prodP]] at hs
  rw [formG, formG]
  linear_combination hs

/-- The two cut-off forms agree up to the order `K`. -/
theorem X_pow_dvd_formF_sub_formG (K j : ℕ) : (X : ℤ⟦X⟧) ^ K ∣ formF K j - formG K j := by
  suffices h : ∀ d ≤ K, ∀ j, (X : ℤ⟦X⟧) ^ d ∣ formF K j - formG K j from h K le_rfl j
  intro d
  induction d with
  | zero => intro _ j; simp
  | succ d ih =>
    intro hd j
    rw [formF_eq, formG_eq, show ∀ a b c e f : ℤ⟦X⟧, 1 + a * b - e - (1 + a * c - f) =
      a * (b - c) + (f - e) by intros; ring]
    refine dvd_add ?_ ((pow_dvd_pow _ hd).trans (dvd_sub ?_ ?_))
    · rw [pow_succ']
      exact mul_dvd_mul (X_dvd_one_sub_pow j) (ih (by omega) (j + 1))
    · exact (X_pow_dvd_prod (fun i => X_dvd_geomSeries_pow_sub_one (i + 1)) K).trans
        (dvd_mul_right _ _)
    · exact X_pow_dvd_prod (fun i => X_dvd_one_sub_pow (j + i)) K

/-- **The identity of Andrews and Jelínek** for the Fishburn series, up to the order `K`. -/
theorem X_pow_dvd_sum_sub_sum_aeval (K : ℕ) : (X : ℤ⟦X⟧) ^ K ∣
    ∑ m ∈ range K, fishburnProd m -
      ∑ m ∈ range K, Polynomial.aeval (geomSeries - 1) (saddlePoly ℤ m) := by
  convert X_pow_dvd_formF_sub_formG K 1 using 2
  · exact sum_congr rfl fun m _ => prod_congr rfl fun i _ => by rw [add_comm]
  · refine sum_congr rfl fun m _ => ?_
    simp only [saddlePoly, map_mul, map_pow, map_add, map_one, map_prod, map_sub,
      Polynomial.aeval_X, add_sub_cancel, prodA, prodP]
    simp_rw [add_comm 1]
    ring

/-- The coefficient of `t ^ (n + 1)` in `p (t / (1 - t))` is `∑ p_(d + 1) (n choose d)`. -/
theorem coeff_aeval_geomSeries_sub_one (p : Polynomial ℤ) (n : ℕ) :
    coeff (n + 1) (Polynomial.aeval (geomSeries - 1) p) =
      ∑ d ∈ range (n + 1), p.coeff (d + 1) * (n.choose d : ℤ) := by
  have hM : p.natDegree < max (n + 2) (p.natDegree + 1) := lt_of_lt_of_le (Nat.lt_succ_self _)
    (le_max_right _ _)
  rw [Polynomial.aeval_eq_sum_range' hM, map_sum]
  have hterm : ∀ j, coeff (n + 1) (p.coeff j • (geomSeries - 1) ^ j) =
      if j = 0 then 0 else p.coeff j * (n.choose (j - 1) : ℤ) := by
    intro j
    rw [map_smul, smul_eq_mul, geomSeries_sub_one, mul_pow, coeff_X_pow_mul']
    rcases j with _ | d
    · simp
    · rw [if_neg (Nat.succ_ne_zero d), Nat.add_sub_cancel]
      by_cases h : d ≤ n
      · rw [if_pos (by omega), geomSeries, mk_one_pow_eq_mk_choose_add, coeff_mk,
          show d + (n + 1 - (d + 1)) = n by omega]
      · rw [if_neg (by omega), Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  refine (sum_congr rfl fun j _ => ?_).trans
    (?_ : ∑ j ∈ range _, (if j = 0 then 0 else p.coeff j * (n.choose (j - 1) : ℤ)) = _)
  · rw [← hterm j, zsmul_eq_mul]
    simp [Algebra.smul_def]
  rw [← sum_subset (s₁ := range (n + 2)) (range_mono (le_max_left _ _)) (fun j _ hj => by
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega), Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]),
    sum_range_succ']
  simp

/-- The coefficients of the Fishburn series as sums of coefficients of `saddlePoly`. -/
theorem coeff_sum_fishburnProd_eq (n : ℕ) :
    ((coeff (n + 1) (∑ m ∈ range (n + 2), fishburnProd m) : ℤ) : ℝ) =
      ∑ d ∈ range (n + 1), (n.choose d : ℝ) *
        ∑ m ∈ range (d + 2), (saddlePoly ℝ m).coeff (d + 1) := by
  have h := X_pow_dvd_iff.1 (X_pow_dvd_sum_sub_sum_aeval (n + 2)) (n + 1) (Nat.lt_succ_self _)
  rw [map_sub, sub_eq_zero] at h
  rw [h, map_sum]
  simp_rw [coeff_aeval_geomSeries_sub_one]
  rw [sum_comm, Int.cast_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [Finset.mem_range] at hd
  rw [Int.cast_sum, Finset.mul_sum,
    ← sum_subset (s₁ := range (d + 2)) (range_mono (by omega)) (fun m _ hm => by
      rw [Finset.mem_range] at hm
      rw [coeff_saddlePoly_of_lt ℤ (by omega)]
      simp)]
  refine sum_congr rfl fun m _ => ?_
  have hmap : (saddlePoly ℤ m).map (Int.castRingHom ℝ) = saddlePoly ℝ m := by
    simp [saddlePoly, Polynomial.map_prod]
  rw [← hmap, Polynomial.coeff_map]
  push_cast
  simp [mul_comm]

open Real in
/-- **Zagier's upper bound** for the Fishburn numbers: the coefficient of `t ^ n` in
`∑ ∏ (1 - (1 - t) ^ i)` is at most `C n! √n (6 / π ^ 2) ^ n`. -/
theorem exists_coeff_sum_fishburnProd_le : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ((coeff n (∑ m ∈ range (n + 1), fishburnProd m) : ℤ) : ℝ) ≤
      C * n.factorial * √(n : ℝ) * (6 / π ^ 2) ^ n := by
  obtain ⟨C, hC, hb⟩ := sum_coeff_saddlePoly_le
  refine ⟨C * exp (π ^ 2 / 6), by positivity, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [coeff_sum_fishburnProd_eq]
  set α := 6 / π ^ 2 with hα
  have hα0 : 0 < α := by positivity
  have hterm : ∀ d ∈ range (n + 1), (n.choose d : ℝ) *
      ∑ m ∈ range (d + 2), (saddlePoly ℝ m).coeff (d + 1) ≤
        C * (n + 1).factorial * √((n + 1 : ℕ) : ℝ) * α ^ (n + 1) *
          ((α⁻¹) ^ (n - d) / (n - d).factorial) := by
    intro d hd
    rw [Finset.mem_range] at hd
    set D := d + 1 with hD
    have hst : (D : ℝ) * (D / exp 1) ^ D ≤ √(D : ℝ) * D.factorial := by
      have h1 := Stirling.le_factorial_stirling D
      have h2 : √(D : ℝ) * (D / exp 1) ^ D ≤ D.factorial := by
        refine le_trans (mul_le_mul_of_nonneg_right (sqrt_le_sqrt ?_) (by positivity)) h1
        exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [two_le_pi])
      calc (D : ℝ) * (D / exp 1) ^ D = √(D : ℝ) * (√(D : ℝ) * (D / exp 1) ^ D) := by
            rw [← mul_assoc, mul_self_sqrt (Nat.cast_nonneg _)]
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sqrt_nonneg _)
    have hB : C * D * (6 * D / (π ^ 2 * exp 1)) ^ D = C * α ^ D * (D * (D / exp 1) ^ D) := by
      rw [show 6 * (D : ℝ) / (π ^ 2 * exp 1) = α * (D / exp 1) by rw [hα]; field_simp, mul_pow]
      ring
    have hch : (n.choose d : ℝ) * D.factorial ≤ (n + 1).factorial / (n - d).factorial := by
      rw [le_div_iff₀ (by positivity)]
      have h := Nat.choose_mul_factorial_mul_factorial (show d ≤ n by omega)
      have : n.choose d * D.factorial * (n - d).factorial ≤ (n + 1).factorial :=
        calc n.choose d * D.factorial * (n - d).factorial
            = D * (n.choose d * d.factorial * (n - d).factorial) := by
              rw [hD, Nat.factorial_succ]; ring
          _ = D * n.factorial := by rw [h]
          _ ≤ (n + 1).factorial := by
              rw [Nat.factorial_succ]
              exact Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast this
    calc (n.choose d : ℝ) * ∑ m ∈ range (d + 2), (saddlePoly ℝ m).coeff D
        ≤ n.choose d * (C * α ^ D * (√(D : ℝ) * D.factorial)) := by
          refine mul_le_mul_of_nonneg_left ((hb D (Nat.succ_pos d)).trans ?_) (Nat.cast_nonneg _)
          rw [hB]
          exact mul_le_mul_of_nonneg_left hst (by positivity)
      _ = C * √(D : ℝ) * α ^ D * (n.choose d * D.factorial) := by ring
      _ ≤ C * √((n + 1 : ℕ) : ℝ) * α ^ D * ((n + 1).factorial / (n - d).factorial) := by
          refine mul_le_mul ?_ hch (by positivity) (by positivity)
          gcongr
          omega
      _ = _ := by
          rw [show n + 1 = D + (n - d) by omega, pow_add α D, inv_pow]
          field_simp
  refine (sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  calc _ ≤ C * (n + 1).factorial * √((n + 1 : ℕ) : ℝ) * α ^ (n + 1) * exp (π ^ 2 / 6) := ?_
    _ = _ := by ring
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← sum_range_reflect]
  refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_))
    (sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ π ^ 2 / 6) (n + 1))
  rw [Finset.mem_range] at hj
  rw [show n - (n + 1 - 1 - j) = j by omega, hα, inv_div]

end Fishburn
