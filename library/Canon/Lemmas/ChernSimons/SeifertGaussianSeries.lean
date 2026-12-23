/-
The ratio of hyperbolic sines of a Seifert fibred space as a convergent series.
-/
import Canon.ChernSimons.SeifertGaussian
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The ratio of hyperbolic sines as a series

The series `sinh √x / √x` and its inverse converge absolutely for `|x| < 1`, so the series
`G(x)` of the orders `p i` has on `0 < |u| < 1` the sum
`∑ g_m u ^ (2m + 2) = (∏ p i sinh (u / p i)) / sinh u ^ (n - 2)`.

## Main results

* `ChernSimons.constantCoeff_sinhRatioSeries_eq`, `ChernSimons.coeff_one_sinhRatioSeries`.
* `ChernSimons.hasSum_sinhRatioSeries`.
-/

open PowerSeries Finset

noncomputable section

namespace ChernSimons

/-- The series `φ` converges absolutely at `x` to the sum `v`. -/
def EvalsTo (φ : PowerSeries ℚ) (x v : ℝ) : Prop :=
  Summable (fun m => ‖((coeff m φ : ℚ) : ℝ) * x ^ m‖) ∧
    HasSum (fun m => ((coeff m φ : ℚ) : ℝ) * x ^ m) v

/-- An absolutely convergent series times another. -/
theorem EvalsTo.mul {φ ψ : PowerSeries ℚ} {x v w : ℝ} (hφ : EvalsTo φ x v)
    (hψ : EvalsTo ψ x w) : EvalsTo (φ * ψ) x (v * w) := by
  have hterm : ∀ m, ((coeff m (φ * ψ) : ℚ) : ℝ) * x ^ m = ∑ k ∈ antidiagonal m,
      (((coeff k.1 φ : ℚ) : ℝ) * x ^ k.1) * (((coeff k.2 ψ : ℚ) : ℝ) * x ^ k.2) := fun m => by
    rw [coeff_mul, Rat.cast_sum, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [← mem_antidiagonal.1 hk, pow_add, Rat.cast_mul]
    ring
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hφ.1 hψ.1
  refine ⟨by simpa only [hterm] using hs, ?_⟩
  simp only [hterm]
  rw [← hφ.2.tsum_eq, ← hψ.2.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hφ.1 hψ.1]
  exact hs.of_norm.hasSum

/-- The constant series. -/
theorem EvalsTo.one (x : ℝ) : EvalsTo 1 x 1 := by
  have h : ∀ m, m ≠ 0 → ((coeff m (1 : PowerSeries ℚ) : ℚ) : ℝ) * x ^ m = 0 := fun m hm => by
    simp [coeff_one, hm]
  refine ⟨summable_of_ne_finset_zero (s := {0}) fun m hm => ?_, ?_⟩
  · rw [h m (by simpa using hm), norm_zero]
  · simpa using hasSum_single 0 h

/-- Finite products of absolutely convergent series. -/
theorem EvalsTo.prod {ι : Type*} (s : Finset ι) {φ : ι → PowerSeries ℚ} {v : ι → ℝ} {x : ℝ}
    (h : ∀ i ∈ s, EvalsTo (φ i) x (v i)) : EvalsTo (∏ i ∈ s, φ i) x (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using EvalsTo.one x
  | insert a s has ih =>
    rw [prod_insert has, prod_insert has]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

/-- Powers of absolutely convergent series. -/
theorem EvalsTo.pow {φ : PowerSeries ℚ} {x v : ℝ} (h : EvalsTo φ x v) (n : ℕ) :
    EvalsTo (φ ^ n) x (v ^ n) := by
  induction n with
  | zero => simpa using EvalsTo.one x
  | succ n ih => simpa [pow_succ] using ih.mul h

/-- The constant term of `sinh √x / √x`. -/
theorem constantCoeff_sinhSqrtSeries_eq : constantCoeff sinhSqrtSeries = 1 := by
  simp [sinhSqrtSeries]

/-- `sinh √x / √x` at `a² u²` is `sinh (a u) / (a u)`. -/
theorem evalsTo_rescale_sinhSqrtSeries (a : ℚ) (u : ℝ) (ha : a ≠ 0) (hu : u ≠ 0) :
    EvalsTo (rescale (a ^ 2) sinhSqrtSeries) (u ^ 2) (Real.sinh (a * u) / (a * u)) := by
  have hau : (a : ℝ) * u ≠ 0 := mul_ne_zero (by exact_mod_cast ha) hu
  have hterm : ∀ m, ((coeff m (rescale (a ^ 2) sinhSqrtSeries) : ℚ) : ℝ) * (u ^ 2) ^ m =
      ((a : ℝ) * u) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) / (a * u) := fun m => by
    rw [coeff_rescale, sinhSqrtSeries, coeff_mk, pow_succ ((a : ℝ) * u), pow_mul, mul_pow, mul_pow]
    push_cast
    field_simp
  have hsum : HasSum (fun m => ((coeff m (rescale (a ^ 2) sinhSqrtSeries) : ℚ) : ℝ) *
      (u ^ 2) ^ m) (Real.sinh (a * u) / (a * u)) := by
    simp only [hterm]
    exact (Real.hasSum_sinh _).div_const _
  exact ⟨summable_abs_iff.2 hsum.summable, hsum⟩

/-- The coefficients of the inverse of `sinh √x / √x` are at most one. -/
theorem abs_coeff_inv_sinhSqrtSeries_le (m : ℕ) :
    |coeff m sinhSqrtSeries⁻¹| ≤ 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases m with _ | m
  · simp [constantCoeff_inv, constantCoeff_sinhSqrtSeries_eq]
  have h := congrArg (coeff (m + 1)) (PowerSeries.mul_inv_cancel sinhSqrtSeries
    (by rw [constantCoeff_sinhSqrtSeries_eq]; exact one_ne_zero))
  rw [coeff_mul, Finset.Nat.antidiagonal_succ, sum_cons, sum_map, coeff_one,
    if_neg (Nat.succ_ne_zero m), coeff_zero_eq_constantCoeff,
    constantCoeff_sinhSqrtSeries_eq, one_mul, add_eq_zero_iff_eq_neg] at h
  rw [h, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hle : ∀ k : ℕ, (1 : ℚ) / ((2 * (k + 1) + 1).factorial : ℚ) ≤ (1 / 2) ^ (k + 1) := fun k => by
    rw [div_pow, one_pow, one_div_le_one_div (by positivity) (by positivity)]
    have h2 : 2 ^ (k + 1) ≤ (2 * (k + 1) + 1).factorial := by
      clear h
      induction k with
      | zero => norm_num [Nat.factorial]
      | succ k ih =>
        rw [show 2 * (k + 1 + 1) + 1 = (2 * (k + 1) + 1) + 1 + 1 by ring, Nat.factorial_succ,
          Nat.factorial_succ (2 * (k + 1) + 1), pow_succ']
        exact Nat.mul_le_mul (by omega) (ih.trans (Nat.le_mul_of_pos_left _ (by omega)))
    exact_mod_cast h2
  refine le_trans (sum_le_sum fun k hk => ?_) (?_ : ∑ k ∈ range (m + 1), (1 / 2 : ℚ) ^ (k + 1) ≤ 1)
  · simp only [Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map,
      Function.Embedding.refl_apply, abs_mul]
    refine (mul_le_mul_of_nonneg_left (ih (m - k) (by omega)) (abs_nonneg _)).trans ?_
    rw [mul_one, sinhSqrtSeries, coeff_mk, abs_of_nonneg (by positivity)]
    exact hle k
  · have hgeo : ∀ N : ℕ, ∑ k ∈ range N, (1 / 2 : ℚ) ^ (k + 1) = 1 - (1 / 2) ^ N := fun N => by
      induction N with
      | zero => simp
      | succ N ih => rw [sum_range_succ, ih]; ring
    rw [hgeo, sub_le_self_iff]
    positivity

/-- The inverse of `sinh √x / √x` at `u²`. -/
theorem evalsTo_inv_sinhSqrtSeries {u : ℝ} (hu : u ≠ 0) (hu1 : |u| < 1) :
    EvalsTo sinhSqrtSeries⁻¹ (u ^ 2) (u / Real.sinh u) := by
  have hx : |u ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg u) hu1 two_ne_zero
  have hs : Summable fun m => ‖((coeff m sinhSqrtSeries⁻¹ : ℚ) : ℝ) * (u ^ 2) ^ m‖ := by
    refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
      (summable_geometric_of_lt_one (abs_nonneg _) hx)
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (by positivity)
      (by exact_mod_cast abs_coeff_inv_sinhSqrtSeries_le m)
  refine ⟨hs, ?_⟩
  have hS := evalsTo_rescale_sinhSqrtSeries 1 u one_ne_zero hu
  rw [one_pow, rescale_one, RingHom.id_apply, Rat.cast_one, one_mul] at hS
  have hI : EvalsTo sinhSqrtSeries⁻¹ (u ^ 2)
      (∑' m, ((coeff m sinhSqrtSeries⁻¹ : ℚ) : ℝ) * (u ^ 2) ^ m) := ⟨hs, hs.of_norm.hasSum⟩
  have h := hS.mul hI
  rw [PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_sinhSqrtSeries_eq]; exact one_ne_zero)]
    at h
  have hv := h.2.unique (EvalsTo.one _).2
  convert hI.2 using 1
  have hsh : Real.sinh u ≠ 0 := Real.sinh_ne_zero.2 hu
  field_simp at hv ⊢
  linarith [hv]

/-- The constant term of the ratio of hyperbolic sines. -/
theorem constantCoeff_sinhRatioSeries_eq {n : ℕ} (p : Fin n → ℕ) :
    constantCoeff (sinhRatioSeries p) = 1 := by
  have h : ∀ a : ℚ, constantCoeff (rescale a sinhSqrtSeries) = 1 := fun a => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
    simp [sinhSqrtSeries]
  simp [sinhRatioSeries, map_prod, h, constantCoeff_sinhSqrtSeries_eq]

/-- The linear term of the ratio of hyperbolic sines. -/
theorem coeff_one_sinhRatioSeries {n : ℕ} (p : Fin n → ℕ) :
    coeff 1 (sinhRatioSeries p) = (2 - (n : ℚ) + ∑ i, ((p i : ℚ) ^ 2)⁻¹) / 6 := by
  have hmul : ∀ φ ψ : PowerSeries ℚ, constantCoeff φ = 1 → constantCoeff ψ = 1 →
      coeff 1 (φ * ψ) = coeff 1 φ + coeff 1 ψ := fun φ ψ h h' => by
    rw [coeff_one_mul, h, h', mul_one, mul_one]
  have hpow : ∀ (φ : PowerSeries ℚ) (k : ℕ), constantCoeff φ = 1 →
      coeff 1 (φ ^ k) = k * coeff 1 φ := fun φ k h => by
    rw [coeff_one_pow, h, one_pow, mul_one]
  have hprod : ∀ (s : Finset (Fin n)) (a : Fin n → ℚ),
      coeff 1 (∏ i ∈ s, rescale (a i) sinhSqrtSeries) = ∑ i ∈ s, a i / 6 ∧
        constantCoeff (∏ i ∈ s, rescale (a i) sinhSqrtSeries) = 1 := fun s a => by
    induction s using Finset.induction_on with
    | empty => simp [coeff_one]
    | insert j s hj ih =>
      have h1 : constantCoeff (rescale (a j) sinhSqrtSeries) = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
        simp [sinhSqrtSeries]
      rw [prod_insert hj, sum_insert hj, hmul _ _ h1 ih.2, ih.1, map_mul, h1, ih.2, one_mul,
        coeff_rescale, sinhSqrtSeries, coeff_mk]
      norm_num [Nat.factorial, div_eq_mul_inv]
  have hS1 : coeff 1 sinhSqrtSeries = 1 / 6 := by norm_num [sinhSqrtSeries, Nat.factorial]
  have hI0 : constantCoeff sinhSqrtSeries⁻¹ = 1 := by
    simp [constantCoeff_inv, constantCoeff_sinhSqrtSeries_eq]
  have hI1 : coeff 1 sinhSqrtSeries⁻¹ = -(1 / 6) := by
    have h := hmul _ _ constantCoeff_sinhSqrtSeries_eq hI0
    rw [PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_sinhSqrtSeries_eq]; exact one_ne_zero),
      coeff_one, if_neg one_ne_zero, hS1] at h
    linarith
  obtain ⟨h1, h2⟩ := hprod univ fun i => ((p i : ℚ) ^ 2)⁻¹
  rw [sinhRatioSeries, hmul _ _ (by simp [h2, constantCoeff_sinhSqrtSeries_eq])
      (by simp [hI0]), hmul _ _ h2 (by simp [constantCoeff_sinhSqrtSeries_eq]), h1,
    hpow _ _ constantCoeff_sinhSqrtSeries_eq, hpow _ _ hI0, hS1, hI1, ← Finset.sum_div]
  push_cast
  ring

/-- **The ratio of hyperbolic sines as a convergent series.** -/
theorem hasSum_sinhRatioSeries {n : ℕ} (p : Fin n → ℕ) (hp : ∀ i, p i ≠ 0) {u : ℝ} (hu : u ≠ 0)
    (hu1 : |u| < 1) :
    HasSum (fun m : ℕ => ((coeff m (sinhRatioSeries p) : ℚ) : ℝ) * u ^ (2 * m + 2))
      ((∏ i, (p i : ℝ) * Real.sinh (u / p i)) / Real.sinh u ^ ((n : ℤ) - 2)) := by
  have hS := evalsTo_rescale_sinhSqrtSeries 1 u one_ne_zero hu
  rw [one_pow, rescale_one, RingHom.id_apply, Rat.cast_one, one_mul] at hS
  have hP : EvalsTo (∏ i, rescale (((p i : ℚ) ^ 2)⁻¹) sinhSqrtSeries) (u ^ 2)
      (∏ i, (p i : ℝ) * Real.sinh (u / p i) / u) := EvalsTo.prod _ fun i _ => by
    have h := evalsTo_rescale_sinhSqrtSeries (p i : ℚ)⁻¹ u
      (inv_ne_zero (Nat.cast_ne_zero.2 (hp i))) hu
    rw [inv_pow] at h
    convert h using 1
    have : (p i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hp i)
    push_cast
    rw [← div_eq_inv_mul]
    field_simp
  have hG : EvalsTo (sinhRatioSeries p) (u ^ 2) _ :=
    (hP.mul (hS.pow 2)).mul ((evalsTo_inv_sinhSqrtSeries hu hu1).pow n)
  have hterm : ∀ m : ℕ, ((coeff m (sinhRatioSeries p) : ℚ) : ℝ) * u ^ (2 * m + 2) =
      ((coeff m (sinhRatioSeries p) : ℚ) : ℝ) * (u ^ 2) ^ m * u ^ 2 := fun m => by ring
  simp only [hterm]
  have hsh : Real.sinh u ≠ 0 := Real.sinh_ne_zero.2 hu
  rw [show (∏ i, (p i : ℝ) * Real.sinh (u / p i)) / Real.sinh u ^ ((n : ℤ) - 2) =
      (∏ i, (p i : ℝ) * Real.sinh (u / p i) / u) * (Real.sinh u / u) ^ 2 *
        (u / Real.sinh u) ^ n * u ^ 2 from ?_]
  · exact hG.2.mul_right (u ^ 2)
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_pow, div_pow,
    zpow_sub₀ hsh, zpow_natCast, show Real.sinh u ^ (2 : ℤ) = Real.sinh u ^ 2 by norm_cast]
  field_simp

end ChernSimons

end
