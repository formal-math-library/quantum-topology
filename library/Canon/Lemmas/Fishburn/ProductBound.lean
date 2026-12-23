import Canon.Lemmas.KZAssociator.Values
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The value of the dilogarithm at one half and the product `∏ (2 ^ (i / m) - 1)`

The reflection formula gives `Li₂(1/2) = π ^ 2 / 12 - (log 2) ^ 2 / 2`. With the logarithm
series this bounds the product of the numbers `2 ^ (i / m) - 1` for `1 ≤ i ≤ m` by a constant
times `√m * exp (-π ^ 2 m / (12 log 2))`.

* `Fishburn.hasSum_half_pow_div_sq`: the value of the dilogarithm at one half.
* `Fishburn.prod_exp_sub_one_le`: the bound on the product.
-/

namespace Fishburn

open Finset Real

/-- `∑ (1/2)^k / k^2 = π ^ 2 / 12 - (log 2) ^ 2 / 2`. -/
theorem hasSum_half_pow_div_sq :
    HasSum (fun k : ℕ => (2⁻¹ : ℝ) ^ k / (k : ℝ) ^ 2) (π ^ 2 / 12 - log 2 ^ 2 / 2) := by
  have hs : Summable fun k : ℕ => (2⁻¹ : ℝ) ^ k / (k : ℝ) ^ 2 := by
    refine .of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (Real.summable_nat_pow_inv.2 one_lt_two)
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have h := KZAssociator.li2_add_li2_one_sub KZAssociator.half_mem_lens
  rw [show (1 : ℂ) - 2⁻¹ = 2⁻¹ by norm_num] at h
  have h2 : KZAssociator.li2 2⁻¹ = ((∑' k : ℕ, (2⁻¹ : ℝ) ^ k / (k : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [KZAssociator.li2, Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    push_cast
    ring
  have h3 : Complex.log 2⁻¹ = ((-log 2 : ℝ) : ℂ) := by
    rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num),
      Real.log_inv]
  rw [h2, h3, ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.ofReal_inj] at h
  rw [show π ^ 2 / 12 - log 2 ^ 2 / 2 = ∑' k : ℕ, (2⁻¹ : ℝ) ^ k / (k : ℝ) ^ 2 by linarith]
  exact hs.hasSum

/-- The partial sums of `∑ (1 - 2⁻ᵏ) / k ^ 2` reach their limit up to `2 / m`. -/
theorem le_sum_one_sub_half_pow_div_sq (m : ℕ) (hm : 0 < m) :
    π ^ 2 / 12 + log 2 ^ 2 / 2 - 2 / m ≤
      ∑ k ∈ range m, (1 - (2⁻¹ : ℝ) ^ (k + 1)) / ((k : ℝ) + 1) ^ 2 := by
  set f : ℕ → ℝ := fun k => (1 - (2⁻¹ : ℝ) ^ k) / (k : ℝ) ^ 2 with hf
  have hsum : HasSum f (π ^ 2 / 12 + log 2 ^ 2 / 2) := by
    have h := hasSum_zeta_two.sub hasSum_half_pow_div_sq
    rw [show π ^ 2 / 6 - (π ^ 2 / 12 - log 2 ^ 2 / 2) = π ^ 2 / 12 + log 2 ^ 2 / 2 by ring] at h
    simpa [hf, sub_div] using h
  have hle : ∀ N, ∑ k ∈ range N, f k ≤
      (∑ k ∈ range m, (1 - (2⁻¹ : ℝ) ^ (k + 1)) / ((k : ℝ) + 1) ^ 2) + 2 / m := by
    intro N
    have hpos : ∀ k, 0 ≤ f k := fun k =>
      div_nonneg (sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))) (sq_nonneg _)
    have hsub : range N ⊆ range (m + 1) ∪ Ioo m N := fun k hk => by
      simp only [mem_union, Finset.mem_range, mem_Ioo] at hk ⊢
      omega
    refine (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hpos k).trans ?_
    rw [sum_union (disjoint_left.2 fun k hk hk' => by
      simp only [Finset.mem_range, mem_Ioo] at hk hk'; omega)]
    refine add_le_add ?_ ?_
    · rw [sum_range_succ']
      simp [hf]
    · calc ∑ k ∈ Ioo m N, f k ≤ ∑ k ∈ Ioo m N, ((k : ℝ) ^ 2)⁻¹ := by
            refine sum_le_sum fun k _ => ?_
            simp only [hf, div_eq_mul_inv]
            exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))
        _ ≤ 2 / (m + 1) := sum_Ioo_inv_sq_le m N
        _ ≤ 2 / m := by gcongr; linarith
  have := le_of_tendsto' hsum.tendsto_sum_nat hle
  linarith

/-- `1 / (e ^ w - 1) ≥ 1 / w - 1 / 2` for `w > 0`. -/
theorem inv_sub_half_le_inv_exp_sub_one {w : ℝ} (hw : 0 < w) :
    w⁻¹ - 2⁻¹ ≤ (exp w - 1)⁻¹ := by
  have he : 0 < exp w - 1 := sub_pos.2 (one_lt_exp_iff.2 hw)
  rcases le_or_gt 2 w with h | h
  · exact (sub_nonpos.2 (inv_anti₀ two_pos h)).trans (inv_nonneg.2 he.le)
  · have hv : |w / 2| < 1 := by rw [abs_of_pos (by positivity)]; linarith
    have hs := hasSum_log_sub_log_of_abs_lt_one hv
    have hl : w ≤ log (1 + w / 2) - log (1 - w / 2) := by
      refine le_trans (le_of_eq ?_) (le_hasSum hs 0 fun k _ => by positivity)
      simp
      ring
    have hb : exp w * (1 - w / 2) ≤ 1 + w / 2 := by
      have := exp_le_exp.2 hl
      rwa [exp_sub, exp_log (by positivity), exp_log (by linarith),
        le_div_iff₀ (by linarith)] at this
    rw [le_inv_comm₀ (sub_pos.2 (inv_strictAnti₀ hw h)) he] at *
    rw [show w⁻¹ - 2⁻¹ = (1 - w / 2) / w by field_simp, inv_div, le_div_iff₀ (by linarith)]
    linarith

/-- `∏ (2 ^ (i / m) - 1) ≤ C √m exp (-π ^ 2 m / (12 log 2))`, the product over `1 ≤ i ≤ m`. -/
theorem prod_exp_sub_one_le : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
    ∏ i ∈ range m, (exp ((i + 1 : ℕ) * (log 2 / m)) - 1) ≤
      C * √m * exp (-(π ^ 2 / (12 * log 2)) * m) := by
  refine ⟨exp (log 2 / 2 + 2 / log 2 + 2⁻¹), exp_pos _, fun m hm => ?_⟩
  set L := log 2 with hL
  have hL0 : 0 < L := log_pos one_lt_two
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hy : ∀ i : ℕ, 0 < ((i + 1 : ℕ) : ℝ) * (L / m) := fun i => by positivity
  have hpos : ∀ i : ℕ, 0 < exp ((i + 1 : ℕ) * (L / m)) - 1 := fun i =>
    sub_pos.2 (one_lt_exp_iff.2 (hy i))
  have key : ∑ i ∈ range m, log (exp ((i + 1 : ℕ) * (L / m)) - 1) ≤
      L / 2 + 2 / L + 2⁻¹ + 2⁻¹ * log m + -(π ^ 2 / (12 * L)) * m := by
    have h1 : ∀ i ∈ range m, log (exp ((i + 1 : ℕ) * (L / m)) - 1) ≤ (i + 1 : ℕ) * (L / m) -
        ∑ k ∈ range m, exp (-((k + 1 : ℕ) * (L / m))) ^ (i + 1) / ((k : ℝ) + 1) := by
      intro i _
      set y := ((i + 1 : ℕ) : ℝ) * (L / m) with hyd
      have hlt : |exp (-y)| < 1 := by
        rw [abs_exp, exp_lt_one_iff]
        exact neg_lt_zero.2 (hy i)
      have hs := sum_le_hasSum (range m) (fun k _ => by positivity)
        (hasSum_pow_div_log_of_abs_lt_one hlt)
      have he : log (exp y - 1) = y + log (1 - exp (-y)) := by
        rw [show exp y - 1 = exp y * (1 - exp (-y)) by rw [mul_sub, mul_one, ← exp_add]; simp,
          log_mul (exp_ne_zero _) (sub_pos.2 (lt_of_le_of_lt (le_abs_self _) hlt)).ne', log_exp]
      have hk : ∀ k : ℕ, exp (-((k + 1 : ℕ) * (L / m))) ^ (i + 1) = exp (-y) ^ (k + 1) := by
        intro k
        rw [← exp_nat_mul, ← exp_nat_mul, hyd]
        congr 1
        ring
      simp_rw [hk]
      linarith
    refine (sum_le_sum h1).trans ?_
    rw [sum_sub_distrib, sum_comm, ← Finset.sum_mul]
    have h2 : (∑ i ∈ range m, ((i + 1 : ℕ) : ℝ)) * (L / m) = L / 2 * m + L / 2 := by
      have : ∀ n : ℕ, (∑ i ∈ range n, ((i + 1 : ℕ) : ℝ)) * 2 = n * (n + 1) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [sum_range_succ, add_mul, ih]; push_cast; ring
      have h' := this m
      field_simp
      linear_combination h'
    have h3 : ∀ k ∈ range m,
        (1 - (2⁻¹ : ℝ) ^ (k + 1)) / ((k : ℝ) + 1) ^ 2 * (m / L) - 2⁻¹ / ((k : ℝ) + 1) ≤
          ∑ i ∈ range m, exp (-((k + 1 : ℕ) * (L / m))) ^ (i + 1) / ((k : ℝ) + 1) := by
      intro k _
      set w := ((k + 1 : ℕ) : ℝ) * (L / m) with hwd
      have hw : 0 < w := hy k
      have hq : exp (-w) ≠ 1 := by simp [hw.ne']
      have hqm : exp (-w) ^ m = (2⁻¹ : ℝ) ^ (k + 1) := by
        rw [← exp_nat_mul, hwd, show (m : ℝ) * -(((k + 1 : ℕ) : ℝ) * (L / m)) =
          ((k + 1 : ℕ) : ℝ) * -L by field_simp, exp_nat_mul, exp_neg, hL, exp_log two_pos]
      have hgeom : ∑ i ∈ range m, exp (-w) ^ (i + 1) =
          (1 - (2⁻¹ : ℝ) ^ (k + 1)) * (exp w - 1)⁻¹ := by
        simp_rw [pow_succ]
        rw [← Finset.sum_mul, geom_sum_eq hq, hqm, exp_neg]
        have : exp w - 1 ≠ 0 := (sub_pos.2 (one_lt_exp_iff.2 hw)).ne'
        have := exp_ne_zero w
        have : 1 - exp w ≠ 0 := by
          rw [← neg_ne_zero, neg_sub]
          assumption
        field_simp
        ring
      rw [← Finset.sum_div, hgeom]
      have h01 : 0 ≤ 1 - (2⁻¹ : ℝ) ^ (k + 1) ∧ 1 - (2⁻¹ : ℝ) ^ (k + 1) ≤ 1 :=
        ⟨sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num)), sub_le_self _ (by positivity)⟩
      refine le_trans ?_ (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (inv_sub_half_le_inv_exp_sub_one hw) h01.1) (by positivity))
      rw [hwd]
      push_cast
      rw [mul_sub, sub_div ((1 - (2⁻¹ : ℝ) ^ (k + 1)) * _)]
      refine sub_le_sub (le_of_eq ?_) (div_le_div_of_nonneg_right
        (c := (k : ℝ) + 1) ?_ (by positivity))
      · field_simp
      · nlinarith [h01.2]
    have h4 := sum_le_sum h3
    rw [sum_sub_distrib, ← Finset.sum_mul] at h4
    have h5 := mul_le_mul_of_nonneg_right (le_sum_one_sub_half_pow_div_sq m hm)
      (show (0 : ℝ) ≤ m / L by positivity)
    have h6 : ∑ k ∈ range m, (2⁻¹ : ℝ) / ((k : ℝ) + 1) ≤ 2⁻¹ * (1 + log m) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log m)
        (by norm_num : (0 : ℝ) ≤ 2⁻¹))
      rw [harmonic, Rat.cast_sum, Finset.mul_sum]
      refine sum_congr rfl fun k _ => ?_
      push_cast
      ring
    have h7 : (π ^ 2 / 12 + L ^ 2 / 2 - 2 / m) * (m / L) =
        π ^ 2 / (12 * L) * m + L / 2 * m - 2 / L := by
      field_simp
    rw [h2]
    rw [← hL, h7] at h5
    linarith
  calc ∏ i ∈ range m, (exp ((i + 1 : ℕ) * (L / m)) - 1)
      = exp (∑ i ∈ range m, log (exp ((i + 1 : ℕ) * (L / m)) - 1)) := by
        rw [exp_sum]
        exact prod_congr rfl fun i _ => (exp_log (hpos i)).symm
    _ ≤ exp (L / 2 + 2 / L + 2⁻¹ + 2⁻¹ * log m + -(π ^ 2 / (12 * L)) * m) := exp_le_exp.2 key
    _ = _ := by
        rw [exp_add, exp_add (L / 2 + 2 / L + 2⁻¹), sqrt_eq_rpow, rpow_def_of_pos hmR,
          mul_comm (log (m : ℝ)) (1 / 2)]
        norm_num

end Fishburn
