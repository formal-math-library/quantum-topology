import Canon.Data.Int.Floor.Elementary
import Mathlib.Algebra.Polynomial.FieldDivision

open Polynomial

namespace Floor.Elementary.Sanity

/-- Floor: `⌊-0.5⌋ = -1` (not `0`) and `⌊8/3⌋ = 2`. -/
theorem floor_test : ⌊(-0.5 : ℝ)⌋ = -1 ∧ ⌊(8 / 3 : ℝ)⌋ = 2 := by
  constructor <;> rw [Int.floor_eq_iff] <;> norm_num

/-- Ceiling: `⌈-0.5⌉ = 0` (not `-1`). -/
theorem ceil_test : ⌈(-0.5 : ℝ)⌉ = 0 := by
  rw [Int.ceil_eq_iff]; norm_num

/-- Mod operator: `b ∣ a ↔ a mod b = 0`, for all integers `a, b`. -/
theorem fmod_test (a b : ℤ) : b ∣ a ↔ a.fmod b = 0 :=
  Int.dvd_iff_fmod_eq_zero

/-- Over `ℤ`, `X² mod (1 - X) = 1`; the divisor has leading coefficient `-1`, a unit, and is not
monic. -/
theorem modOfIsUnitLeadingCoeff_int (hh : IsUnit (-(X - C 1) : ℤ[X]).leadingCoeff) :
    modOfIsUnitLeadingCoeff (X ^ 2) (-(X - C 1)) hh = 1 := by
  have hlc : (-(X - C 1) : ℤ[X]).leadingCoeff = -1 := by
    rw [leadingCoeff_neg, leadingCoeff_X_sub_C]
  have hu : (↑hh.unit⁻¹ : ℤ) = -1 := by
    rw [Int.units_inv_eq_self, IsUnit.unit_spec, hlc]
  have hm : (-(X - C 1) : ℤ[X]) * C (-1) = X - C 1 := by
    rw [map_neg, map_one]; ring
  rw [modOfIsUnitLeadingCoeff, hu, hm, modByMonic_X_sub_C_eq_C_eval]
  simp

/-- Over a field, the remainder is Mathlib's Euclidean-domain remainder `g % h`. -/
theorem modOfIsUnitLeadingCoeff_eq_mod {K : Type*} [Field K] (g h : K[X])
    (hh : IsUnit h.leadingCoeff) : modOfIsUnitLeadingCoeff g h hh = g % h := by
  rw [modOfIsUnitLeadingCoeff, Polynomial.mod_def, Units.val_inv_eq_inv_val, IsUnit.unit_spec]

/-- Degenerate case: the remainder on division by a unit constant `C u` is `0`. -/
theorem modOfIsUnitLeadingCoeff_C_unit {R : Type*} [CommRing R] (g : R[X]) (u : Rˣ)
    (hh : IsUnit (C (u : R)).leadingCoeff) : modOfIsUnitLeadingCoeff g (C (u : R)) hh = 0 := by
  have hu : hh.unit = u := Units.ext (by rw [IsUnit.unit_spec, leadingCoeff_C])
  rw [modOfIsUnitLeadingCoeff, hu, ← map_mul, Units.mul_inv, map_one, modByMonic_one]

private theorem sInf_eq_of {s : Set ℕ} {n : ℕ} (hn : n ∈ s) (h : ∀ k < n, k ∉ s) :
    sInf s = n :=
  le_antisymm (Nat.sInf_le hn) (not_lt.1 fun hlt => h _ hlt (Nat.sInf_mem ⟨n, hn⟩))

/-- Degenerate case: `log* 1 = 0` (no application of `log₂` is needed). -/
theorem logStar_one : Real.logStar 1 = 0 := by
  unfold Real.logStar
  exact sInf_eq_of (by simp) (by simp)

/-- `log* 2 = 1`: one application reaches `log₂ 2 = 1`, which counts as `≤ 1`. -/
theorem logStar_two : Real.logStar 2 = 1 := by
  unfold Real.logStar
  refine sInf_eq_of ?_ ?_
  · show Real.logb 2 2 ≤ 1
    rw [Real.logb_self_eq_one one_lt_two]
  · intro k hk
    obtain rfl : k = 0 := by omega
    show ¬ (2 : ℝ) ≤ 1
    norm_num

/-- `log* (5/2) = 2`: `log₂ (5/2) ∈ (1, 2]` and then `log₂ (log₂ (5/2)) ≤ 1`. With the natural
logarithm it would be `1` (`ln (5/2) < 1`). -/
theorem logStar_five_halves : Real.logStar (5 / 2) = 2 := by
  have h2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
  have h1 : 1 < Real.logb 2 (5 / 2) := by
    have := Real.logb_lt_logb one_lt_two (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) < 5 / 2)
    rwa [h2] at this
  have h4 : Real.logb 2 (5 / 2) ≤ 2 := by
    have := Real.logb_le_logb_of_le one_lt_two (by norm_num : (0 : ℝ) < 5 / 2)
      (by norm_num : (5 / 2 : ℝ) ≤ 2 ^ 2)
    rwa [Real.logb_pow, h2, mul_one, Nat.cast_ofNat] at this
  unfold Real.logStar
  refine sInf_eq_of ?_ ?_
  · show Real.logb 2 (Real.logb 2 (5 / 2)) ≤ 1
    rw [← h2]
    exact Real.logb_le_logb_of_le one_lt_two (by linarith) h4
  · intro k hk
    match k, hk with
    | 0, _ => show ¬ (5 / 2 : ℝ) ≤ 1; norm_num
    | 1, _ => show ¬ Real.logb 2 (5 / 2) ≤ 1; linarith

/-- `M(3 - 4i) = 4`, not the Euclidean norm `5` and not `|Re| = 3`. -/
theorem maxNorm_three_sub_four_I : Complex.maxNorm (3 - 4 * Complex.I) = 4 := by
  have hre : (3 - 4 * Complex.I).re = 3 := by norm_num
  have him : (3 - 4 * Complex.I).im = -4 := by norm_num
  rw [Complex.maxNorm, hre, him, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_neg (by norm_num : (-4 : ℝ) < 0), neg_neg]
  exact max_eq_right (by norm_num)

/-- `M(-5 + 2i) = 5`, not `|Im| = 2` and not `max (Re, Im) = 2`. -/
theorem maxNorm_neg_five_add_two_I : Complex.maxNorm (-5 + 2 * Complex.I) = 5 := by
  have hre : (-5 + 2 * Complex.I).re = -5 := by norm_num
  have him : (-5 + 2 * Complex.I).im = 2 := by norm_num
  rw [Complex.maxNorm, hre, him, abs_of_neg (by norm_num : (-5 : ℝ) < 0),
    abs_of_pos (by norm_num : (0 : ℝ) < 2), neg_neg]
  exact max_eq_left (by norm_num)

/-- `M(α)` is the sup norm of `(Re α, Im α) ∈ ℝ × ℝ`. -/
theorem maxNorm_eq_norm_equivRealProd (α : ℂ) :
    Complex.maxNorm α = ‖Complex.equivRealProd α‖ := by
  rw [Complex.maxNorm, Prod.norm_def, Complex.equivRealProd_apply, Real.norm_eq_abs,
    Real.norm_eq_abs]

end Floor.Elementary.Sanity
