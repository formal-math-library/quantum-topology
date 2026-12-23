/-
Defining functions of the complement of an interval.
-/
import Canon.Lemmas.ComplementaryLemmas.MorseChoices.LineDirected
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Defining functions of the complement of an interval

For `n` even and positive, `max(1 - xⁿ, 0)` is a defining function of the complement of `(-1, 1)`.
We determine its derivative and that of its logarithm. For `n = 4` the critical point `0` of the
logarithm is degenerate.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.Line

variable {n : ℕ} {x : ℝ}

/-- The function `max(1 - xⁿ, 0)`. -/
def oneSubPow (n : ℕ) (x : ℝ) : ℝ := max (1 - x ^ n) 0

theorem one_sub_pow_pos (hn : Even n) (hn0 : n ≠ 0) (hx : x ∈ Ioo (-1) 1) : 0 < 1 - x ^ n :=
  sub_pos.2 (hn.pow_abs x ▸ pow_lt_one₀ (abs_nonneg x) (abs_lt.2 hx) hn0)

theorem oneSubPow_eq (hn : Even n) (hn0 : n ≠ 0) (hx : x ∈ Ioo (-1) 1) :
    oneSubPow n x = 1 - x ^ n :=
  max_eq_left (one_sub_pow_pos hn hn0 hx).le

theorem oneSubPow_eq_zero (hn : Even n) (hx : x ∉ Ioo (-1) 1) : oneSubPow n x = 0 :=
  max_eq_right (sub_nonpos.2 (hn.pow_abs x ▸ one_le_pow₀ (not_lt.1 fun h => hx (abs_lt.1 h))))

theorem preimage_oneSubPow_zero (hn : Even n) (hn0 : n ≠ 0) :
    oneSubPow n ⁻¹' {0} = (Ioo (-1) 1)ᶜ := by
  ext x
  refine ⟨fun h hx => ?_, oneSubPow_eq_zero hn⟩
  exact (one_sub_pow_pos hn hn0 hx).ne' ((oneSubPow_eq hn hn0 hx).symm.trans h)

theorem continuous_oneSubPow (n : ℕ) : Continuous (oneSubPow n) :=
  (continuous_const.sub (continuous_pow n)).max continuous_const

theorem contMDiffOn_oneSubPow (hn : Even n) (hn0 : n ≠ 0) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (oneSubPow n) {x | 0 < oneSubPow n x} := by
  have h : ContDiff ℝ ∞ fun x : ℝ => 1 - x ^ n := contDiff_const.sub (contDiff_id.pow n)
  refine contMDiffOn_iff_contDiffOn.2 (h.contDiffOn.congr fun x hx => ?_)
  exact oneSubPow_eq hn hn0 (by_contra fun h => lt_irrefl (0 : ℝ) (oneSubPow_eq_zero hn h ▸ hx))

theorem hasDerivAt_oneSubPow (hn : Even n) (hn0 : n ≠ 0) (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (oneSubPow n) (-(n * x ^ (n - 1))) x :=
  ((hasDerivAt_pow n x).const_sub 1).congr_of_eventuallyEq <| by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact oneSubPow_eq hn hn0 hy

theorem hasDerivAt_log_oneSubPow (hn : Even n) (hn0 : n ≠ 0) (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (fun y => Real.log (oneSubPow n y)) (-(n * x ^ (n - 1)) / (1 - x ^ n)) x := by
  have h := (hasDerivAt_oneSubPow hn hn0 hx).log
    (oneSubPow_eq hn hn0 hx ▸ (one_sub_pow_pos hn hn0 hx).ne')
  rwa [oneSubPow_eq hn hn0 hx] at h

/-- The critical point `0` of `log(1 - x⁴)` is degenerate. -/
theorem deriv_deriv_log_oneSubPow_four :
    deriv (fun y => Real.log (oneSubPow 4 y)) 0 = 0 ∧
      deriv (deriv fun y => Real.log (oneSubPow 4 y)) 0 = 0 := by
  have h4 : Even 4 := by decide
  have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  refine ⟨by rw [(hasDerivAt_log_oneSubPow h4 (by norm_num) h0).deriv]; norm_num, ?_⟩
  have hev : deriv (fun y => Real.log (oneSubPow 4 y)) =ᶠ[𝓝 0]
      fun y => -(4 * y ^ 3) / (1 - y ^ 4) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with y hy
    exact (hasDerivAt_log_oneSubPow h4 (by norm_num) hy).deriv
  rw [hev.deriv_eq]
  have hd := (((hasDerivAt_pow 3 (0 : ℝ)).const_mul 4).neg).div
    ((hasDerivAt_pow 4 (0 : ℝ)).const_sub 1) (by norm_num)
  exact hd.deriv.trans (by norm_num)

end ComplementaryLemmas.Line
