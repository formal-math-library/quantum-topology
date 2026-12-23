/-
A periodic height that is positive on one arc of a turn and negative on the other.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A height with one positive arc

For a centre `a₀`, a half length `r` and a size `ε` the height `ε (cos (x - a₀) - cos r)` is
positive exactly on the arc of length `2 r` about `a₀`, modulo whole turns.

## Main results

* `FloerAnalysis.Surgery.exists_arcHeight`: the height and its signs.
-/

open scoped ContDiff Real
open Set

noncomputable section

namespace FloerAnalysis.Surgery

/-- **A height with one positive arc in every turn.** -/
theorem exists_arcHeight (a₀ : ℝ) {r ε : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ (x : ℝ) (k : ℤ), g (x + k * (2 * π)) = g x) ∧
      (∀ x, -(2 * ε) ≤ g x ∧ g x ≤ ε) ∧ g (a₀ + r) = 0 ∧ g (a₀ - r) = 0 ∧
      g (a₀ - r + 2 * π) = 0 ∧
      (∀ x, |x - a₀| < r → 0 < g x) ∧ (∀ x, |x - a₀| ≤ r → 0 ≤ g x) ∧
      (∀ x ∈ Ioo (a₀ + r) (a₀ - r + 2 * π), g x < 0) ∧
      (∀ x ∈ Icc (a₀ + r) (a₀ - r + 2 * π), g x ≤ 0) ∧
      (∀ x, 0 ≤ g x → ∃ (y : ℝ) (k : ℤ), x = y + k * (2 * π) ∧ |y - a₀| ≤ r) ∧
      ∀ x, g x ≤ 0 → ∃ (y : ℝ) (k : ℤ), x = y + k * (2 * π) ∧
        y ∈ Icc (a₀ + r) (a₀ - r + 2 * π) := by
  have hπ := Real.pi_gt_three
  set g : ℝ → ℝ := fun x => ε * (Real.cos (x - a₀) - Real.cos r) with hg
  have hcr : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hper : ∀ (x : ℝ) (k : ℤ), g (x + k * (2 * π)) = g x := fun x k => by
    simp only [hg]
    rw [show x + k * (2 * π) - a₀ = x - a₀ + k * (2 * π) by ring, Real.cos_add_int_mul_two_pi]
  have hpos : ∀ x, |x - a₀| < r → 0 < g x := fun x hx => by
    refine mul_pos hε (sub_pos.2 ?_)
    rw [← Real.cos_abs (x - a₀)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hx
  have hnonneg : ∀ x, |x - a₀| ≤ r → 0 ≤ g x := fun x hx => by
    refine mul_nonneg hε.le (sub_nonneg.2 ?_)
    rw [← Real.cos_abs (x - a₀)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hx
  have hneg : ∀ x ∈ Ioo (a₀ + r) (a₀ - r + 2 * π), g x < 0 := fun x hx => by
    refine mul_neg_of_pos_of_neg hε (sub_neg.2 ?_)
    rcases le_total (x - a₀) π with hxp | hxp
    · exact Real.cos_lt_cos_of_nonneg_of_le_pi hr.le hxp (by linarith [hx.1])
    · rw [← Real.cos_two_pi_sub (x - a₀)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hr.le (by linarith) (by linarith [hx.2])
  have hnonpos : ∀ x ∈ Icc (a₀ + r) (a₀ - r + 2 * π), g x ≤ 0 := fun x hx => by
    refine mul_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.2 ?_)
    rcases le_total (x - a₀) π with hxp | hxp
    · exact Real.cos_le_cos_of_nonneg_of_le_pi hr.le hxp (by linarith [hx.1])
    · rw [← Real.cos_two_pi_sub (x - a₀)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hr.le (by linarith) (by linarith [hx.2])
  refine ⟨g, contDiff_const.mul
      ((Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)).sub contDiff_const), hper,
    fun x => ?_, by simp [hg], by simp [hg], ?_, hpos, hnonneg, hneg, hnonpos, fun x hx => ?_,
    fun x hx => ?_⟩
  · have h1 := Real.neg_one_le_cos (x - a₀)
    have h2 := Real.cos_le_one (x - a₀)
    have h3 := Real.cos_le_one r
    simp only [hg]
    constructor <;> nlinarith
  · simp only [hg]
    rw [show a₀ - r + 2 * π - a₀ = 2 * π - r by ring, Real.cos_two_pi_sub, sub_self, mul_zero]
  · have hm := toIcoMod_mem_Ico Real.two_pi_pos (-π) (x - a₀)
    have hs := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (-π) (x - a₀)
    rw [zsmul_eq_mul] at hs
    refine ⟨a₀ + toIcoMod Real.two_pi_pos (-π) (x - a₀), toIcoDiv Real.two_pi_pos (-π) (x - a₀),
      by linarith, ?_⟩
    set z := toIcoMod Real.two_pi_pos (-π) (x - a₀)
    rw [add_sub_cancel_left]
    by_contra hlt
    have hc : Real.cos z = Real.cos (x - a₀) := by rw [← hs, Real.cos_add_int_mul_two_pi]
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hr.le
      (abs_le.2 ⟨hm.1, by linarith [hm.2]⟩) (not_le.1 hlt)
    rw [Real.cos_abs, hc] at this
    exact absurd hx (not_le.2 (mul_neg_of_pos_of_neg hε (sub_neg.2 this)))
  · have hm := toIcoMod_mem_Ico Real.two_pi_pos 0 (x - a₀)
    have hs := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 (x - a₀)
    rw [zsmul_eq_mul] at hs
    refine ⟨a₀ + toIcoMod Real.two_pi_pos 0 (x - a₀), toIcoDiv Real.two_pi_pos 0 (x - a₀),
      by linarith, ?_⟩
    set z := toIcoMod Real.two_pi_pos 0 (x - a₀)
    set k := toIcoDiv Real.two_pi_pos 0 (x - a₀)
    rw [show x = a₀ + z + k * (2 * π) by linarith, hper] at hx
    by_contra hout
    rw [mem_Icc, not_and_or, not_le, not_le] at hout
    rcases hout with h1 | h1
    · exact absurd hx (not_le.2 (hpos _ (by
        rw [add_sub_cancel_left, abs_of_nonneg hm.1]; linarith)))
    · have := hpos (a₀ + z + ((-1 : ℤ) : ℝ) * (2 * π)) (by
        push_cast
        rw [abs_lt]
        constructor <;> linarith [hm.2])
      rw [hper] at this
      exact absurd hx (not_le.2 this)

end FloerAnalysis.Surgery

end
