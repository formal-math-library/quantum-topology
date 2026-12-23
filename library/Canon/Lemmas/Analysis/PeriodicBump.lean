/-
Smooth periodic bumps on the line.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Round

/-!
# Periodic bumps

A smooth function `ζ` on the line which vanishes outside an interval `(-r, r)` with `r < 1` is
placed on the circle `ℝ / 2πℤ` at a point `θ₀`, at the scale `l < π`: there is a smooth
`2π`-periodic function `b` with `b (θ₀ + ϑ) = ζ (ϑ / l)` for `|ϑ| ≤ l`, which vanishes at the
parameters that are not within `l` of `θ₀` modulo `2π`.

## Main results

* `PeriodicBump.exists_contDiff_periodic_bump`: the statement.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace PeriodicBump

/-- **A periodic bump.**  Let `ζ` be a smooth function on the line which vanishes at the points
`y` with `r ≤ |y|`, where `r < 1`, and let `0 < l < π`.  There is a smooth function `b` of period
`2π` with `b (θ₀ + ϑ) = ζ (ϑ / l)` for `|ϑ| ≤ l` which vanishes at every parameter at distance
at least `l` from all the points `θ₀ + 2πk`. -/
theorem exists_contDiff_periodic_bump {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) {r : ℝ} (hr : r < 1)
    (hsupp : ∀ y, r ≤ |y| → ζ y = 0) (θ₀ : ℝ) {l : ℝ} (hl : 0 < l) (hlπ : l < Real.pi) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ Function.Periodic b (2 * Real.pi) ∧
      (∀ ϑ, |ϑ| ≤ l → b (θ₀ + ϑ) = ζ (ϑ / l)) ∧
      ∀ θ, (∀ k : ℤ, l ≤ |θ - θ₀ - k * (2 * Real.pi)|) → b θ = 0 := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  -- the formula
  let b : ℝ → ℝ := fun θ => ζ ((θ - θ₀ - round ((θ - θ₀) / (2 * Real.pi)) * (2 * Real.pi)) / l)
  -- the distance from `θ - θ₀` to the nearest multiple of the period
  have hdist : ∀ θ : ℝ, |θ - θ₀ - round ((θ - θ₀) / (2 * Real.pi)) * (2 * Real.pi)| =
      2 * Real.pi * |(θ - θ₀) / (2 * Real.pi) - round ((θ - θ₀) / (2 * Real.pi))| := by
    intro θ
    rw [← abs_of_pos hπ, ← abs_mul, abs_of_pos hπ]
    congr 1
    field_simp
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · -- smoothness
    rw [contDiff_iff_contDiffAt]
    intro θ
    set x := (θ - θ₀) / (2 * Real.pi) with hx
    rcases lt_or_eq_of_le (abs_sub_round x) with hlt | heq
    · -- near `θ` the nearest multiple does not change
      have hopen : {θ' : ℝ | |(θ' - θ₀) / (2 * Real.pi) - round x| < 1 / 2} ∈ 𝓝 θ := by
        refine IsOpen.mem_nhds (isOpen_lt ?_ continuous_const) hlt
        fun_prop
      have hev : b =ᶠ[𝓝 θ] fun θ' => ζ ((θ' - θ₀ - round x * (2 * Real.pi)) / l) := by
        filter_upwards [hopen] with θ' hθ'
        have hround : round ((θ' - θ₀) / (2 * Real.pi)) = round x := by
          rw [round_eq]
          rw [abs_lt] at hθ'
          rw [Int.floor_eq_iff]
          constructor <;> linarith [hθ'.1, hθ'.2]
        simp only [b, hround]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact (hζ.comp (((contDiff_id.sub contDiff_const).sub contDiff_const).div_const l)).contDiffAt
    · -- near `θ` the function vanishes
      have hgap : 0 < Real.pi - r * l := by
        rcases le_or_gt r 0 with h0 | h0
        · nlinarith [Real.pi_pos]
        · nlinarith
      have hopen : Ioo (θ - (Real.pi - r * l)) (θ + (Real.pi - r * l)) ∈ 𝓝 θ :=
        Ioo_mem_nhds (by linarith) (by linarith)
      have hev : b =ᶠ[𝓝 θ] fun _ => 0 := by
        filter_upwards [hopen] with θ' hθ'
        refine hsupp _ ?_
        rw [abs_div, abs_of_pos hl, le_div_iff₀ hl, hdist θ']
        set x' := (θ' - θ₀) / (2 * Real.pi) with hx'
        have h1 : 1 / 2 ≤ |x - round x'| := heq ▸ round_le x (round x')
        have h2 : |x - round x'| ≤ |x - x'| + |x' - round x'| := by
          have := abs_sub_le x x' (round x')
          exact this
        have h3 : |x - x'| = |θ - θ'| / (2 * Real.pi) := by
          rw [hx, hx', ← sub_div, abs_div, abs_of_pos hπ]
          congr 2
          ring
        have h4 : |θ - θ'| < Real.pi - r * l := by
          rw [abs_lt]
          constructor <;> linarith [hθ'.1, hθ'.2]
        have h5 : 2 * Real.pi * |x - x'| < Real.pi - r * l := by
          rw [h3, mul_div_cancel₀ _ hπ.ne']
          exact h4
        nlinarith
      exact ContDiffAt.congr_of_eventuallyEq contDiffAt_const hev
  · -- periodicity
    intro θ
    have e : (θ + 2 * Real.pi - θ₀) / (2 * Real.pi) = (θ - θ₀) / (2 * Real.pi) + 1 := by
      field_simp
      ring
    simp only [b, e, round_add_one]
    congr 1
    push_cast
    ring
  · -- the formula near `θ₀`
    intro ϑ hϑ
    have hround : round ((θ₀ + ϑ - θ₀) / (2 * Real.pi)) = 0 := by
      rw [add_sub_cancel_left, round_eq, Int.floor_eq_iff]
      rw [abs_le] at hϑ
      have h1 : -(1 / 2) < ϑ / (2 * Real.pi) := by
        rw [lt_div_iff₀ hπ]
        linarith [hϑ.1]
      have h2 : ϑ / (2 * Real.pi) < 1 / 2 := by
        rw [div_lt_iff₀ hπ]
        linarith [hϑ.2]
      constructor
      · push_cast
        linarith
      · push_cast
        linarith
    rw [add_sub_cancel_left] at hround
    simp only [b, add_sub_cancel_left, hround, Int.cast_zero, zero_mul, sub_zero]
  · -- vanishing away from `θ₀`
    intro θ hθ
    refine hsupp _ ?_
    rw [abs_div, abs_of_pos hl, le_div_iff₀ hl]
    have h1 := hθ (round ((θ - θ₀) / (2 * Real.pi)))
    nlinarith [abs_nonneg (θ - θ₀ - round ((θ - θ₀) / (2 * Real.pi)) * (2 * Real.pi))]

end PeriodicBump
