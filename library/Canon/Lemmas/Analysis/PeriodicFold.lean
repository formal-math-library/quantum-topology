/-
A smooth function of period one which is the identity on a window inside the unit interval.
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A periodic fold of the line

A map defined on the unit interval is turned into a map of period `1` on the whole line, equal
to the given map on a window inside the interval, by composing it with a smooth function of
period `1` which is the identity on the window and takes all its values in a closed interval
inside the open unit interval.  This file constructs such a function.

## Main results

* `SmoothReparam.exists_periodic_fold`: for `0 < u` and `v < 1` a smooth function of period `1`
  which is the identity on `[u - η, v + η]` and takes its values in `[lo, hi]`, where `0 < η`
  and `0 < lo < u - η`, `v + η < hi < 1`.
-/

open scoped ContDiff Topology
open Set

namespace SmoothReparam

/-- **A periodic fold.**  For `0 < u` and `v < 1` there is a smooth function `ρ` of period `1` on
the line which is the identity on a neighbourhood `[u - η, v + η]` of the window `[u, v]` and
takes all its values in a closed interval `[lo, hi]` inside the open unit interval: around the
middle `m` of the window it is `x ↦ m + (x - m) β (x - m)` for a bump function `β`, repeated
with period `1`. -/
theorem exists_periodic_fold {u v : ℝ} (hu : 0 < u) (hv : v < 1) :
    ∃ (ρ : ℝ → ℝ) (η lo hi : ℝ), 0 < η ∧ 0 < lo ∧ lo < u - η ∧ v + η < hi ∧ hi < 1 ∧
      ContDiff ℝ ∞ ρ ∧ (∀ x, ρ (x + 1) = ρ x) ∧ (∀ x, ρ x ∈ Icc lo hi) ∧
      ∀ x ∈ Icc (u - η) (v + η), ρ x = x := by
  -- a window `[u₁, v₁]` inside the unit interval which contains `1 / 2`, `u` and `v`
  set u₁ : ℝ := min u (1 / 2) with hu₁
  set v₁ : ℝ := max v (1 / 2) with hv₁
  have hu₁0 : 0 < u₁ := lt_min hu (by norm_num)
  have hu₁u : u₁ ≤ u := min_le_left _ _
  have hu₁h : u₁ ≤ 1 / 2 := min_le_right _ _
  have hv₁1 : v₁ < 1 := max_lt hv (by norm_num)
  have hv₁v : v ≤ v₁ := le_max_left _ _
  have hv₁h : 1 / 2 ≤ v₁ := le_max_right _ _
  -- the margin, the middle and the two radii
  set η : ℝ := min u₁ (1 - v₁) / 4 with hη
  have hmin : 0 < min u₁ (1 - v₁) := lt_min hu₁0 (by linarith)
  have hη0 : 0 < η := by positivity
  have hηu : 4 * η ≤ u₁ := by
    have := min_le_left u₁ (1 - v₁)
    rw [hη]
    linarith
  have hηv : 4 * η ≤ 1 - v₁ := by
    have := min_le_right u₁ (1 - v₁)
    rw [hη]
    linarith
  set m : ℝ := (u₁ + v₁) / 2 with hm
  set r₀ : ℝ := (v₁ - u₁) / 2 + η with hr₀
  set r₁ : ℝ := r₀ + η with hr₁
  have hr₀0 : 0 < r₀ := by rw [hr₀]; linarith
  have hr₀₁ : r₀ < r₁ := by rw [hr₁]; linarith
  have hr₁h : r₁ < 1 / 2 := by rw [hr₁, hr₀]; linarith
  let β : ContDiffBump (0 : ℝ) := ⟨r₀, r₁, hr₀0, hr₀₁⟩
  -- the fold on one period
  set g : ℝ → ℝ := fun y => y * β y with hg
  have hgsm : ContDiff ℝ ∞ g := contDiff_id.mul β.contDiff
  have hg0 : ∀ y, r₁ ≤ |y| → g y = 0 := fun y hy => by
    have h1 : β y = 0 := β.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])
    rw [hg]
    simp [h1]
  have hgid : ∀ y, |y| ≤ r₀ → g y = y := fun y hy => by
    have h1 : β y = 1 :=
      β.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero])
    rw [hg]
    simp [h1]
  have hgle : ∀ y, |g y| ≤ r₁ := fun y => by
    rcases le_or_gt r₁ |y| with hy | hy
    · rw [hg0 y hy, abs_zero]
      linarith
    · have h1 : |g y| = |y| * β y := by
        rw [hg]
        simp only
        rw [abs_mul, abs_of_nonneg β.nonneg]
      rw [h1]
      calc |y| * β y ≤ |y| * 1 := mul_le_mul_of_nonneg_left β.le_one (abs_nonneg y)
        _ ≤ r₁ := by linarith
  refine ⟨fun x => m + g (x - m - round (x - m)), η, m - r₁, m + r₁, hη0, ?_, ?_, ?_, ?_, ?_,
    fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · rw [hm, hr₁, hr₀]
    linarith
  · rw [hm, hr₁, hr₀]
    linarith
  · rw [hm, hr₁, hr₀]
    linarith
  · rw [hm, hr₁, hr₀]
    linarith
  · -- smoothness: near every point the rounding may be taken constant
    rw [contDiff_iff_contDiffAt]
    intro x
    set k : ℤ := round (x - m) with hk
    have hsm : ContDiffAt ℝ ∞ (fun x' : ℝ => m + g (x' - m - k)) x :=
      (contDiff_const.add (hgsm.comp ((contDiff_id.sub contDiff_const).sub
        contDiff_const))).contDiffAt
    refine hsm.congr_of_eventuallyEq ?_
    have hd : 0 < (1 / 2 - r₁) / 2 := by linarith
    filter_upwards [Metric.ball_mem_nhds x hd] with x' hx'
    rw [Metric.mem_ball, Real.dist_eq] at hx'
    show m + g (x' - m - round (x' - m)) = m + g (x' - m - k)
    by_cases hkk : round (x' - m) = k
    · rw [hkk]
    · -- both points are off the support of the fold
      have h1 : |x - m - k| ≤ 1 / 2 := abs_sub_round (x - m)
      have h2 : |x' - m - round (x' - m)| ≤ 1 / 2 := abs_sub_round (x' - m)
      have h3 : (1 : ℝ) ≤ |((round (x' - m) : ℤ) : ℝ) - (k : ℝ)| := by
        have h4 : (1 : ℤ) ≤ |round (x' - m) - k| := Int.one_le_abs (sub_ne_zero.2 hkk)
        have h5 : ((1 : ℤ) : ℝ) ≤ ((|round (x' - m) - k| : ℤ) : ℝ) := Int.cast_le.2 h4
        rwa [Int.cast_one, Int.cast_abs, Int.cast_sub] at h5
      have e1 : (x' - m - k) = (x' - m - round (x' - m)) + ((round (x' - m) : ℝ) - k) := by
        ring
      have e2 : (x' - m - k) = (x - m - k) + (x' - x) := by ring
      have h6 : 1 / 2 ≤ |x' - m - k| := by
        have := abs_sub_abs_le_abs_sub ((round (x' - m) : ℝ) - k)
          (-(x' - m - round (x' - m)))
        rw [abs_neg, sub_neg_eq_add, add_comm, ← e1] at this
        linarith
      have h7 : |x' - m - k| ≤ 1 / 2 + |x' - x| := by
        rw [e2]
        exact (abs_add_le _ _).trans (by linarith)
      have h8 : r₁ ≤ |x' - m - round (x' - m)| := by
        have := abs_sub_abs_le_abs_sub ((round (x' - m) : ℝ) - k) (x' - m - k)
        have e3 : ((round (x' - m) : ℝ) - k) - (x' - m - k) = -(x' - m - round (x' - m)) := by
          ring
        rw [e3, abs_neg] at this
        linarith
      rw [hg0 _ h8, hg0 _ (by linarith)]
  · change m + g (x + 1 - m - round (x + 1 - m)) = m + g (x - m - round (x - m))
    have e : x + 1 - m = x - m + 1 := by ring
    rw [e, round_add_one]
    push_cast
    congr 2
    ring
  · have h1 := abs_le.1 (hgle (x - m - round (x - m)))
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · have h1 : |x - m| ≤ r₀ := by
      rw [abs_le, hr₀, hm]
      constructor <;> linarith [hx.1, hx.2]
    have h2 : round (x - m) = 0 := by
      rw [round_eq_zero_iff]
      have := abs_le.1 h1
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    change m + g (x - m - round (x - m)) = x
    rw [h2, Int.cast_zero, sub_zero, hgid _ h1]
    ring

end SmoothReparam
