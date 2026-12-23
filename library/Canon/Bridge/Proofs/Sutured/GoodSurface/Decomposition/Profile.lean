/-
Pushing points of the line along the slope of a function.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Profiles and their pushes

A profile is a differentiable function of the line with Lipschitz slope supported in `[-1, 1]`.
Pushing `u` to `u + δ τ α'(u)` is, for small `δ`, a homeomorphism of the line at every time
`τ ∈ [0, 1]`, and pulled back along it the profile falls with `τ`.  The ends of the bands about
corner curves lean in this way.

## Main definitions

* `Sutured.GoodSurface.Profile`, `Sutured.GoodSurface.Profile.shift`,
  `Sutured.GoodSurface.Profile.back`

## Main results

* `Sutured.GoodSurface.Profile.level_back_antitone`, `Sutured.GoodSurface.Profile.level_back_lt`
* `Sutured.GoodSurface.Profile.continuous_back`
-/

open Set Function

noncomputable section

namespace Sutured.GoodSurface

/-- A function of the line with Lipschitz slope supported in `[-1, 1]` and a small push. -/
structure Profile where
  /-- The function. -/
  level : ℝ → ℝ
  /-- Its slope. -/
  slope : ℝ → ℝ
  /-- A Lipschitz bound for the slope. -/
  bend : ℝ
  /-- The length of the push. -/
  push : ℝ
  hasDerivAt : ∀ u, HasDerivAt level (slope u) u
  lipschitz : ∀ u v, |slope u - slope v| ≤ bend * |u - v|
  slope_eq_zero : ∀ u, 1 ≤ |u| → slope u = 0
  push_pos : 0 < push
  push_mul_bend_le : push * bend ≤ 1 / 8

namespace Profile

variable (a : Profile)

theorem bend_nonneg : 0 ≤ a.bend := by
  have h := (abs_nonneg _).trans (a.lipschitz 0 1)
  simpa using h

theorem continuous_slope : Continuous a.slope :=
  (LipschitzWith.of_dist_le' fun u v => by simpa [Real.dist_eq] using a.lipschitz u v).continuous

theorem continuous_level : Continuous a.level :=
  continuous_iff_continuousAt.2 fun u => (a.hasDerivAt u).continuousAt

/-- The slope is bounded by twice its Lipschitz bound. -/
theorem abs_slope_le (u : ℝ) : |a.slope u| ≤ 2 * a.bend := by
  rcases le_or_gt 1 |u| with h | h
  · rw [a.slope_eq_zero u h, abs_zero]
    exact mul_nonneg zero_le_two a.bend_nonneg
  · have h₁ := a.lipschitz u 1
    rw [a.slope_eq_zero 1 (by simp), sub_zero] at h₁
    have h₂ : |u - 1| ≤ 2 := abs_le.2 ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩
    calc |a.slope u| ≤ a.bend * |u - 1| := h₁
      _ ≤ a.bend * 2 := mul_le_mul_of_nonneg_left h₂ a.bend_nonneg
      _ = 2 * a.bend := mul_comm _ _

/-- The first order expansion of the profile. -/
theorem abs_level_sub_le (u v : ℝ) :
    |a.level v - a.level u - a.slope u * (v - u)| ≤ a.bend * (v - u) ^ 2 := by
  rcases lt_trichotomy u v with h | rfl | h
  · obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope a.level a.slope h
      a.continuous_level.continuousOn fun x _ => a.hasDerivAt x
    have he : a.level v - a.level u = a.slope c * (v - u) := by
      rw [hd, div_mul_cancel₀ _ (sub_ne_zero.2 h.ne')]
    rw [he, ← sub_mul, abs_mul]
    refine (mul_le_mul_of_nonneg_right (a.lipschitz c u) (abs_nonneg _)).trans ?_
    rw [mul_assoc, sq, abs_of_pos (sub_pos.2 h), abs_of_pos (sub_pos.2 hc.1)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith [hc.2]) (by linarith)) a.bend_nonneg
  · simp
  · obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope a.level a.slope h
      a.continuous_level.continuousOn fun x _ => a.hasDerivAt x
    have he : a.level v - a.level u = a.slope c * (v - u) := by
      rw [hd, div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.2 h.ne')]
      ring
    rw [he, ← sub_mul, abs_mul]
    refine (mul_le_mul_of_nonneg_right (a.lipschitz c u) (abs_nonneg _)).trans ?_
    rw [mul_assoc, show (v - u) ^ 2 = (u - v) * (u - v) by ring, abs_of_neg (sub_neg.2 h),
      abs_of_neg (sub_neg.2 hc.2), neg_sub, neg_sub]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith [hc.1]) (by linarith)) a.bend_nonneg

/-- The push at time `τ`. -/
def shift (u τ : ℝ) : ℝ :=
  u + a.push * τ * a.slope u

@[simp]
theorem shift_zero (u : ℝ) : a.shift u 0 = u := by
  simp [shift]

theorem shift_of_one_le {u : ℝ} (h : 1 ≤ |u|) (τ : ℝ) : a.shift u τ = u := by
  simp [shift, a.slope_eq_zero u h]

theorem continuous_shift : Continuous fun p : ℝ × ℝ => a.shift p.1 p.2 := by
  have := a.continuous_slope
  unfold shift
  fun_prop

theorem abs_push_slope_sub_le {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (u v : ℝ) :
    |a.push * τ * (a.slope v - a.slope u)| ≤ |v - u| / 8 := by
  rw [abs_mul, abs_of_nonneg (mul_nonneg a.push_pos.le hτ.1)]
  calc a.push * τ * |a.slope v - a.slope u| ≤ a.push * 1 * (a.bend * |v - u|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hτ.2 a.push_pos.le) (a.lipschitz v u) (abs_nonneg _)
          (by simpa using a.push_pos.le)
    _ = a.push * a.bend * |v - u| := by ring
    _ ≤ 1 / 8 * |v - u| := mul_le_mul_of_nonneg_right a.push_mul_bend_le (abs_nonneg _)
    _ = |v - u| / 8 := by ring

theorem strictMono_shift {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : StrictMono fun u => a.shift u τ := by
  intro u v h
  have h₁ := (abs_le.1 (a.abs_push_slope_sub_le hτ u v)).1
  rw [abs_of_pos (sub_pos.2 h)] at h₁
  show u + a.push * τ * a.slope u < v + a.push * τ * a.slope v
  nlinarith

theorem surjective_shift (τ : ℝ) : Surjective fun u => a.shift u τ := fun x => by
  have h : (1 : ℝ) ≤ |x| + 1 := le_add_of_nonneg_left (abs_nonneg x)
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc (show -(|x| + 1) ≤ |x| + 1 by linarith)
    (a.continuous_shift.comp (continuous_id.prodMk continuous_const)).continuousOn
    (show x ∈ Icc (a.shift (-(|x| + 1)) τ) (a.shift (|x| + 1) τ) by
      rw [a.shift_of_one_le (by rwa [abs_neg, abs_of_pos (by linarith)]),
        a.shift_of_one_le (by rwa [abs_of_pos (by linarith)])]
      exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩)
  exact ⟨u, hu⟩

/-- The point that is at `x` at time `τ`, the time cut off to `[0, 1]`. -/
def back (x τ : ℝ) : ℝ :=
  (a.surjective_shift (max 0 (min 1 τ)) x).choose

theorem shift_back {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (x : ℝ) : a.shift (a.back x τ) τ = x := by
  have h := (a.surjective_shift (max 0 (min 1 τ)) x).choose_spec
  rwa [min_eq_right hτ.2, max_eq_right hτ.1, show (a.surjective_shift _ x).choose = a.back x τ
    by simp [back, min_eq_right hτ.2, max_eq_right hτ.1]] at h

theorem back_shift {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (u : ℝ) : a.back (a.shift u τ) τ = u :=
  (a.strictMono_shift hτ).injective (a.shift_back hτ _)

@[simp]
theorem back_zero (x : ℝ) : a.back x 0 = x := by
  simpa using a.shift_back ⟨le_rfl, zero_le_one⟩ x

theorem back_of_one_le {x τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (h : 1 ≤ |x|) : a.back x τ = x := by
  simpa [a.shift_of_one_le h] using a.back_shift hτ x

/-- The pulled back point moves against the slope. -/
theorem abs_back_sub_le {τ σ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hσ : σ ∈ Icc (0 : ℝ) 1) (x y : ℝ) :
    |a.back x σ - a.back y τ| ≤
      2 * |x - y| + 2 * (a.push * |σ - τ| * |a.slope (a.back y τ)|) := by
  have hs := a.shift_back hσ x
  have ht := a.shift_back hτ y
  set v := a.back x σ
  set u := a.back y τ
  have h₁ := a.abs_push_slope_sub_le hσ u v
  simp only [shift] at hs ht
  have he : v - u = x - y + -(a.push * (σ - τ) * a.slope u) +
      -(a.push * σ * (a.slope v - a.slope u)) := by linarith
  have h₂ : |v - u| ≤ |x - y| + a.push * |σ - τ| * |a.slope u| + |v - u| / 8 := by
    conv_lhs => rw [he]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_pos a.push_pos]
    linarith
  linarith [abs_nonneg (v - u)]

theorem continuous_back : ContinuousOn (fun p : ℝ × ℝ => a.back p.1 p.2) (univ ×ˢ Icc 0 1) := by
  refine (LipschitzOnWith.of_dist_le' (K := 3) ?_).continuousOn
  intro p hp q hq
  rw [Real.dist_eq]
  refine (a.abs_back_sub_le hq.2 hp.2 p.1 q.1).trans ?_
  have h₁ : |p.1 - q.1| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have h₂ : |p.2 - q.2| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_right _ _
  have h₃ : a.push * |p.2 - q.2| * |a.slope (a.back q.1 q.2)| ≤ 1 / 4 * dist p q := by
    calc a.push * |p.2 - q.2| * |a.slope (a.back q.1 q.2)|
        ≤ a.push * |p.2 - q.2| * (2 * a.bend) :=
          mul_le_mul_of_nonneg_left (a.abs_slope_le _) (mul_nonneg a.push_pos.le (abs_nonneg _))
      _ = 2 * (a.push * a.bend) * |p.2 - q.2| := by ring
      _ ≤ 2 * (1 / 8) * dist p q := mul_le_mul (by linarith [a.push_mul_bend_le]) h₂
          (abs_nonneg _) (by norm_num)
      _ = 1 / 4 * dist p q := by ring
  linarith [dist_nonneg (x := p) (y := q)]

/-- Pulled back along the push the profile falls with the time, at a definite rate. -/
theorem level_back_le {τ σ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hσ : σ ∈ Icc (0 : ℝ) 1) (h : τ ≤ σ)
    (x : ℝ) : a.level (a.back x σ) ≤
      a.level (a.back x τ) - a.push * (σ - τ) * a.slope (a.back x τ) ^ 2 / 4 := by
  have hd := a.abs_back_sub_le hτ hσ x x
  have hs := a.shift_back hσ x
  have ht := a.shift_back hτ x
  set v := a.back x σ
  set u := a.back x τ
  set c := a.push * (σ - τ)
  have hc : 0 ≤ c := mul_nonneg a.push_pos.le (sub_nonneg.2 h)
  simp only [sub_self, abs_zero, mul_zero, zero_add, abs_of_nonneg (sub_nonneg.2 h)] at hd
  have hd' : |v - u| ≤ 2 * c * |a.slope u| := by
    calc |v - u| ≤ 2 * (a.push * (σ - τ) * |a.slope u|) := hd
      _ = 2 * c * |a.slope u| := by ring
  simp only [shift] at hs ht
  set m := a.push * σ * (a.slope v - a.slope u)
  have he : v - u = -(c * a.slope u) - m := by simp only [c, m]; linarith
  have hm : |m| ≤ |v - u| / 8 := a.abs_push_slope_sub_le hσ u v
  have hT := (abs_le.1 (a.abs_level_sub_le u v)).2
  have h₁ : a.slope u * (v - u) ≤ -(c * a.slope u ^ 2) + c * a.slope u ^ 2 / 4 := by
    have h₁' : -(a.slope u * m) ≤ c * a.slope u ^ 2 / 4 := by
      calc -(a.slope u * m) ≤ |a.slope u * m| := neg_le_abs _
        _ = |a.slope u| * |m| := abs_mul _ _
        _ ≤ |a.slope u| * (2 * c * |a.slope u| / 8) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = c * a.slope u ^ 2 / 4 := by rw [← sq_abs (a.slope u)]; ring
    rw [he]
    nlinarith
  have h₂ : a.bend * (v - u) ^ 2 ≤ c * a.slope u ^ 2 / 2 := by
    have hpush : a.bend * c ≤ 1 / 8 := by
      calc a.bend * c ≤ a.bend * a.push := by
            refine mul_le_mul_of_nonneg_left ?_ a.bend_nonneg
            exact mul_le_of_le_one_right a.push_pos.le (by linarith [hσ.2, hτ.1])
        _ ≤ 1 / 8 := by linarith [a.push_mul_bend_le]
    calc a.bend * (v - u) ^ 2 ≤ a.bend * (2 * c * |a.slope u|) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ a.bend_nonneg
          rw [← sq_abs (v - u)]
          exact pow_le_pow_left₀ (abs_nonneg _) hd' 2
      _ = 4 * (a.bend * c) * (c * a.slope u ^ 2) := by rw [mul_pow, sq_abs]; ring
      _ ≤ 4 * (1 / 8) * (c * a.slope u ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hc (sq_nonneg _))
      _ = c * a.slope u ^ 2 / 2 := by ring
  linarith

theorem level_back_antitone {τ σ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hσ : σ ∈ Icc (0 : ℝ) 1)
    (h : τ ≤ σ) (x : ℝ) : a.level (a.back x σ) ≤ a.level (a.back x τ) :=
  (a.level_back_le hτ hσ h x).trans <| sub_le_self _ <| div_nonneg
    (mul_nonneg (mul_nonneg a.push_pos.le (sub_nonneg.2 h)) (sq_nonneg _)) (by norm_num)

/-- At a transversal zero the fall is strict. -/
theorem level_back_lt {τ σ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hσ : σ ∈ Icc (0 : ℝ) 1) (h : τ < σ)
    {x : ℝ} (hne : a.slope (a.back x σ) ≠ 0) : a.level (a.back x σ) < a.level (a.back x τ) := by
  refine (a.level_back_le hτ hσ h.le x).trans_lt (sub_lt_self _ ?_)
  have hu : a.slope (a.back x τ) ≠ 0 := fun h0 => by
    have hd := a.abs_back_sub_le hτ hσ x x
    simp only [h0, sub_self, abs_zero, mul_zero, add_zero, abs_nonpos_iff, sub_eq_zero] at hd
    exact hne (by rw [hd, h0])
  exact div_pos (mul_pos (mul_pos a.push_pos (sub_pos.2 h)) (sq_pos_of_ne_zero hu)) (by norm_num)

/-- How much the profile can grow along the push. -/
theorem level_le_back_add {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    a.level x ≤ a.level (a.back x τ) + 10 * a.push * a.bend ^ 2 := by
  have hd := a.abs_back_sub_le ⟨le_rfl, zero_le_one⟩ hτ x x
  simp only [back_zero, sub_self, abs_zero, mul_zero, zero_add, sub_zero,
    abs_of_nonneg hτ.1] at hd
  have hT := (abs_le.1 (a.abs_level_sub_le x (a.back x τ))).1
  have hb := a.bend_nonneg
  have hp := a.push_pos.le
  have hd' : |a.back x τ - x| ≤ 4 * a.push * a.bend := by
    calc _ ≤ 2 * (a.push * τ * |a.slope x|) := hd
      _ ≤ 2 * (a.push * 1 * (2 * a.bend)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hτ.2 hp) (a.abs_slope_le x)
          (abs_nonneg _) (by simpa using hp)) zero_le_two
      _ = 4 * a.push * a.bend := by ring
  have h₁ : |a.slope x * (a.back x τ - x)| ≤ 2 * a.bend * (4 * a.push * a.bend) := by
    rw [abs_mul]
    exact mul_le_mul (a.abs_slope_le x) hd' (abs_nonneg _) (by linarith)
  have h₂ : a.bend * (a.back x τ - x) ^ 2 ≤ a.bend * (4 * a.push * a.bend) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ hb
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd' 2
  have h₃ : a.bend * (4 * a.push * a.bend) ^ 2 ≤ 2 * a.push * a.bend ^ 2 := by
    calc a.bend * (4 * a.push * a.bend) ^ 2
        = 16 * (a.push * a.bend) * (a.push * a.bend ^ 2) := by ring
      _ ≤ 16 * (1 / 8) * (a.push * a.bend ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith [a.push_mul_bend_le])
            (mul_nonneg hp (sq_nonneg _))
      _ = 2 * a.push * a.bend ^ 2 := by ring
  linarith [(abs_le.1 h₁).1]

end Profile

end Sutured.GoodSurface
