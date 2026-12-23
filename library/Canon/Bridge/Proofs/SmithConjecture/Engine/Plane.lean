/-
Chords from the base of an equilateral triangle, in coordinates.
-/
import Canon.Bridge.Proofs.SmithConjecture.Engine.Chord

/-!
# Chords from the base of a triangle

A triangle is read from one of its sides, the base `[0, 1]`: a point has an abscissa `u` and a
level `y`, its distance from the base in units of the height. A chord from the place `t` of the
base to a point `(u, y)` of one of the two other sides runs at the level `Y` over the abscissa
`t + slope t u y * Y`. The far ends are ordered by their height, from the left end of the base
over the apex to the right end, and two chords meet exactly when their two orders disagree.

## Main definitions

* `SmithConjecture.Engine.IsSidePoint`, `SmithConjecture.Engine.height`: the far ends and their
  order.
* `SmithConjecture.Engine.slope`: the slope of a chord.
* `SmithConjecture.Engine.planeDist`: the distance in these coordinates.

## Main results

* `SmithConjecture.Engine.slope_lt_slope_iff`: at one place the slope follows the height.
* `SmithConjecture.Engine.line_lt_line`, `SmithConjecture.Engine.exists_meet`: when chords meet.
* `SmithConjecture.Engine.le_corner_saving`: what turning at a meeting point costs.
-/

noncomputable section

namespace SmithConjecture.Engine

/-- A point of one of the two sides over the base, at a level strictly between base and apex. -/
structure IsSidePoint (u y : ℝ) : Prop where
  pos : 0 < y
  lt_one : y < 1
  side : u = y / 2 ∨ u = 1 - y / 2

/-- The place of a side point along the path from the left end over the apex to the right end. -/
def height (u y : ℝ) : ℝ := if u = y / 2 then y else 2 - y

/-- The slope, as abscissa over level, of the chord from the place `t` of the base. -/
def slope (t u y : ℝ) : ℝ := (u - t) / y

variable {u y u' y' t t' Y : ℝ}

/-- A left point has height below one. -/
theorem height_left (h : u = y / 2) : height u y = y := if_pos h

/-- A right point has height above one. -/
theorem height_right (hy : y < 1) (h : u = 1 - y / 2) : height u y = 2 - y :=
  if_neg fun e => by linarith

/-- The height determines the point. -/
theorem eq_of_height_eq (hz : IsSidePoint u y) (hw : IsSidePoint u' y')
    (h : height u y = height u' y') : u = u' ∧ y = y' := by
  rcases hz.side with hl | hl <;> rcases hw.side with hl' | hl' <;>
    simp only [height_left, height_right hz.lt_one, height_right hw.lt_one, hl, hl'] at h <;>
    constructor <;> linarith [hz.lt_one, hw.lt_one]

/-- On the left side the slope is below `1/2 - t`, on the right side above. -/
theorem slope_left_lt (ht : 0 < t) (hz : IsSidePoint u y) (h : u = y / 2) :
    slope t u y < 1 / 2 - t := by
  rw [slope, div_lt_iff₀ hz.pos, h]
  nlinarith [hz.lt_one]

/-- On the right side the slope is above `1/2 - t`. -/
theorem lt_slope_right (ht : t < 1) (hz : IsSidePoint u y) (h : u = 1 - y / 2) :
    1 / 2 - t < slope t u y := by
  rw [slope, lt_div_iff₀ hz.pos, h]
  nlinarith [hz.lt_one]

/-- Seen from one place, the slope grows with the height. -/
theorem slope_lt_slope_of_height_lt (ht : 0 < t) (ht' : t < 1) (hz : IsSidePoint u y)
    (hw : IsSidePoint u' y') (h : height u y < height u' y') : slope t u y < slope t u' y' := by
  rcases hz.side with hl | hl <;> rcases hw.side with hl' | hl'
  · rw [height_left hl, height_left hl'] at h
    rw [slope, slope, div_lt_div_iff₀ hz.pos hw.pos, hl, hl']
    nlinarith
  · exact (slope_left_lt ht hz hl).trans (lt_slope_right ht' hw hl')
  · rw [height_right hz.lt_one hl, height_left hl'] at h
    linarith [hz.lt_one, hw.lt_one]
  · rw [height_right hz.lt_one hl, height_right hw.lt_one hl'] at h
    rw [slope, slope, div_lt_div_iff₀ hz.pos hw.pos, hl, hl']
    nlinarith

/-- Seen from one place, slope and height order the far ends alike. -/
theorem slope_lt_slope_iff (ht : 0 < t) (ht' : t < 1) (hz : IsSidePoint u y)
    (hw : IsSidePoint u' y') : slope t u y < slope t u' y' ↔ height u y < height u' y' := by
  refine ⟨fun h => ?_, slope_lt_slope_of_height_lt ht ht' hz hw⟩
  rcases lt_trichotomy (height u y) (height u' y') with hh | hh | hh
  · exact hh
  · obtain ⟨rfl, rfl⟩ := eq_of_height_eq hz hw hh
    exact absurd h (lt_irrefl _)
  · exact absurd h (slope_lt_slope_of_height_lt ht ht' hw hz hh).not_gt

/-- Seen from one place, slope and height agree on weak inequalities. -/
theorem slope_le_slope_iff (ht : 0 < t) (ht' : t < 1) (hz : IsSidePoint u y)
    (hw : IsSidePoint u' y') : slope t u y ≤ slope t u' y' ↔ height u y ≤ height u' y' := by
  rw [← not_lt, ← not_lt, slope_lt_slope_iff ht ht' hw hz]

/-- Seen from one place, the slope determines the far end. -/
theorem eq_of_slope_eq (ht : 0 < t) (ht' : t < 1) (hz : IsSidePoint u y)
    (hw : IsSidePoint u' y') (h : slope t u y = slope t u' y') : u = u' ∧ y = y' :=
  eq_of_height_eq hz hw <| le_antisymm ((slope_le_slope_iff ht ht' hz hw).1 h.le)
    ((slope_le_slope_iff ht ht' hw hz).1 h.ge)

/-- A chord stays between the two sides. -/
theorem line_mem_between (ht : 0 < t) (ht' : t < 1) (hz : IsSidePoint u y) (hY : 0 ≤ Y)
    (hYy : Y ≤ y) : Y / 2 ≤ t + slope t u y * Y ∧ t + slope t u y * Y ≤ 1 - Y / 2 := by
  have e : slope t u y * y = u - t := div_mul_cancel₀ _ hz.pos.ne'
  have h1 : y / 2 ≤ u ∧ u ≤ 1 - y / 2 := by
    rcases hz.side with h | h <;> constructor <;> linarith [hz.lt_one]
  constructor
  · refine le_of_mul_le_mul_right ?_ hz.pos
    nlinarith [mul_nonneg (sub_nonneg.2 hYy) ht.le, mul_nonneg hY (sub_nonneg.2 h1.1)]
  · refine le_of_mul_le_mul_right ?_ hz.pos
    nlinarith [mul_nonneg (sub_nonneg.2 hYy) (sub_nonneg.2 ht'.le),
      mul_nonneg hY (sub_nonneg.2 h1.2)]

/-- A chord is strictly inside below its far end. -/
theorem line_mem_inside (ht : 0 < t) (ht' : t < 1) (hz : IsSidePoint u y) (hY : 0 ≤ Y)
    (hYy : Y < y) : Y / 2 < t + slope t u y * Y ∧ t + slope t u y * Y < 1 - Y / 2 := by
  have e : slope t u y * y = u - t := div_mul_cancel₀ _ hz.pos.ne'
  have h1 : y / 2 ≤ u ∧ u ≤ 1 - y / 2 := by
    rcases hz.side with h | h <;> constructor <;> linarith [hz.lt_one]
  constructor
  · refine lt_of_mul_lt_mul_right ?_ hz.pos.le
    nlinarith [mul_pos (sub_pos.2 hYy) ht, mul_nonneg hY (sub_nonneg.2 h1.1)]
  · refine lt_of_mul_lt_mul_right ?_ hz.pos.le
    nlinarith [mul_pos (sub_pos.2 hYy) (sub_pos.2 ht'),
      mul_nonneg hY (sub_nonneg.2 h1.2)]

/-- At a far end the chord is at its far end. -/
theorem line_at_end (hz : IsSidePoint u y) : t + slope t u y * y = u := by
  rw [slope, div_mul_cancel₀ _ hz.pos.ne']
  ring

/-- Two chords whose orders agree do not meet. -/
theorem line_lt_line (ht : 0 < t) (ht₁ : t' < 1) (htt : t < t') (hz : IsSidePoint u y)
    (hw : IsSidePoint u' y') (hh : height u y ≤ height u' y') (hY : 0 ≤ Y) (hYy : Y < y)
    (hYy' : Y < y') : t + slope t u y * Y < t' + slope t' u' y' * Y := by
  -- the difference of the two lines is affine, positive at the base and not negative at the top
  suffices h : ∃ Y₀, Y < Y₀ ∧ t + slope t u y * Y₀ ≤ t' + slope t' u' y' * Y₀ by
    obtain ⟨Y₀, hlt, hle⟩ := h
    have hY₀ : 0 < Y₀ := hY.trans_lt hlt
    refine lt_of_mul_lt_mul_right ?_ hY₀.le
    nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 htt), mul_nonneg hY (sub_nonneg.2 hle)]
  refine ⟨min y y', lt_min hYy hYy', ?_⟩
  rcases hz.side with hl | hl <;> rcases hw.side with hl' | hl'
  · rw [height_left hl, height_left hl'] at hh
    rw [min_eq_left hh, line_at_end hz, hl]
    exact (line_mem_between (ht.trans htt) ht₁ hw hz.pos.le hh).1
  · rcases le_total y y' with hle | hle
    · rw [min_eq_left hle, line_at_end hz, hl]
      exact (line_mem_between (ht.trans htt) ht₁ hw hz.pos.le hle).1
    · rw [min_eq_right hle, line_at_end hw, hl']
      exact (line_mem_between ht (htt.trans ht₁) hz hw.pos.le hle).2
  · rw [height_right hz.lt_one hl, height_left hl'] at hh
    linarith [hz.lt_one, hw.lt_one]
  · rw [height_right hz.lt_one hl, height_right hw.lt_one hl'] at hh
    have hle : y' ≤ y := by linarith
    rw [min_eq_right hle, line_at_end hw, hl']
    exact (line_mem_between ht (htt.trans ht₁) hz hw.pos.le hle).2

/-- Two chords whose orders disagree meet strictly inside both. -/
theorem exists_meet (ht : 0 < t) (ht₁ : t' < 1) (htt : t < t') (hz : IsSidePoint u y)
    (hw : IsSidePoint u' y') (hh : height u' y' < height u y) :
    ∃ Y, 0 < Y ∧ Y < y ∧ Y < y' ∧ t + slope t u y * Y = t' + slope t' u' y' * Y := by
  set q := slope t u y
  set q' := slope t' u' y'
  suffices h : ∃ Y₀, 0 < Y₀ ∧ Y₀ ≤ y ∧ Y₀ ≤ y' ∧ t' + q' * Y₀ < t + q * Y₀ by
    obtain ⟨Y₀, h0, h1, h2, hlt⟩ := h
    have hq : 0 < q - q' := by
      by_contra hle
      rw [not_lt] at hle
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hle h0.le]
    have hYlt : (t' - t) / (q - q') < Y₀ := by
      rw [div_lt_iff₀ hq]
      linarith
    refine ⟨(t' - t) / (q - q'), div_pos (sub_pos.2 htt) hq, hYlt.trans_le h1,
      hYlt.trans_le h2, ?_⟩
    field_simp
    ring
  refine ⟨min y y', lt_min hz.pos hw.pos, min_le_left _ _, min_le_right _ _, ?_⟩
  rcases hz.side with hl | hl <;> rcases hw.side with hl' | hl'
  · rw [height_left hl, height_left hl'] at hh
    rw [min_eq_right hh.le, show t' + q' * y' = u' from line_at_end hw, hl']
    exact (line_mem_inside ht (htt.trans ht₁) hz hw.pos.le hh).1
  · rw [height_left hl, height_right hw.lt_one hl'] at hh
    linarith [hz.lt_one, hw.lt_one]
  · rcases lt_trichotomy y y' with hlt | heq | hlt
    · rw [min_eq_left hlt.le, show t + q * y = u from line_at_end hz, hl]
      exact (line_mem_inside (ht.trans htt) ht₁ hw hz.pos.le hlt).2
    · subst heq
      rw [min_self, show t + q * y = u from line_at_end hz,
        show t' + q' * y = u' from line_at_end hw, hl, hl']
      linarith [hz.lt_one]
    · rw [min_eq_right hlt.le, show t' + q' * y' = u' from line_at_end hw, hl']
      exact (line_mem_inside ht (htt.trans ht₁) hz hw.pos.le hlt).1
  · rw [height_right hz.lt_one hl, height_right hw.lt_one hl'] at hh
    have hlt : y < y' := by linarith
    rw [min_eq_left hlt.le, show t + q * y = u from line_at_end hz, hl]
    exact (line_mem_inside (ht.trans htt) ht₁ hw hz.pos.le hlt).2

/-- The distance of two points given by abscissa and level. -/
def planeDist (p q : ℝ × ℝ) : ℝ := √((q.1 - p.1) ^ 2 + 3 / 4 * (q.2 - p.2) ^ 2)

/-- The distance along a line of slope `a` is the change of the level times its speed. -/
theorem planeDist_line (a b Y Z : ℝ) :
    planeDist (b + a * Y, Y) (b + a * Z, Z) = |Z - Y| * √(a ^ 2 + 3 / 4) := by
  rw [planeDist, show (b + a * Z - (b + a * Y)) ^ 2 + 3 / 4 * (Z - Y) ^ 2 =
    (Z - Y) ^ 2 * (a ^ 2 + 3 / 4) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- The cosine of the angle between directions of two slopes. -/
def cosineBetween (a b : ℝ) : ℝ :=
  (a * b + 3 / 4) / (√(a ^ 2 + 3 / 4) * √(b ^ 2 + 3 / 4))

/-- Two different slopes make an angle. -/
theorem abs_cosineBetween_lt_one {a b : ℝ} (h : a ≠ b) : |cosineBetween a b| < 1 := by
  have hpos : 0 < √(a ^ 2 + 3 / 4) * √(b ^ 2 + 3 / 4) := by positivity
  rw [cosineBetween, abs_div, abs_of_pos hpos, div_lt_one hpos,
    ← Real.sqrt_mul (by positivity), Real.lt_sqrt (abs_nonneg _), sq_abs]
  nlinarith [mul_self_pos.2 (sub_ne_zero.2 h)]

/-- A path that follows one chord to a meeting point at the level `Y` and leaves along the other
is longer than the segment between its ends by a share of the shorter piece, for all choices of
the two ends. -/
theorem le_corner_saving {a b c d : ℝ} {Y₁ Y₂ : ℝ} (hmeet : c + a * Y = d + b * Y) :
    min (|Y₁ - Y| * √(a ^ 2 + 3 / 4)) (|Y₂ - Y| * √(b ^ 2 + 3 / 4)) *
        (1 - |cosineBetween a b|) / 2 ≤
      planeDist (c + a * Y₁, Y₁) (c + a * Y, Y) + planeDist (c + a * Y, Y) (d + b * Y₂, Y₂) -
        planeDist (c + a * Y₁, Y₁) (d + b * Y₂, Y₂) := by
  have hB : planeDist (c + a * Y, Y) (d + b * Y₂, Y₂) = |Y₂ - Y| * √(b ^ 2 + 3 / 4) := by
    rw [hmeet]
    exact planeDist_line _ _ _ _
  rw [planeDist_line, hB, abs_sub_comm Y Y₁]
  set m := √(a ^ 2 + 3 / 4) with hm
  set n := √(b ^ 2 + 3 / 4) with hn
  have hm0 : 0 < m := by positivity
  have hn0 : 0 < n := by positivity
  set κ := cosineBetween a b
  have hκ : a * b + 3 / 4 = κ * (m * n) := by
    simp only [κ, cosineBetween, ← hm, ← hn]
    field_simp
  refine le_sum_sub_of_sq_le (by positivity) (by positivity) (Real.sqrt_nonneg _) ?_ ?_
  · by_cases h : a = b
    · subst h
      simp only [κ, cosineBetween, Real.mul_self_sqrt (show (0 : ℝ) ≤ a ^ 2 + 3 / 4 by positivity),
        ← sq, div_self (show a ^ 2 + 3 / 4 ≠ 0 by positivity), abs_one, le_refl]
    · exact (abs_cosineBetween_lt_one h).le
  rw [planeDist, Real.sq_sqrt (by positivity)]
  have e : d + b * Y₂ - (c + a * Y₁) = b * (Y₂ - Y) - a * (Y₁ - Y) := by linarith
  rw [e, mul_pow, mul_pow, sq_abs, sq_abs, hm, hn, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), ← hm, ← hn]
  have key : -((Y₁ - Y) * (Y₂ - Y)) * (a * b + 3 / 4) ≤
      |Y₁ - Y| * |Y₂ - Y| * (|κ| * (m * n)) := by
    calc -((Y₁ - Y) * (Y₂ - Y)) * (a * b + 3 / 4)
        ≤ |-((Y₁ - Y) * (Y₂ - Y)) * (a * b + 3 / 4)| := le_abs_self _
      _ = |Y₁ - Y| * |Y₂ - Y| * (|κ| * (m * n)) := by
        rw [abs_mul, abs_neg, abs_mul, hκ, abs_mul, abs_of_pos (mul_pos hm0 hn0)]
  nlinarith

end SmithConjecture.Engine
