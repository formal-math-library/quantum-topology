/-
The ribbons of the drawing of the sphere with two bulk insertions.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.Profile
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.Shapes

/-!
# The ribbons of the drawing of the two-point sphere

The drawing is read over the levels `y` of the plane: the south pole lies at `-1`, the north pole
at `1`, both at the place `0`.  Below the poles the four columns stand vertically, those of one
pole next to each other; at the very bottom the two upper ones are brought together and so are
the two lower ones.  At each pole the middle ribbon rises between the two columns from the pair to
the field, while the other ribbon of the pair crosses the lower column to the right; above, the
ribbons meet at two nested edges.

## Main results

* `DefectTQFT.FRS.SphereSketch.columnPlace_of_mem`: over its segment a column is a segment sheared.
* `DefectTQFT.FRS.SphereSketch.lift_of_clear`: the lift of the middle slice on the columns.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

/-- The level of a pole. -/
def poleLevel (b : Bool) : ℝ :=
  if b then 1 else -1

/-- The point of the segment of a pole on a level. -/
def segment (b : Bool) (Z : ℝ) : ℝ :=
  (Z - poleLevel b) / scale

theorem contDiff_segment (b : Bool) : ContDiff ℝ ∞ (segment b) :=
  (contDiff_id.sub contDiff_const).div_const _

theorem segment_le_iff {b : Bool} {Z g : ℝ} : segment b Z ≤ g ↔ Z ≤ poleLevel b + scale * g := by
  rw [segment, div_le_iff₀ scale_pos]
  constructor <;> intro h <;> linarith

theorem le_segment_iff {b : Bool} {Z g : ℝ} : g ≤ segment b Z ↔ poleLevel b + scale * g ≤ Z := by
  rw [segment, le_div_iff₀ scale_pos]
  constructor <;> intro h <;> linarith

/-- `0` far below the segment, `1` on it. -/
def rise (g : ℝ) : ℝ :=
  smoothStep (-1) (-(1 / 2)) g

theorem rise_mem (g : ℝ) : rise g ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem rise_of_le {g : ℝ} (h : g ≤ -1) : rise g = 0 :=
  smoothStep_of_le (by norm_num) h

theorem rise_of_ge {g : ℝ} (h : -(1 / 2) ≤ g) : rise g = 1 :=
  smoothStep_of_ge (by norm_num) h

theorem contDiff_rise : ContDiff ℝ ∞ rise :=
  contDiff_smoothStep _ _

/-- The side of a column. -/
def side (above : Bool) : ℝ :=
  if above then 1 else -1

/-- The height of a column: `2` far below the segment, then the profile. -/
def level (above : Bool) (g : ℝ) : ℝ :=
  side above * ((1 - rise g) * 2 + rise g * height g)

theorem contDiff_level (above : Bool) : ContDiff ℝ ∞ (level above) :=
  contDiff_const.mul (((contDiff_const.sub contDiff_rise).mul contDiff_const).add
    (contDiff_rise.mul contDiff_height))

theorem level_of_ge (above : Bool) {g : ℝ} (h : -(1 / 2) ≤ g) :
    level above g = side above * height g := by
  rw [level, rise_of_ge h]
  ring

theorem level_of_le (above : Bool) {g : ℝ} (h : g ≤ -1) : level above g = side above * 2 := by
  rw [level, rise_of_le h]
  ring

/-- The place of the upper column of a pole where it stands vertically. -/
def stand (b : Bool) : ℝ :=
  if b then -8 else -5

/-- The places of the columns at the very bottom. -/
def bottomPlace (b above : Bool) : ℝ :=
  if above then (if b then -8 else -7) else (if b then -6 else -5 + 2 * scale)

/-- The switch from the places at the bottom to those under the poles. -/
def sorted (Z : ℝ) : ℝ :=
  smoothStep (-(13 / 5)) (-(12 / 5)) Z

theorem sorted_of_le {Z : ℝ} (h : Z ≤ -(13 / 5)) : sorted Z = 0 :=
  smoothStep_of_le (by norm_num) h

theorem sorted_of_ge {Z : ℝ} (h : -(12 / 5) ≤ Z) : sorted Z = 1 :=
  smoothStep_of_ge (by norm_num) h

/-- The place of a column over its point `g`, above the bottom. -/
def standPlace (b above : Bool) (g : ℝ) : ℝ :=
  (1 - rise g) * (stand b + if above then 0 else 2 * scale) +
    rise g * ((if above then scale * g else 3 * scale * g) + shear (side above * height g))

theorem contDiff_standPlace (b above : Bool) : ContDiff ℝ ∞ (standPlace b above) := by
  refine ((contDiff_const.sub contDiff_rise).mul contDiff_const).add
    (contDiff_rise.mul (ContDiff.add ?_ (contDiff_shear.comp
      (contDiff_const.mul contDiff_height))))
  cases above
  · exact contDiff_const.mul contDiff_id
  · exact contDiff_const.mul contDiff_id

/-- The place of a column on a level. -/
def columnPlace (b above : Bool) (Z : ℝ) : ℝ :=
  (1 - sorted Z) * bottomPlace b above + sorted Z * standPlace b above (segment b Z)

theorem contDiff_columnPlace (b above : Bool) : ContDiff ℝ ∞ (columnPlace b above) :=
  ((contDiff_const.sub (contDiff_smoothStep _ _)).mul contDiff_const).add
    ((contDiff_smoothStep _ _).mul ((contDiff_standPlace b above).comp (contDiff_segment b)))

theorem columnPlace_of_le (b above : Bool) {Z : ℝ} (h : Z ≤ -(13 / 5)) :
    columnPlace b above Z = bottomPlace b above := by
  rw [columnPlace, sorted_of_le h]
  ring

theorem standPlace_of_le (b above : Bool) {g : ℝ} (h : g ≤ -1) :
    standPlace b above g = stand b + if above then 0 else 2 * scale := by
  rw [standPlace, rise_of_le h]
  ring

theorem standPlace_of_ge (b above : Bool) {g : ℝ} (h : -(1 / 2) ≤ g) :
    standPlace b above g =
      (if above then scale * g else 3 * scale * g) + shear (side above * height g) := by
  rw [standPlace, rise_of_ge h]
  ring

theorem columnPlace_of_ge (b above : Bool) {Z : ℝ} (h : -(12 / 5) ≤ Z) :
    columnPlace b above Z = standPlace b above (segment b Z) := by
  rw [columnPlace, sorted_of_ge h]
  ring

/-- **Over its segment a column is a segment sheared.** -/
theorem columnPlace_of_mem (b above : Bool) {g : ℝ} (h : -(1 / 2) ≤ g) :
    columnPlace b above (poleLevel b + scale * g) =
      (if above then scale * g else 3 * scale * g) + shear (side above * height g) := by
  have hs : segment b (poleLevel b + scale * g) = g := by
    rw [segment, add_sub_cancel_left, mul_div_cancel_left₀ _ scale_pos.ne']
  rw [columnPlace_of_ge, hs, standPlace_of_ge b above h]
  have := scale_pos
  cases b <;> simp only [poleLevel, scale, Bool.false_eq_true, if_false, if_true] <;> linarith

theorem standPlace_sub (b : Bool) (g : ℝ) :
    standPlace b false g - standPlace b true g = 2 * scale * gap g := by
  rcases le_or_gt g (-(1 / 2)) with h | h
  · have hg := slot_shear_sub g
    have h1 := gap_of_le (show g ≤ 1 / 2 by linarith)
    simp only [standPlace, side, Bool.false_eq_true, if_false, if_true, neg_one_mul, one_mul]
    rw [h1] at hg ⊢
    linear_combination rise g * hg
  · have hg := slot_shear_sub g
    rw [standPlace_of_ge b _ h.le, standPlace_of_ge b _ h.le]
    simp only [side, Bool.false_eq_true, if_false, if_true, neg_one_mul, one_mul]
    linarith

/-- The lower column of a pole stands right of the upper one. -/
theorem columnPlace_lt (b : Bool) {Z : ℝ} (h : -(12 / 5) ≤ Z) :
    columnPlace b true Z + 2 * scale * gap (segment b Z) = columnPlace b false Z := by
  rw [columnPlace_of_ge b _ h, columnPlace_of_ge b _ h, ← standPlace_sub b]
  ring

/-- The place of the middle ribbon, which the pair lets start left of the centre. -/
def middlePlace (b : Bool) (Z : ℝ) : ℝ :=
  standPlace b true (segment b Z) + scale * gap (segment b Z) -
    scale / 4 * (1 - smoothStep (poleLevel b - 1 / 5) (poleLevel b - 1 / 10) Z)

theorem contDiff_middlePlace (b : Bool) : ContDiff ℝ ∞ (middlePlace b) :=
  (((contDiff_standPlace b true).comp (contDiff_segment b)).add
    (contDiff_const.mul (contDiff_gap.comp (contDiff_segment b)))).sub
      (contDiff_const.mul (contDiff_const.sub (contDiff_smoothStep _ _)))

/-- The place at which the second ribbon of a pair rises to its edge. -/
def legTarget (b : Bool) : ℝ :=
  if b then 1 / 2 else 2

/-- The place of the second ribbon of a pair. -/
def legPlace (b : Bool) (Z : ℝ) : ℝ :=
  stand b + 5 / 4 * scale + (legTarget b - (stand b + 5 / 4 * scale)) *
    smoothStep (poleLevel b - 9 / 20) (poleLevel b - 7 / 20) Z

theorem contDiff_legPlace (b : Bool) : ContDiff ℝ ∞ (legPlace b) :=
  contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _))

/-- The place of the ribbon which leaves a field. -/
def outPlace (b : Bool) (Z : ℝ) : ℝ :=
  2 * scale + (if b then 0 else 1 - 2 * scale) * smoothStep (-(9 / 10)) (-(4 / 5)) Z

theorem contDiff_outPlace (b : Bool) : ContDiff ℝ ∞ (outPlace b) :=
  contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _))

/-- `1` from just above the bottom rectangles on. -/
def followed (Z : ℝ) : ℝ :=
  smoothStep (-(37 / 10)) (-(17 / 5)) Z

/-- The lift of the middle slice near the columns of one pole. -/
def poleLift (b : Bool) (X Z : ℝ) : ℝ :=
  ∑ above : Bool, level above (segment b Z) *
    plateau 0 ((X - columnPlace b above Z) / (scale * gap (segment b Z)))

/-- **The lift of the middle slice**: at the bottom `2` on the left and `-2` on the right, above
the heights of the columns near them. -/
def lift (X Z : ℝ) : ℝ :=
  (1 - followed Z) * (2 - 4 * smoothStep (-(13 / 2)) (-(63 / 10)) X) +
    followed Z * (poleLift true X Z + poleLift false X Z)

theorem contDiff_poleLift (b : Bool) : ContDiff ℝ ∞ fun p : ℝ × ℝ => poleLift b p.1 p.2 := by
  refine ContDiff.sum fun above _ => ?_
  refine (((contDiff_level above).comp (contDiff_segment b)).comp contDiff_snd).mul
    ((contDiff_plateau 0).comp ((contDiff_fst.sub
      ((contDiff_columnPlace b above).comp contDiff_snd)).div
      (contDiff_const.mul ((contDiff_gap.comp (contDiff_segment b)).comp contDiff_snd))
      fun p => (mul_pos scale_pos (gap_pos _)).ne'))

theorem contDiff_lift : ContDiff ℝ ∞ fun p : ℝ × ℝ => lift p.1 p.2 :=
  ((contDiff_const.sub ((contDiff_smoothStep _ _).comp contDiff_snd)).mul
    (contDiff_const.sub (contDiff_const.mul ((contDiff_smoothStep _ _).comp contDiff_fst)))).add
    (((contDiff_smoothStep _ _).comp contDiff_snd).mul
      ((contDiff_poleLift true).add (contDiff_poleLift false)))

theorem poleLift_eq_zero {b : Bool} {X Z : ℝ}
    (h : ∀ above, 2 / 5 * (scale * gap (segment b Z)) ≤ |X - columnPlace b above Z|) :
    poleLift b X Z = 0 := by
  refine Finset.sum_eq_zero fun above _ => mul_eq_zero_of_right _ (plateau_eq_zero ?_)
  have hp := mul_pos scale_pos (gap_pos (segment b Z))
  rw [sub_zero, abs_div, abs_of_pos hp, le_div_iff₀ hp]
  exact h above

theorem poleLift_of_level {b : Bool} {X Z : ℝ} (h : 1 ≤ segment b Z) : poleLift b X Z = 0 :=
  Finset.sum_eq_zero fun above _ => mul_eq_zero_of_left (by
    rw [level_of_ge above (by linarith), height_of_ge h, mul_zero]) _

/-- On a column clear of the other one the lift of its pole is its height. -/
theorem poleLift_column (b above : Bool) {Z : ℝ}
    (h : 2 / 5 * (scale * gap (segment b Z)) ≤
      |columnPlace b above Z - columnPlace b (!above) Z|) :
    poleLift b (columnPlace b above Z) Z = level above (segment b Z) := by
  rw [poleLift, Finset.sum_eq_single above]
  · rw [sub_self, zero_div, plateau_eq_one (by norm_num), mul_one]
  · intro c _ hc
    refine mul_eq_zero_of_right _ (plateau_eq_zero ?_)
    have hp := mul_pos scale_pos (gap_pos (segment b Z))
    obtain rfl : c = !above := by revert hc; cases c <;> cases above <;> simp
    rw [sub_zero, abs_div, abs_of_pos hp, le_div_iff₀ hp]
    exact h
  · intro hn
    exact absurd (Finset.mem_univ above) hn

theorem lift_of_clear {X Z : ℝ} (h : -(17 / 5) ≤ Z) :
    lift X Z = poleLift true X Z + poleLift false X Z := by
  rw [lift, followed, smoothStep_of_ge (by norm_num) h]
  ring

end DefectTQFT.FRS.SphereSketch

end
