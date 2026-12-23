/-
The diameters of the balls at the two sheets, pushed into the drawing.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.World

/-!
# The pushed diameters of the balls of the two-point sphere

A ball fills the sphere of a side from within.  Its diameter is pushed off the centre along the
first axis and the radii between `1 / 20` and `1` run over the heights between `61 / 100` and `1`,
so that in the drawing the diameter stays where the shear is linear.  Near the sphere it slides
along with the collar.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.innerPoint`: the pushed diameter in the coordinates of the drawing.
* `DefectTQFT.FRS.SphereSketch.innerRay`, `DefectTQFT.FRS.SphereSketch.innerSquare`: the coupon on
  it, in the ball and in the drawing.

## Main results

* `DefectTQFT.FRS.SphereSketch.innerLevel_mem`, `DefectTQFT.FRS.SphereSketch.deriv_innerLevel_pos`.
* `DefectTQFT.FRS.SphereSketch.contDiff_innerPoint`.
-/

open Set Real
open DefectTQFT.RoundSphere
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

/-- The height over a radius of a ball. -/
def innerLevel (r : ℝ) : ℝ :=
  (1 - smoothStep (9 / 10) (19 / 20) r) * (3 / 5 + r / 5) +
    smoothStep (9 / 10) (19 / 20) r * (2 * r - 1)

/-- How far the diameter is pushed off the centre. -/
def innerPush (z : ℝ) : ℝ :=
  3 / 50 * (1 - smoothStep (1 / 250) (9 / 40) (z ^ 2))

/-- The distance of the pushed diameter from the centre. -/
def innerRadius (z : ℝ) : ℝ :=
  sqrt (innerPush z ^ 2 + z ^ 2)

/-- How far a ball has slid at a height. -/
def innerSlide (η : ℝ) : ℝ :=
  smoothStep (39 / 40) (197 / 200) η * (1 - η)

theorem contDiff_innerSlide : ContDiff ℝ ∞ innerSlide :=
  (contDiff_smoothStep _ _).mul (contDiff_const.sub contDiff_id)

theorem innerSlide_of_le {η : ℝ} (h : η ≤ 39 / 40) : innerSlide η = 0 := by
  rw [innerSlide, smoothStep_of_le (by norm_num) h, zero_mul]

/-- **The pushed diameter** in the coordinates of the drawing. -/
def innerPoint (above : Bool) (z : ℝ) : ℝ × ℝ × ℝ :=
  (side above * innerLevel (innerRadius z),
    innerSlide (innerLevel (innerRadius z)) * slot above +
      shear (side above * innerLevel (innerRadius z)),
    z / (innerRadius z + innerPush z) + innerSlide (innerLevel (innerRadius z)) * scale)

/-- The framing of the pushed diameter. -/
def innerFrame (above : Bool) : ℝ × ℝ × ℝ :=
  (0, side above, side above * tilt)

/-- The place in the ball of a point of the coupon, `x` across and `ζ` along the diameter. -/
def innerRay (x ζ : ℝ) : ℝ × ℝ × ℝ :=
  ((1 / 2 + ζ - x / 10) / (1 + (1 - 2 * x) ^ 2)) • planeSpace (0, 1 - 2 * x)

/-- The height of a point of the coupon of width `δ`. -/
def squareLevel (δ : ℝ) (q : ℝ × ℝ) : ℝ :=
  7 / 10 + (1 - 2 * q.2) / 500 - δ * (q.1 - 1 / 2) / 50

/-- **The coupon** in the coordinates of the drawing. -/
def innerSquare (above : Bool) (δ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (side above * squareLevel δ q, shear (side above * squareLevel δ q),
    1 - 2 * (δ * (q.1 - 1 / 2)))

theorem innerPush_mem (z : ℝ) : innerPush z ∈ Icc (0 : ℝ) (3 / 50) := by
  have h0 : 0 ≤ smoothStep (1 / 250) (9 / 40) (z ^ 2) := smoothTransition.nonneg _
  have h1 : smoothStep (1 / 250) (9 / 40) (z ^ 2) ≤ 1 := smoothTransition.le_one _
  constructor <;> simp only [innerPush] <;> linarith

theorem innerPush_of_le {z : ℝ} (h : z ^ 2 ≤ 1 / 250) : innerPush z = 3 / 50 := by
  rw [innerPush, smoothStep_of_le (by norm_num) h, sub_zero, mul_one]

theorem innerPush_of_ge {z : ℝ} (h : 9 / 40 ≤ z ^ 2) : innerPush z = 0 := by
  rw [innerPush, smoothStep_of_ge (by norm_num) h, sub_self, mul_zero]

theorem contDiff_innerPush : ContDiff ℝ ∞ innerPush :=
  contDiff_const.mul (contDiff_const.sub ((contDiff_smoothStep _ _).comp (contDiff_id.pow 2)))

/-- The diameter stays off the centre. -/
theorem one_div_twenty_lt_innerRadius (z : ℝ) : 1 / 20 < innerRadius z := by
  rw [innerRadius, lt_sqrt (by norm_num)]
  rcases le_or_gt (z ^ 2) (1 / 250) with h | h
  · rw [innerPush_of_le h]
    nlinarith
  · nlinarith

theorem innerRadius_pos (z : ℝ) : 0 < innerRadius z :=
  (show (0 : ℝ) < 1 / 20 by norm_num).trans (one_div_twenty_lt_innerRadius z)

theorem innerRadius_add_innerPush_pos (z : ℝ) : 0 < innerRadius z + innerPush z :=
  add_pos_of_pos_of_nonneg (innerRadius_pos z) (innerPush_mem z).1

theorem innerRadius_of_ge {z : ℝ} (h : 9 / 40 ≤ z ^ 2) : innerRadius z = |z| := by
  rw [innerRadius, innerPush_of_ge h, zero_pow two_ne_zero, zero_add, sqrt_sq_eq_abs]

theorem innerRadius_le_one {z : ℝ} (h : |z| ≤ 1) : innerRadius z ≤ 1 := by
  rw [innerRadius, sqrt_le_one]
  rcases le_or_gt (9 / 40) (z ^ 2) with h' | h'
  · rw [innerPush_of_ge h', zero_pow two_ne_zero, zero_add]
    exact sq_le_one_iff_abs_le_one z |>.2 h
  · nlinarith [(innerPush_mem z).1, (innerPush_mem z).2]

theorem contDiff_innerRadius : ContDiff ℝ ∞ innerRadius :=
  ((contDiff_innerPush.pow 2).add (contDiff_id.pow 2)).sqrt fun z =>
    (sqrt_pos.1 (innerRadius_pos z)).ne'

theorem contDiff_innerLevel : ContDiff ℝ ∞ innerLevel :=
  ((contDiff_const.sub (contDiff_smoothStep _ _)).mul
      (contDiff_const.add (contDiff_id.div_const _))).add
    ((contDiff_smoothStep _ _).mul ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem innerLevel_of_le {r : ℝ} (h : r ≤ 9 / 10) : innerLevel r = 3 / 5 + r / 5 := by
  rw [innerLevel, smoothStep_of_le (by norm_num) h]
  ring

theorem innerLevel_of_ge {r : ℝ} (h : 19 / 20 ≤ r) : innerLevel r = 2 * r - 1 := by
  rw [innerLevel, smoothStep_of_ge (by norm_num) h]
  ring

/-- The height grows with the radius. -/
theorem deriv_innerLevel_pos (r : ℝ) : 0 < deriv innerLevel r := by
  have hS := (contDiff_smoothStep (9 / 10) (19 / 20)).differentiable (by simp) r |>.hasDerivAt
  have h : HasDerivAt innerLevel (deriv (smoothStep (9 / 10) (19 / 20)) r * (9 / 5 * r - 8 / 5) +
      ((1 - smoothStep (9 / 10) (19 / 20) r) / 5 + smoothStep (9 / 10) (19 / 20) r * 2)) r := by
    refine (((hS.const_sub 1).mul (((hasDerivAt_id r).div_const 5).const_add (3 / 5))).add
      (hS.mul (((hasDerivAt_id r).const_mul 2).sub_const 1))).congr_deriv ?_
    simp only [id_eq]
    ring
  rw [h.deriv]
  have h0 : 0 ≤ smoothStep (9 / 10) (19 / 20) r := smoothTransition.nonneg _
  have h1 : smoothStep (9 / 10) (19 / 20) r ≤ 1 := smoothTransition.le_one _
  refine add_pos_of_nonneg_of_pos ?_ (by linarith)
  rcases lt_or_ge r (9 / 10) with hr | hr
  · have hd : smoothStep (9 / 10) (19 / 20) =ᶠ[nhds r] fun _ => (0 : ℝ) :=
      (eventually_lt_nhds hr).mono fun x hx => smoothStep_of_le (by norm_num) hx.le
    rw [hd.deriv_eq, deriv_const, zero_mul]
  · exact mul_nonneg (monotone_smoothStep (by norm_num)).deriv_nonneg (by linarith)

theorem strictMono_innerLevel : StrictMono innerLevel :=
  strictMono_of_deriv_pos deriv_innerLevel_pos

/-- The pushed diameter stays where the shear is linear. -/
theorem innerLevel_mem {z : ℝ} (h : |z| ≤ 1) :
    innerLevel (innerRadius z) ∈ Ioc (61 / 100 : ℝ) 1 := by
  constructor
  · calc (61 / 100 : ℝ) = innerLevel (1 / 20) := by rw [innerLevel_of_le (by norm_num)]; norm_num
      _ < innerLevel (innerRadius z) := strictMono_innerLevel (one_div_twenty_lt_innerRadius z)
  · calc innerLevel (innerRadius z) ≤ innerLevel 1 :=
          strictMono_innerLevel.monotone (innerRadius_le_one h)
      _ = 1 := by rw [innerLevel_of_ge (by norm_num)]; norm_num

theorem contDiff_innerPoint (above : Bool) : ContDiff ℝ ∞ (innerPoint above) := by
  have hl : ContDiff ℝ ∞ fun z => innerLevel (innerRadius z) :=
    contDiff_innerLevel.comp contDiff_innerRadius
  have hs : ContDiff ℝ ∞ fun z => innerSlide (innerLevel (innerRadius z)) :=
    ((contDiff_smoothStep _ _).mul (contDiff_const.sub contDiff_id)).comp hl
  exact (contDiff_const.mul hl).prodMk (((hs.mul contDiff_const).add
    (contDiff_shear.comp (contDiff_const.mul hl))).prodMk
      ((contDiff_id.div (contDiff_innerRadius.add contDiff_innerPush) fun z =>
        (innerRadius_add_innerPush_pos z).ne').add
          (hs.mul contDiff_const)))

/-- The pushed diameter ends at the poles. -/
theorem innerPoint_pole (above b : Bool) :
    innerPoint above (poleLevel b) = (side above, shear (side above), poleLevel b) := by
  have hsq : poleLevel b ^ 2 = 1 := by cases b <;> norm_num [poleLevel]
  have hab : |poleLevel b| = 1 := by cases b <;> norm_num [poleLevel]
  rw [innerPoint, innerRadius_of_ge (by rw [hsq]; norm_num),
    innerPush_of_ge (by rw [hsq]; norm_num),
    hab, innerLevel_of_ge (by norm_num)]
  norm_num [innerSlide]

end DefectTQFT.FRS.SphereSketch

end
