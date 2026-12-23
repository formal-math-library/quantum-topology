/-
The radii of the balls of the two-point sphere in the drawing.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.InnerPoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The radii of the balls in the drawing

A radius `r` of a ball is read at the height `innerLevel r` of its side, but close to the centre,
where it is the distance from the centre of the shell on the upper side and its inverse on the
lower one.  Away from the centre a point of a ball is then a point of the drawing.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.innerRadial`, `DefectTQFT.FRS.SphereSketch.innerHeight`: the
  radius and the height over a radius of a ball.
* `DefectTQFT.FRS.SphereSketch.innerCoord`: a point of a ball away from its centre and from the
  first axis in the coordinates of the drawing.

## Main results

* `DefectTQFT.FRS.SphereSketch.deriv_innerRadial_pos`.
* `DefectTQFT.FRS.SphereSketch.innerSlide_innerHeight`.
* `DefectTQFT.FRS.SphereSketch.hasDerivAt_innerCoord_across`: across the plane of the axes the
  drawing moves along the framing.
-/

open Set Real
open DefectTQFT.RoundSphere
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

/-- The radius in space over a radius of a ball, inverted on the lower side. -/
def innerRadial (above : Bool) (r : ℝ) : ℝ :=
  (1 - smoothStep (1 / 50) (1 / 20) r) * r +
    smoothStep (1 / 50) (1 / 20) r * exp ((innerLevel r + side above) / 8)

/-- The height over a radius of a ball. -/
def innerHeight (above : Bool) (r : ℝ) : ℝ :=
  side above * (8 * log (innerRadial above r)) - 1

/-- A point of a ball in the coordinates of the drawing. -/
def innerCoord (above : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let r := √(sqLength p)
  (side above * innerLevel r,
    innerSlide (innerLevel r) * slot above + shear (side above * innerLevel r) +
      side above * (p.2.1 / (r + p.1)),
    innerSlide (innerLevel r) * scale + p.2.2 / (r + p.1) +
      tilt * (side above * (p.2.1 / (r + p.1))))

theorem side_mul_side (above : Bool) : side above * side above = 1 := by
  cases above <;> norm_num [side]

theorem innerSlide_of_ge {η : ℝ} (h : 197 / 200 ≤ η) : innerSlide η = 1 - η := by
  rw [innerSlide, smoothStep_of_ge (by norm_num) h, one_mul]

theorem innerRadial_of_le (above : Bool) {r : ℝ} (h : r ≤ 1 / 50) : innerRadial above r = r := by
  rw [innerRadial, smoothStep_of_le (by norm_num) h]
  ring

theorem innerRadial_of_ge (above : Bool) {r : ℝ} (h : 1 / 20 ≤ r) :
    innerRadial above r = exp ((innerLevel r + side above) / 8) := by
  rw [innerRadial, smoothStep_of_ge (by norm_num) h]
  ring

/-- The radius over the height lies above the small radii. -/
theorem one_div_twenty_lt_exp (above : Bool) {r : ℝ} (h : 0 ≤ r) :
    1 / 20 < exp ((innerLevel r + side above) / 8) := by
  have hl : 3 / 5 ≤ innerLevel r := by
    refine le_trans (le_of_eq ?_) (strictMono_innerLevel.monotone h)
    rw [innerLevel_of_le (by norm_num)]
    norm_num
  refine lt_of_lt_of_le ?_ (add_one_le_exp _)
  cases above <;> norm_num [side] <;> linarith

theorem innerRadial_pos (above : Bool) {r : ℝ} (h : 0 < r) : 0 < innerRadial above r := by
  have h0 : 0 ≤ smoothStep (1 / 50) (1 / 20) r := smoothTransition.nonneg _
  have h1 : smoothStep (1 / 50) (1 / 20) r ≤ 1 := smoothTransition.le_one _
  rcases h1.eq_or_lt with e | e
  · rw [innerRadial, e]
    simp [exp_pos]
  · rw [innerRadial]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 e) h) (mul_nonneg h0 (exp_pos _).le)

theorem contDiff_innerRadial (above : Bool) : ContDiff ℝ ∞ (innerRadial above) :=
  ((contDiff_const.sub (contDiff_smoothStep _ _)).mul contDiff_id).add
    ((contDiff_smoothStep _ _).mul ((contDiff_innerLevel.add contDiff_const).div_const 8).exp)

/-- The radius grows. -/
theorem deriv_innerRadial_pos (above : Bool) {r : ℝ} (h : 0 ≤ r) :
    0 < deriv (innerRadial above) r := by
  have hS := (contDiff_smoothStep (1 / 50) (1 / 20)).differentiable (by simp) r |>.hasDerivAt
  have hE : HasDerivAt (fun r => exp ((innerLevel r + side above) / 8))
      (exp ((innerLevel r + side above) / 8) * (deriv innerLevel r / 8)) r :=
    (((contDiff_innerLevel.differentiable (by simp) r).hasDerivAt.add_const _).div_const 8).exp
  have hd : HasDerivAt (innerRadial above)
      (deriv (smoothStep (1 / 50) (1 / 20)) r * (exp ((innerLevel r + side above) / 8) - r) +
        ((1 - smoothStep (1 / 50) (1 / 20) r) + smoothStep (1 / 50) (1 / 20) r *
          (exp ((innerLevel r + side above) / 8) * (deriv innerLevel r / 8)))) r := by
    refine (((hS.const_sub 1).mul (hasDerivAt_id r)).add (hS.mul hE)).congr_deriv ?_
    simp only [id_eq]
    ring
  rw [hd.deriv]
  have h0 : 0 ≤ smoothStep (1 / 50) (1 / 20) r := smoothTransition.nonneg _
  have h1 : smoothStep (1 / 50) (1 / 20) r ≤ 1 := smoothTransition.le_one _
  refine add_pos_of_nonneg_of_pos ?_ ?_
  · rcases le_or_gt r (1 / 20) with hr | hr
    · exact mul_nonneg (monotone_smoothStep (by norm_num)).deriv_nonneg
        (sub_nonneg.2 (hr.trans (one_div_twenty_lt_exp above h).le))
    · have he : smoothStep (1 / 50) (1 / 20) =ᶠ[nhds r] fun _ => (1 : ℝ) :=
        (eventually_gt_nhds hr).mono fun x hx => smoothStep_of_ge (by norm_num) hx.le
      rw [he.deriv_eq, deriv_const, zero_mul]
  · have hp := mul_pos (exp_pos ((innerLevel r + side above) / 8))
      (div_pos (deriv_innerLevel_pos r) (by norm_num : (0 : ℝ) < 8))
    rcases h1.eq_or_lt with e | e
    · rw [e]
      linarith
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 e) (mul_nonneg h0 hp.le)

theorem strictMonoOn_innerRadial (above : Bool) : StrictMonoOn (innerRadial above) (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) (contDiff_innerRadial above).continuous.continuousOn
    fun _ hr => deriv_innerRadial_pos above (interior_subset hr)

theorem exp_innerHeight (above : Bool) {r : ℝ} (h : 0 < r) :
    exp ((innerHeight above r + 1) / 8) =
      if above then innerRadial above r else (innerRadial above r)⁻¹ := by
  have hp := innerRadial_pos above h
  cases above <;> simp [innerHeight, side, exp_neg, neg_div, exp_log hp]

/-- Away from the centre the height over a radius is its level. -/
theorem innerHeight_of_ge (above : Bool) {r : ℝ} (h : 1 / 20 ≤ r) :
    innerHeight above r = side above * innerLevel r := by
  rw [innerHeight, innerRadial_of_ge above h, log_exp]
  linear_combination side_mul_side above

theorem strictMonoOn_side_innerHeight (above : Bool) :
    StrictMonoOn (fun r => side above * innerHeight above r) (Ioi 0) := by
  intro r hr r' hr' h
  have hl := log_lt_log (innerRadial_pos above hr)
    (strictMonoOn_innerRadial above (mem_Ici.2 (le_of_lt hr)) (mem_Ici.2 (le_of_lt hr')) h)
  simp only [innerHeight, mul_sub, ← mul_assoc, side_mul_side]
  linarith

/-- The sliding at the height over a radius is that at its level. -/
theorem innerSlide_innerHeight (above : Bool) {r : ℝ} (h : 0 < r) :
    innerSlide (side above * innerHeight above r) = innerSlide (innerLevel r) := by
  rcases le_or_gt (1 / 20) r with hr | hr
  · rw [innerHeight_of_ge above hr, ← mul_assoc, side_mul_side, one_mul]
  have hl : innerLevel r ≤ 39 / 40 := by
    rw [innerLevel_of_le (by linarith)]
    linarith
  have hle : innerRadial above r ≤ exp ((innerLevel r + side above) / 8) := by
    have h0 : 0 ≤ smoothStep (1 / 50) (1 / 20) r := smoothTransition.nonneg _
    have h1 : smoothStep (1 / 50) (1 / 20) r ≤ 1 := smoothTransition.le_one _
    have he := (hr.trans (one_div_twenty_lt_exp above h.le)).le
    rw [innerRadial]
    linarith [mul_le_mul_of_nonneg_left he (sub_nonneg.2 h1)]
  have hlog := (log_le_iff_le_exp (innerRadial_pos above h)).2 hle
  rw [innerSlide_of_le hl, innerSlide_of_le]
  rw [innerHeight, mul_sub, ← mul_assoc, side_mul_side]
  linarith

/-- The diameter in these coordinates. -/
theorem innerCoord_pushed (above : Bool) (z : ℝ) :
    innerCoord above (innerPush z, 0, z) = innerPoint above z := by
  simp [innerCoord, innerPoint, innerRadius, sqLength, add_comm]

/-- Across the plane of the axes the drawing moves along the framing. -/
theorem hasDerivAt_innerCoord_across (above : Bool) {x z : ℝ} (hp : 0 < x ^ 2 + z ^ 2)
    (hx : 0 < √(x ^ 2 + z ^ 2) + x) :
    HasDerivAt (fun t => innerCoord above (x, t, z))
      ((√(x ^ 2 + z ^ 2) + x)⁻¹ • innerFrame above) 0 := by
  set ρ := √(x ^ 2 + z ^ 2) with hρ
  have hsq : HasDerivAt (fun t : ℝ => sqLength (x, t, z)) 0 0 :=
    ((((hasDerivAt_id (0 : ℝ)).pow 2).const_add (x ^ 2)).add_const (z ^ 2)).congr_deriv (by simp)
  have hr : HasDerivAt (fun t => √(sqLength (x, t, z))) 0 0 :=
    (hsq.sqrt (by simp [sqLength, hp.ne'])).congr_deriv (by simp)
  have h0 : √(sqLength (x, 0, z)) = ρ := by simp [sqLength, hρ]
  have hL := ((contDiff_innerLevel.differentiable (by simp) _).hasDerivAt.comp 0 hr).congr_deriv
    (mul_zero _)
  have hη := (hL.const_mul (side above)).congr_deriv (mul_zero _)
  have hS := ((contDiff_shear.differentiable (by simp) _).hasDerivAt.comp 0 hη).congr_deriv
    (mul_zero _)
  have ha := ((contDiff_innerSlide.differentiable (by simp) _).hasDerivAt.comp 0 hL).congr_deriv
    (mul_zero _)
  have hy : HasDerivAt (fun t => t / (√(sqLength (x, t, z)) + x)) (ρ + x)⁻¹ 0 := by
    refine ((hasDerivAt_id (0 : ℝ)).fun_div (hr.add_const x) (by rw [h0]; exact hx.ne')).congr_deriv
      ?_
    simp only [id_eq, h0]
    field_simp
    ring
  have hz : HasDerivAt (fun t => z / (√(sqLength (x, t, z)) + x)) 0 0 :=
    ((hasDerivAt_const (0 : ℝ) z).fun_div (hr.add_const x)
      (by rw [h0]; exact hx.ne')).congr_deriv (by simp)
  refine HasDerivAt.congr_deriv (hη.prodMk ((((ha.mul_const (slot above)).add hS).add
    (hy.const_mul (side above))).prodMk
      (((ha.mul_const scale).add hz).add ((hy.const_mul (side above)).const_mul tilt)))) ?_
  simp [innerFrame]
  constructor <;> ring

theorem contDiffAt_innerCoord (above : Bool) {p : ℝ × ℝ × ℝ} (hp : 0 < sqLength p)
    (hx : 0 < √(sqLength p) + p.1) : ContDiffAt ℝ ∞ (innerCoord above) p := by
  have hr : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => √(sqLength q)) p :=
    ContDiffAt.sqrt (by unfold sqLength; fun_prop) hp.ne'
  have hL := contDiff_innerLevel.contDiffAt.comp p hr
  have hη := contDiffAt_const (c := side above) |>.mul hL
  have ha := contDiff_innerSlide.contDiffAt.comp p hL
  have hd := hr.add contDiffAt_fst
  have hy := (contDiffAt_const (c := side above)).mul
    ((contDiffAt_snd.fst).div hd hx.ne')
  exact hη.prodMk ((((ha.mul contDiffAt_const).add (contDiff_shear.contDiffAt.comp p hη)).add
    hy).prodMk (((ha.mul contDiffAt_const).add ((contDiffAt_snd.snd).div hd hx.ne')).add
      (contDiffAt_const.mul hy)))

end DefectTQFT.FRS.SphereSketch

end
