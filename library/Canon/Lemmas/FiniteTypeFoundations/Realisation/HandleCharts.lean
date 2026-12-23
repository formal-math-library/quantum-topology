/-
Planar annuli around the parallels and the meridians of the handles.
-/
import Canon.Lemmas.FiniteTypeFoundations.StandardSurface
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Round annuli on the standard surface

For a handle we give two maps of a planar annulus into the standard surface.

The first sends the unit circle to the parallel.  Seen from above, the parallel is the boundary
of a half disc: its part over the handle covers the diameter.  So the annulus is pinched towards
the unit circle, its upper half is pushed down onto a strip about the diameter, and the result
is lifted vertically to the surface, onto the handle where this is possible.

The second sends the circle of radius `1/16` about the right foot to the meridian: outside the
radius `1/12` it is the square, and inside it climbs the tube.

## Main results

* `FiniteTypeFoundations.Unfolding.topPoint_topChart_mem` and
  `FiniteTypeFoundations.Unfolding.bottomPoint_mem`: the values are on the surface.
* `FiniteTypeFoundations.Unfolding.topPoint_topChart_circle` and
  `FiniteTypeFoundations.Unfolding.bottomPoint_circle`: the circles go to the two curves.
* `FiniteTypeFoundations.Unfolding.injective_topChart`,
  `FiniteTypeFoundations.Unfolding.bottomPoint_injOn`.
-/

open Set

noncomputable section

namespace FiniteTypeFoundations.Unfolding

variable {g : ℕ}

/-! ### Pinching and pushing down -/

/-- The new distance from the origin of a point at distance `r`: close to `1` up to `29/20`. -/
def pinchRadius (r : ℝ) : ℝ :=
  max (1 + (r - 1) / 100) (10 * r - 27 / 2)

/-- The plane pinched along rays towards the unit circle. -/
def pinch (w : ℂ) : ℂ :=
  ((pinchRadius ‖w‖ / ‖w‖ : ℝ) : ℂ) * w

/-- Half the chord of the unit disc at abscissa `X`. -/
def halfChord (X : ℝ) : ℝ :=
  √(max 0 (1 - X ^ 2))

/-- How far a point at height `y` over a chord of half length `h` is pushed down. -/
def dropAmount (h y : ℝ) : ℝ :=
  max 0 (min h ((y + h) / 2))

/-- The push of the plane along vertical lines that lays the upper unit semicircle on the diameter
and leaves the lower one in place. -/
def shearDown (w : ℂ) : ℂ :=
  ⟨w.re, w.im - dropAmount (halfChord w.re) w.im⟩

/-- The chart around the parallel: pinch and push down. -/
def topChart (w : ℂ) : ℂ :=
  shearDown (pinch w)

theorem pinchRadius_lt {r s : ℝ} (h : r < s) : pinchRadius r < pinchRadius s :=
  max_lt_max (by linarith) (by linarith)

theorem pinchRadius_three_halves : pinchRadius (3 / 2) = 3 / 2 := by
  norm_num [pinchRadius]

theorem pinchRadius_bounds {r : ℝ} (h : 7 / 10 < r) :
    997 / 1000 < pinchRadius r ∧ (r < 29 / 20 → pinchRadius r < 1005 / 1000) := by
  refine ⟨lt_max_of_lt_left (by linarith), fun h' => max_lt ?_ ?_⟩ <;> linarith

theorem pinchRadius_pos {r : ℝ} (h : 7 / 10 < r) : 0 < pinchRadius r :=
  lt_trans (by norm_num) (pinchRadius_bounds h).1

theorem norm_pinch {w : ℂ} (h : 7 / 10 < ‖w‖) : ‖pinch w‖ = pinchRadius ‖w‖ := by
  have := pinchRadius_pos h
  rw [pinch, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (by positivity)]

theorem pinch_eq_self {w : ℂ} (h : ‖w‖ = 3 / 2) : pinch w = w := by
  rw [pinch, h, pinchRadius_three_halves]
  norm_num

theorem pinch_exp (t : ℝ) :
    pinch (Complex.exp (t * Complex.I)) = Complex.exp (t * Complex.I) := by
  rw [pinch, Complex.norm_exp_ofReal_mul_I]
  norm_num [pinchRadius]

theorem halfChord_nonneg (X : ℝ) : 0 ≤ halfChord X :=
  Real.sqrt_nonneg _

theorem sq_halfChord (X : ℝ) : halfChord X ^ 2 = max 0 (1 - X ^ 2) :=
  Real.sq_sqrt (le_max_left _ _)

theorem dropAmount_cases {h : ℝ} (hh : 0 ≤ h) (y : ℝ) :
    (y ≤ -h ∧ dropAmount h y = 0) ∨ (-h ≤ y ∧ y ≤ h ∧ dropAmount h y = (y + h) / 2) ∨
      (h ≤ y ∧ dropAmount h y = h) := by
  rcases le_total y (-h) with h1 | h1
  · exact .inl ⟨h1, max_eq_left (min_le_of_right_le (by linarith))⟩
  rcases le_total y h with h2 | h2
  · refine .inr (.inl ⟨h1, h2, ?_⟩)
    rw [dropAmount, min_eq_right (by linarith), max_eq_right (by linarith)]
  · refine .inr (.inr ⟨h2, ?_⟩)
    rw [dropAmount, min_eq_left (by linarith), max_eq_right hh]

theorem strictMono_sub_dropAmount {h : ℝ} (hh : 0 ≤ h) :
    StrictMono fun y => y - dropAmount h y := by
  intro a b hab
  have e : dropAmount h b ≤ dropAmount h a + (b - a) / 2 := by
    refine max_le ?_ ?_
    · linarith [le_max_left (0 : ℝ) (min h ((a + h) / 2)), show dropAmount h a =
        max 0 (min h ((a + h) / 2)) from rfl]
    · rcases le_total h ((a + h) / 2) with h1 | h1
      · have h2 : dropAmount h a = h := by
          rw [dropAmount, min_eq_left h1, max_eq_right hh]
        linarith [min_le_left h ((b + h) / 2)]
      · have h2 : (a + h) / 2 ≤ dropAmount h a := by
          rw [dropAmount, min_eq_right h1]
          exact le_max_right _ _
        linarith [min_le_right h ((b + h) / 2)]
  simp only
  linarith

theorem injective_shearDown : Function.Injective shearDown := fun u v h => by
  have hr : u.re = v.re := (congrArg Complex.re h :)
  have hi : u.im - dropAmount (halfChord u.re) u.im = v.im - dropAmount (halfChord v.re) v.im :=
    congrArg Complex.im h
  rw [hr] at hi
  exact Complex.ext hr ((strictMono_sub_dropAmount (halfChord_nonneg _)).injective hi)

/-- The chart is injective off the disc of radius `7/10`. -/
theorem injective_topChart {w w' : ℂ} (h : 7 / 10 < ‖w‖) (h' : 7 / 10 < ‖w'‖)
    (e : topChart w = topChart w') : w = w' := by
  have e1 : pinch w = pinch w' := injective_shearDown e
  have e2 : ‖w‖ = ‖w'‖ := by
    have := congrArg (‖·‖) e1
    rw [norm_pinch h, norm_pinch h'] at this
    exact StrictMono.injective (fun _ _ => pinchRadius_lt) this
  rw [pinch, pinch, e2] at e1
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ?_) e1
  exact (div_pos (pinchRadius_pos h') (by linarith)).ne'

/-- A pushed point stays in every disc about the origin of radius at least `1`. -/
theorem shearDown_bound {u : ℂ} {R : ℝ} (hR : 1 ≤ R) (hu : ‖u‖ ≤ R) : ‖shearDown u‖ ≤ R := by
  have hh := halfChord_nonneg u.re
  have h2 := sq_halfChord u.re
  have hn : u.re ^ 2 + u.im ^ 2 ≤ R ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg u) hu 2
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    linarith
  have key : (shearDown u).re ^ 2 + (shearDown u).im ^ 2 ≤ R ^ 2 := by
    show u.re ^ 2 + (u.im - dropAmount (halfChord u.re) u.im) ^ 2 ≤ R ^ 2
    rcases dropAmount_cases hh u.im with ⟨h1, e⟩ | ⟨h1, h3, e⟩ | ⟨h1, e⟩ <;> rw [e]
    · rwa [sub_zero]
    · rcases le_total 0 (1 - u.re ^ 2) with hX | hX
      · rw [max_eq_right hX] at h2
        nlinarith
      · rw [max_eq_left hX] at h2
        have h0 : halfChord u.re = 0 := pow_eq_zero_iff two_ne_zero |>.1 h2
        rw [h0] at h1 h3 ⊢
        nlinarith
    · nlinarith
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero, Complex.sq_norm,
    Complex.normSq_apply]
  linarith

/-! ### Lifting to the handle -/

/-- The half width of the shadow of the handle at height `y`, in units of `1/3`, cut off below. -/
def shadowWidth (y : ℝ) : ℝ :=
  max 0 (3 / 4 + √(max 0 (1 / 16 - y ^ 2)) + min 0 (8 * (y + 3 / 50)))

/-- The height of the surface over a point near the parallel, in units of `1/3`. -/
def handleLift (v : ℂ) : ℝ :=
  √(max 0 (shadowWidth v.im ^ 2 - v.re ^ 2))

/-- The vertical lift of a point near the parallel of handle `i`, in units of `1/3`. -/
def topPoint (i : Fin g) (v : ℂ) : Space :=
  handlePoint i (v.re / 3) (v.im / 3) (handleLift v / 3)

/-- The points where the lift lands on the surface. -/
def LiftsTo (v : ℂ) : Prop :=
  ‖v‖ ≤ 3 / 2 ∧ v.im < 1 / 4 ∧ (v.im ≤ -(1 / 20) → 994 / 1000 ≤ v.re ^ 2 + v.im ^ 2)

/-- Below height `-1/20` and outside radius `√0.994` a point is beside the shadow of the handle. -/
theorem shadow_le_abs_re {v : ℂ} (hy : v.im ≤ -(1 / 20)) (hy' : -(1 / 4) ≤ v.im)
    (hr : 994 / 1000 ≤ v.re ^ 2 + v.im ^ 2) :
    3 / 4 + √(max 0 (1 / 16 - v.im ^ 2)) ≤ |v.re| := by
  have h0 : 0 ≤ 1 / 16 - v.im ^ 2 := by nlinarith
  have hs : √(1 / 16 - v.im ^ 2) ≤ 246 / 1000 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by nlinarith⟩
  have hq := Real.sq_sqrt h0
  rw [max_eq_right h0, ← sq_le_sq₀ (by positivity) (abs_nonneg _), sq_abs]
  nlinarith

/-- Where the lift leaves the square, it is on the circle of radius equal to the width of the
shadow. -/
theorem handleLift_pos {v : ℂ} (hv : LiftsTo v) (h : 0 < handleLift v) :
    -(1 / 4) ≤ v.im ∧ v.re ^ 2 + handleLift v ^ 2 = (3 / 4 + √(1 / 16 - v.im ^ 2)) ^ 2 ∧
      3 / 4 ≤ shadowWidth v.im := by
  obtain ⟨-, h1, h2⟩ := hv
  rw [handleLift, Real.sqrt_pos, lt_max_iff] at h
  have hlt : v.re ^ 2 < shadowWidth v.im ^ 2 := by
    rcases h with h | h
    · exact absurd h (lt_irrefl _)
    · linarith
  have habs : |v.re| < shadowWidth v.im := by
    have := sq_lt_sq.1 hlt
    rwa [abs_of_nonneg (a := shadowWidth v.im) (le_max_left _ _)] at this
  have hT : 0 < 3 / 4 + √(max 0 (1 / 16 - v.im ^ 2)) + min 0 (8 * (v.im + 3 / 50)) :=
    (lt_max_iff.1 ((abs_nonneg _).trans_lt habs)).resolve_left (lt_irrefl _)
  rw [shadowWidth, max_eq_right hT.le] at habs
  have hy : -(3 / 50) ≤ v.im := by
    by_contra hy
    rw [not_le] at hy
    have hm : min 0 (8 * (v.im + 3 / 50)) = 8 * (v.im + 3 / 50) := min_eq_right (by linarith)
    rcases le_total (-(1 / 4)) v.im with h4 | h4
    · linarith [shadow_le_abs_re (by linarith) h4 (h2 (by linarith))]
    · rw [max_eq_left (a := (0 : ℝ)) (b := 1 / 16 - v.im ^ 2) (by nlinarith), Real.sqrt_zero,
        hm] at hT
      linarith
  have h0 : 0 ≤ 1 / 16 - v.im ^ 2 := by nlinarith
  have hW : shadowWidth v.im = 3 / 4 + √(1 / 16 - v.im ^ 2) := by
    rw [shadowWidth, max_eq_right h0, min_eq_left (by linarith), add_zero]
    exact max_eq_right (by positivity)
  refine ⟨by linarith, ?_, hW ▸ le_add_of_nonneg_right (Real.sqrt_nonneg _)⟩
  rw [handleLift, Real.sq_sqrt (le_max_left _ _), max_eq_right (by linarith), hW]
  ring

theorem handleLift_nonneg (v : ℂ) : 0 ≤ handleLift v :=
  Real.sqrt_nonneg _

theorem topPoint_apply (i : Fin g) (v : ℂ) :
    handleCoord g i (topPoint i v) = v.re / 3 ∧ topPoint i v 1 = v.im / 3 ∧
      topPoint i v 2 = handleLift v / 3 := by
  refine ⟨?_, rfl, rfl⟩
  rw [topPoint, handleCoord_handlePoint, sub_self, add_zero]

theorem topPoint_mem {i : Fin g} {v : ℂ} (hv : LiftsTo v) :
    topPoint i v ∈ standardSurface g := by
  obtain ⟨e0, e1, e2⟩ := topPoint_apply i v
  have hre := (Complex.abs_re_le_norm v).trans hv.1
  have him := (Complex.abs_im_le_norm v).trans hv.1
  have hi : |handleCoord g i (topPoint i v)| ≤ 1 / 2 := by
    rw [e0, abs_div, abs_of_pos (three_pos : (0 : ℝ) < 3)]
    linarith
  refine ⟨(abs_zero_lt_one (hi.trans_lt (by norm_num))).le, ?_, ?_, ?_⟩
  · rw [e1, abs_div, abs_of_pos (three_pos : (0 : ℝ) < 3)]
    linarith
  · rw [e2]
    linarith [handleLift_nonneg v]
  rcases (handleLift_nonneg v).eq_or_lt with hz | hz
  · refine .inl ⟨by rw [e2, ← hz, zero_div], fun j => ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · rw [coreDistSq, e0, e1, e2, ← hz, zero_div, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (three_pos : (0 : ℝ) < 3)]
      rcases le_total (1 / 4) |v.im| with hy | hy
      · nlinarith [sq_abs v.im, sq_nonneg (|v.re| / 3 - 1 / 4)]
      · rw [abs_le] at hy
        have h0 : 0 ≤ 1 / 16 - v.im ^ 2 := by nlinarith
        have hle : 3 / 4 + √(1 / 16 - v.im ^ 2) ≤ |v.re| := by
          rcases le_total (-(3 / 50)) v.im with h' | h'
          · have hh : max 0 (shadowWidth v.im ^ 2 - v.re ^ 2) = 0 :=
              (Real.sqrt_eq_zero (le_max_left _ _)).1 hz.symm
            have hW : shadowWidth v.im = 3 / 4 + √(1 / 16 - v.im ^ 2) := by
              rw [shadowWidth, max_eq_right h0, min_eq_left (by linarith), add_zero]
              exact max_eq_right (by positivity)
            rw [hW] at hh
            rw [← sq_le_sq₀ (by positivity) (abs_nonneg _), sq_abs]
            linarith [max_eq_left_iff.1 hh]
          · have := shadow_le_abs_re (v := v) (by linarith) hy.1 (hv.2.2 (by linarith))
            rwa [max_eq_right h0] at this
        nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (1 / 16 - v.im ^ 2)]
    · by_contra hc
      have h1 := one_le_abs_handleCoord_add hj (topPoint i v)
      have h2 : |handleCoord g j (topPoint i v)| < 1 / 2 := by
        rw [not_le, coreDistSq] at hc
        have h3 : |√(handleCoord g j (topPoint i v) ^ 2 + topPoint i v 2 ^ 2) - 1 / 4| < 1 / 12 :=
          by
          have := (le_add_of_nonneg_right (sq_nonneg (topPoint i v 1))).trans_lt hc
          rwa [sq_lt_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)] at this
        have := Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg (topPoint i v 2)) :
          handleCoord g j (topPoint i v) ^ 2 ≤ _)
        linarith [(abs_lt.1 h3).2]
      linarith
  · obtain ⟨hy, hsq, -⟩ := handleLift_pos hv hz
    refine .inr ⟨i, ?_⟩
    have h0 : 0 ≤ 1 / 16 - v.im ^ 2 := by nlinarith [hv.2.1]
    have e : (v.re / 3) ^ 2 + (handleLift v / 3) ^ 2 =
        (1 / 4 + √(1 / 16 - v.im ^ 2) / 3) ^ 2 := by
      linear_combination hsq / 9
    rw [coreDistSq, e0, e1, e2, e, Real.sqrt_sq (by positivity)]
    linear_combination Real.sq_sqrt h0 / 9

/-- The part of the plane around the unit circle on which the chart is used. -/
def topDomain : Set ℂ :=
  {w | 7 / 10 < ‖w‖ ∧ ‖w‖ ≤ 3 / 2 ∧ (‖w‖ < 29 / 20 ∨ w.im < -(9 / 10))}

theorem liftsTo_topChart {w : ℂ} (hw : w ∈ topDomain) : LiftsTo (topChart w) := by
  obtain ⟨h1, h2, h3⟩ := hw
  have hn := norm_pinch h1
  obtain ⟨hlo, hhi⟩ := pinchRadius_bounds h1
  set u := pinch w with hu
  have hup : pinchRadius ‖w‖ ≤ 3 / 2 := by
    rcases h2.eq_or_lt with h2 | h2
    · rw [h2, pinchRadius_three_halves]
    · exact ((pinchRadius_lt h2).trans_eq pinchRadius_three_halves).le
  have hh := halfChord_nonneg u.re
  have hs := sq_halfChord u.re
  have hn2 : u.re ^ 2 + u.im ^ 2 = pinchRadius ‖w‖ ^ 2 := by
    rw [← hn, Complex.sq_norm, Complex.normSq_apply]
    ring
  -- above the diameter the point is close to it
  have hsmall : 0 ≤ u.im → u.re ^ 2 + u.im ^ 2 < (1005 / 1000) ^ 2 := fun h0 => by
    rw [hn2]
    refine pow_lt_pow_left₀ (hhi (h3.resolve_right fun h4 => ?_)) (pinchRadius_pos h1).le
      two_ne_zero
    have hpos : 0 < pinchRadius ‖w‖ / ‖w‖ := div_pos (pinchRadius_pos h1) (by linarith)
    have : u.im = pinchRadius ‖w‖ / ‖w‖ * w.im := by
      rw [hu, pinch, Complex.im_ofReal_mul]
    nlinarith
  have hge : 994 / 1000 ≤ u.re ^ 2 + u.im ^ 2 := by
    rw [hn2]
    nlinarith
  refine ⟨shearDown_bound (by norm_num) (hn.le.trans hup), ?_, fun hy => ?_⟩
  · show u.im - dropAmount (halfChord u.re) u.im < 1 / 4
    rcases dropAmount_cases hh u.im with ⟨ha, e⟩ | ⟨ha, hb, e⟩ | ⟨ha, e⟩ <;> rw [e]
    · linarith
    · linarith
    · have := hsmall (hh.trans ha)
      have hm := le_max_right 0 (1 - u.re ^ 2)
      nlinarith [mul_nonneg hh (sub_nonneg.2 ha)]
  · show 994 / 1000 ≤ u.re ^ 2 + (u.im - dropAmount (halfChord u.re) u.im) ^ 2
    change u.im - dropAmount (halfChord u.re) u.im ≤ -(1 / 20) at hy
    rcases dropAmount_cases hh u.im with ⟨ha, e⟩ | ⟨ha, hb, e⟩ | ⟨ha, e⟩ <;> rw [e] at hy ⊢
    · rwa [sub_zero]
    · rcases le_total u.im 0 with hm | hm
      · nlinarith
      · -- the point would be a tenth below the upper semicircle
        exfalso
        have hX : 0 < 1 - u.re ^ 2 := by
          by_contra hX
          rw [max_eq_left (not_lt.1 hX), pow_eq_zero_iff two_ne_zero] at hs
          linarith
        rw [max_eq_right hX.le] at hs
        nlinarith [mul_le_mul_of_nonneg_left hy hh]
    · linarith

theorem topPoint_topChart_mem {i : Fin g} {w : ℂ} (hw : w ∈ topDomain) :
    topPoint i (topChart w) ∈ standardSurface g :=
  topPoint_mem (liftsTo_topChart hw)

theorem norm_topChart_le {w : ℂ} (hw : w ∈ topDomain) : ‖topChart w‖ ≤ 3 / 2 :=
  (liftsTo_topChart hw).1

theorem norm_topChart_lt {w : ℂ} (h : 7 / 10 < ‖w‖) (h' : ‖w‖ < 3 / 2) :
    ‖topChart w‖ < 3 / 2 :=
  lt_of_le_of_lt (shearDown_bound (le_max_right (pinchRadius ‖w‖) 1)
    ((norm_pinch h).le.trans (le_max_left _ _)))
    (max_lt ((pinchRadius_lt h').trans_eq pinchRadius_three_halves) (by norm_num))

/-- On the circle of radius `3/2`, below height `-9/10`, the chart is the identity and lifts to
the square. -/
theorem topPoint_topChart_of_norm_eq {i : Fin g} {w : ℂ} (h : ‖w‖ = 3 / 2)
    (h' : w.im < -(9 / 10)) :
    topPoint i (topChart w) = handlePoint i (w.re / 3) (w.im / 3) 0 := by
  have hsq : w.re ^ 2 + w.im ^ 2 = (3 / 2) ^ 2 := by
    rw [← h, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hd : dropAmount (halfChord w.re) w.im = 0 := by
    refine max_eq_left (min_le_of_right_le ?_)
    have hs := sq_halfChord w.re
    rcases le_total 0 (1 - w.re ^ 2) with hX | hX
    · rw [max_eq_right hX] at hs
      nlinarith [halfChord_nonneg w.re]
    · rw [max_eq_left hX, pow_eq_zero_iff two_ne_zero] at hs
      linarith
  have hz : handleLift w = 0 := by
    have hneg : 3 / 4 + √(max 0 (1 / 16 - w.im ^ 2)) + min 0 (8 * (w.im + 3 / 50)) ≤ 0 := by
      rw [max_eq_left (a := (0 : ℝ)) (b := 1 / 16 - w.im ^ 2) (by nlinarith), Real.sqrt_zero]
      linarith [min_le_right 0 (8 * (w.im + 3 / 50))]
    rw [handleLift, shadowWidth, max_eq_left hneg]
    rw [max_eq_left (by nlinarith), Real.sqrt_zero]
  have e : topChart w = w := by
    rw [topChart, pinch_eq_self h]
    exact Complex.ext rfl (by simp [shearDown, hd])
  rw [e, topPoint, hz, zero_div]

/-- **The unit circle goes to the parallel.** -/
theorem topPoint_topChart_circle (i : Fin g) (t : ℝ) :
    topPoint i (topChart (Complex.exp (t * Complex.I))) = parallelPoint i t := by
  rw [topChart, pinch_exp]
  have hre : (Complex.exp (t * Complex.I)).re = Real.cos t := Complex.exp_ofReal_mul_I_re t
  have him : (Complex.exp (t * Complex.I)).im = Real.sin t := Complex.exp_ofReal_mul_I_im t
  have hsq := Real.sin_sq_add_cos_sq t
  have hc : halfChord (Real.cos t) = |Real.sin t| := by
    rw [halfChord, max_eq_right (by nlinarith), ← Real.sqrt_sq_eq_abs]
    congr 1
    linarith
  have e : shearDown (Complex.exp (t * Complex.I)) =
      ⟨Real.cos t, min 0 (Real.sin t)⟩ := by
    refine Complex.ext (by simp [shearDown, hre]) ?_
    show _ - dropAmount (halfChord _) _ = min 0 (Real.sin t)
    rw [hre, him, hc]
    rcases le_total 0 (Real.sin t) with hs | hs
    · rw [abs_of_nonneg hs, min_eq_left hs, dropAmount, min_eq_left (by linarith),
        max_eq_right hs, sub_self]
    · rw [abs_of_nonpos hs, min_eq_right hs, dropAmount, max_eq_left (min_le_of_right_le
        (by linarith)), sub_zero]
  rw [e, topPoint, parallelPoint, handleLift]
  have hz : √(max 0 (shadowWidth (min 0 (Real.sin t)) ^ 2 - Real.cos t ^ 2)) =
      max 0 (Real.sin t) := by
    rcases le_total 0 (Real.sin t) with hs | hs
    · rw [min_eq_left hs, max_eq_right hs]
      have h1 : shadowWidth 0 = 1 := by
        rw [shadowWidth, show (max 0 (1 / 16 - (0 : ℝ) ^ 2)) = (1 / 4) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
        norm_num
      rw [h1, max_eq_right (by nlinarith), show (1 : ℝ) ^ 2 - Real.cos t ^ 2 = Real.sin t ^ 2 by
        linarith, Real.sqrt_sq hs]
    · rw [min_eq_right hs, max_eq_left hs, Real.sqrt_eq_zero (le_max_left _ _), max_eq_left]
      rw [sub_nonpos, sq_le_sq, abs_of_nonneg (le_max_left _ _)]
      refine max_le (abs_nonneg _) ?_
      rcases le_total (-(1 / 4)) (Real.sin t) with h4 | h4
      · have h0 : 0 ≤ 1 / 16 - Real.sin t ^ 2 := by nlinarith
        have hq := Real.sq_sqrt h0
        have hqle : √(1 / 16 - Real.sin t ^ 2) ≤ 1 / 4 := by
          rw [Real.sqrt_le_iff]
          exact ⟨by norm_num, by nlinarith⟩
        rw [max_eq_right h0]
        have : 3 / 4 + √(1 / 16 - Real.sin t ^ 2) ≤ |Real.cos t| := by
          rw [← sq_le_sq₀ (by positivity) (abs_nonneg _), sq_abs]
          nlinarith
        linarith [min_le_left 0 (8 * (Real.sin t + 3 / 50))]
      · rw [max_eq_left (a := (0 : ℝ)) (b := 1 / 16 - Real.sin t ^ 2) (by nlinarith),
          Real.sqrt_zero]
        linarith [min_le_right 0 (8 * (Real.sin t + 3 / 50)), abs_nonneg (Real.cos t)]
  rw [hz]
  rw [← min_div_div_right (by norm_num : (0 : ℝ) ≤ 3) 0, ← max_div_div_right
    (by norm_num : (0 : ℝ) ≤ 3) 0, zero_div]

theorem continuous_shearDown : Continuous shearDown := by
  have : shearDown = fun w : ℂ =>
      (w.re : ℂ) + ((w.im - dropAmount (halfChord w.re) w.im : ℝ) : ℂ) * Complex.I := by
    funext w
    exact Complex.ext (by simp [shearDown]) (by simp [shearDown])
  rw [this]
  simp only [dropAmount, halfChord]
  fun_prop

theorem continuousOn_topChart : ContinuousOn topChart {0}ᶜ := by
  refine continuous_shearDown.comp_continuousOn ?_
  have : ContinuousOn (fun w : ℂ => pinchRadius ‖w‖ / ‖w‖) {0}ᶜ := by
    refine ContinuousOn.div ?_ continuous_norm.continuousOn fun w hw => by simpa using hw
    unfold pinchRadius
    fun_prop
  exact (Complex.continuous_ofReal.comp_continuousOn this).mul continuousOn_id

theorem continuous_topPoint (i : Fin g) : Continuous (topPoint i) := by
  unfold topPoint handlePoint handleLift shadowWidth
  fun_prop

/-! ### The foot and the meridian -/

/-- The tube angle over a point at distance `r` from the centre of the right foot. -/
def climb (r : ℝ) : ℝ :=
  2 * Real.pi * max 0 (1 - 12 * r)

/-- The distance from the core of the point over a point at distance `r` from the centre of the
right foot, divided by `r`. -/
def spread (r : ℝ) : ℝ :=
  max r (1 / 12) / r

/-- The point of the surface over the point `v` measured from the centre of the right foot of
handle `j`: the point itself outside radius `1/12`, a point of the tube inside. -/
def bottomPoint (j : Fin g) (v : ℂ) : Space :=
  handlePoint j ((1 / 4 + spread ‖v‖ * v.re) * Real.cos (climb ‖v‖)) (spread ‖v‖ * v.im)
    ((1 / 4 + spread ‖v‖ * v.re) * Real.sin (climb ‖v‖))

theorem bottomPoint_of_le {j : Fin g} {v : ℂ} (h : 1 / 12 ≤ ‖v‖) :
    bottomPoint j v = handlePoint j (1 / 4 + v.re) v.im 0 := by
  have h0 : climb ‖v‖ = 0 := by
    rw [climb, max_eq_left (by linarith), mul_zero]
  have h1 : spread ‖v‖ = 1 := by
    rw [spread, max_eq_left h, div_self (by linarith)]
  simp [bottomPoint, h0, h1]

theorem climb_spread {v : ℂ} (h : 1 / 24 < ‖v‖) (h' : ‖v‖ < 1 / 12) :
    (0 < climb ‖v‖ ∧ climb ‖v‖ < Real.pi) ∧ 1 / 6 ≤ 1 / 4 + spread ‖v‖ * v.re ∧
      1 / 4 + spread ‖v‖ * v.re ≤ 1 / 3 ∧
      (spread ‖v‖ * v.re) ^ 2 + (spread ‖v‖ * v.im) ^ 2 = (1 / 12) ^ 2 := by
  have hs : spread ‖v‖ * ‖v‖ = 1 / 12 := by
    rw [spread, max_eq_right h'.le, div_mul_cancel₀ _ (by linarith)]
  have hsq : (spread ‖v‖ * v.re) ^ 2 + (spread ‖v‖ * v.im) ^ 2 = (1 / 12) ^ 2 := by
    rw [← hs, mul_pow, mul_pow, mul_pow, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hb := abs_le_of_sq_le_sq' (a := spread ‖v‖ * v.re) (b := 1 / 12)
    (by nlinarith [sq_nonneg (spread ‖v‖ * v.im)]) (by norm_num)
  refine ⟨?_, by linarith [hb.1], by linarith [hb.2], hsq⟩
  rw [climb, max_eq_right (by linarith)]
  constructor <;> nlinarith [Real.pi_pos]

theorem bottomPoint_apply (j : Fin g) (v : ℂ) :
    handleCoord g j (bottomPoint j v) = (1 / 4 + spread ‖v‖ * v.re) * Real.cos (climb ‖v‖) ∧
      bottomPoint j v 1 = spread ‖v‖ * v.im ∧
      bottomPoint j v 2 = (1 / 4 + spread ‖v‖ * v.re) * Real.sin (climb ‖v‖) := by
  refine ⟨?_, rfl, rfl⟩
  rw [bottomPoint, handleCoord_handlePoint, sub_self, add_zero]

/-- The points within `1/12` of the centre of the right foot and off its middle go to the tube. -/
theorem coreDistSq_bottomPoint {j : Fin g} {v : ℂ} (h : 1 / 24 < ‖v‖) (h' : ‖v‖ < 1 / 12) :
    coreDistSq g j (bottomPoint j v) = (1 / 12) ^ 2 := by
  obtain ⟨-, hR0, -, hsq⟩ := climb_spread h h'
  obtain ⟨e0, e1, e2⟩ := bottomPoint_apply j v
  set R := 1 / 4 + spread ‖v‖ * v.re
  have heq : √((R * Real.cos (climb ‖v‖)) ^ 2 + (R * Real.sin (climb ‖v‖)) ^ 2) = R := by
    rw [show (R * Real.cos (climb ‖v‖)) ^ 2 + (R * Real.sin (climb ‖v‖)) ^ 2 = R ^ 2 by
      linear_combination R ^ 2 * Real.sin_sq_add_cos_sq (climb ‖v‖), Real.sqrt_sq (by linarith)]
  rw [coreDistSq, e0, e1, e2, heq]
  linear_combination hsq

/-- The points within `11/50` of the centre of the right foot and off its middle go to the
surface. -/
theorem bottomPoint_mem {j : Fin g} {v : ℂ} (h : 1 / 24 < ‖v‖) (h' : ‖v‖ < 11 / 50) :
    bottomPoint j v ∈ standardSurface g := by
  have hre := abs_le.1 ((Complex.abs_re_le_norm v).trans h'.le)
  have him := abs_le.1 ((Complex.abs_im_le_norm v).trans h'.le)
  rcases lt_or_ge ‖v‖ (1 / 12) with hlt | hge
  · obtain ⟨⟨hu0, hu1⟩, hR0, hR1, hsq⟩ := climb_spread h hlt
    obtain ⟨e0, e1, e2⟩ := bottomPoint_apply j v
    set R := 1 / 4 + spread ‖v‖ * v.re
    have hsin : 0 ≤ Real.sin (climb ‖v‖) := (Real.sin_pos_of_pos_of_lt_pi hu0 hu1).le
    have hi : |handleCoord g j (bottomPoint j v)| < 1 := by
      rw [e0, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ R)]
      nlinarith [Real.abs_cos_le_one (climb ‖v‖), abs_nonneg (Real.cos (climb ‖v‖))]
    have hy : (spread ‖v‖ * v.im) ^ 2 ≤ (1 / 12) ^ 2 := by
      nlinarith [sq_nonneg (spread ‖v‖ * v.re)]
    refine ⟨(abs_zero_lt_one hi).le, ?_, ?_, .inr ⟨j, coreDistSq_bottomPoint h hlt⟩⟩
    · rw [e1]
      exact (abs_le_of_sq_le_sq hy (by norm_num)).trans (by norm_num)
    · rw [e2]
      exact mul_nonneg (by linarith) hsin
  · rw [bottomPoint_of_le hge]
    have hq : handleCoord g j (handlePoint j (1 / 4 + v.re) v.im 0) = 1 / 4 + v.re := by
      rw [handleCoord_handlePoint, sub_self, add_zero]
    have hpos : (0 : ℝ) ≤ 1 / 4 + v.re := by linarith
    have hlt1 : |handleCoord g j (handlePoint j (1 / 4 + v.re) v.im 0)| < 1 / 2 := by
      rw [hq, abs_of_nonneg hpos]
      linarith
    refine ⟨(abs_zero_lt_one (hlt1.trans (by norm_num))).le,
      abs_le.2 ⟨by show -1 ≤ v.im; linarith, by show v.im ≤ 1; linarith⟩, le_rfl,
      .inl ⟨rfl, fun k => ?_⟩⟩
    rcases eq_or_ne k j with rfl | hk
    · show _ ≤ (√(_ ^ 2 + (0 : ℝ) ^ 2) - 1 / 4) ^ 2 + v.im ^ 2
      rw [hq, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hpos, add_sub_cancel_left]
      calc (1 / 12 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by gcongr
        _ = v.re ^ 2 + v.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    · exact (lt_coreDistSq_of_ne hk hlt1).le

/-- **The circle of radius `1/16` about the foot goes to the meridian.** -/
theorem bottomPoint_circle (j : Fin g) (t : ℝ) :
    bottomPoint j ((1 / 16 : ℝ) * Complex.exp (t * Complex.I)) = meridianPoint j t := by
  have hn : ‖((1 / 16 : ℝ) : ℂ) * Complex.exp (t * Complex.I)‖ = 1 / 16 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real]
    norm_num
  have hu : climb (1 / 16) = Real.pi / 2 := by
    rw [climb, max_eq_right (by norm_num)]
    ring
  have hs : spread (1 / 16) = 4 / 3 := by norm_num [spread]
  rw [bottomPoint, meridianPoint, hn, hu, hs, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  ring_nf

/-- Inside radius `1/12` the point is off the square, and determines the point of the plane. -/
theorem bottomPoint_injOn (j : Fin g) :
    InjOn (bottomPoint j) {v : ℂ | 1 / 24 < ‖v‖ ∧ ‖v‖ < 1 / 12} := by
  rintro v ⟨hv, hv'⟩ w ⟨hw, hw'⟩ h
  obtain ⟨⟨a0, a1⟩, aR, -, -⟩ := climb_spread hv hv'
  obtain ⟨⟨b0, b1⟩, bR, -, -⟩ := climb_spread hw hw'
  obtain ⟨x0, x1, x2⟩ := bottomPoint_apply j v
  obtain ⟨y0, y1, y2⟩ := bottomPoint_apply j w
  rw [h] at x0 x1 x2
  have e0 := x0.symm.trans y0
  have e1 := x1.symm.trans y1
  have e2 := x2.symm.trans y2
  set R := 1 / 4 + spread ‖v‖ * v.re
  set S := 1 / 4 + spread ‖w‖ * w.re
  have hRS : R = S := by
    have hsq : R ^ 2 = S ^ 2 := by
      have p := Real.sin_sq_add_cos_sq (climb ‖v‖)
      have q := Real.sin_sq_add_cos_sq (climb ‖w‖)
      calc R ^ 2 = (R * Real.cos (climb ‖v‖)) ^ 2 + (R * Real.sin (climb ‖v‖)) ^ 2 := by
            linear_combination (-(R ^ 2)) * p
        _ = S ^ 2 := by rw [e0, e2]; linear_combination S ^ 2 * q
    exact (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 hsq
  have hc : climb ‖v‖ = climb ‖w‖ := by
    refine Real.injOn_cos ⟨a0.le, a1.le⟩ ⟨b0.le, b1.le⟩ (mul_left_cancel₀ ?_ (hRS ▸ e0))
    linarith
  have hr : ‖v‖ = ‖w‖ := by
    rw [climb, climb, max_eq_right (by linarith), max_eq_right (by linarith)] at hc
    linarith [mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) hc]
  have hs : spread ‖w‖ ≠ 0 :=
    (div_pos (lt_max_of_lt_right (by norm_num)) (by linarith)).ne'
  rw [hr] at e1
  refine Complex.ext (mul_left_cancel₀ hs ?_) (mul_left_cancel₀ hs e1)
  simp only [R, S, hr] at hRS
  linarith

theorem continuousOn_bottomPoint (j : Fin g) : ContinuousOn (bottomPoint j) {0}ᶜ := by
  have hn : ∀ v ∈ ({0}ᶜ : Set ℂ), ‖v‖ ≠ 0 := fun v hv => by simpa using hv
  have hs : ContinuousOn (fun v : ℂ => spread ‖v‖) {0}ᶜ := by
    unfold spread
    exact ContinuousOn.div (by fun_prop) (by fun_prop) hn
  have hu : Continuous fun v : ℂ => climb ‖v‖ := by unfold climb; fun_prop
  have hre : ContinuousOn (fun v : ℂ => 1 / 4 + spread ‖v‖ * v.re) {0}ᶜ := by fun_prop
  have him : ContinuousOn (fun v : ℂ => spread ‖v‖ * v.im) {0}ᶜ := by fun_prop
  have hc : Continuous fun v : ℂ => Real.cos (climb ‖v‖) := Real.continuous_cos.comp hu
  have hsn : Continuous fun v : ℂ => Real.sin (climb ‖v‖) := Real.continuous_sin.comp hu
  have h2 : ContinuousOn (fun v : ℂ => (1 / 4 + spread ‖v‖ * v.re) * Real.sin (climb ‖v‖))
      {0}ᶜ := hre.mul hsn.continuousOn
  have h0 : ContinuousOn (fun v : ℂ => (1 / 4 + spread ‖v‖ * v.re) * Real.cos (climb ‖v‖))
      {0}ᶜ := hre.mul hc.continuousOn
  have h0' : ContinuousOn (fun v : ℂ =>
      2 * (((j : ℕ) : ℝ) + 1 + (1 / 4 + spread ‖v‖ * v.re) * Real.cos (climb ‖v‖)) /
        ((g : ℝ) + 1) - 1) {0}ᶜ :=
    ((continuousOn_const.mul (continuousOn_const.add h0)).div_const _).sub continuousOn_const
  refine (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp_continuousOn
    (continuousOn_pi.2 fun l => ?_)
  fin_cases l
  exacts [h0', him, h2]

end FiniteTypeFoundations.Unfolding
