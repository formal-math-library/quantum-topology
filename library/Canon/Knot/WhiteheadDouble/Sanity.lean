/-
Tests for Whitehead doubles.
-/
import Canon.Knot.WhiteheadDouble
import Canon.Knot.FigureEight
import Canon.Knot.Satellite
import Canon.Lemmas.Knot.SatelliteForm
import Canon.Lemmas.Knot.ClaspUnknot
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.TorusKnotFraming
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubeUniqueIsotopy
import Canon.Lemmas.Knot.WhiteheadSatellite
import Canon.Lemmas.Kirby.TrefoilSphere
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold.Orientation.SphereNeg
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist

/-!
# Tests for `Knot.IsWhiteheadDouble`

The tests follow the definition from the inside out.

* The clasp `Knot.whiteheadClasp b`: its points on the meridian discs, its period, smoothness and
  injectivity, its place in the open solid torus off the core, and its crossings seen along
  `Im w`: there are exactly two, the two turning loops pass once over each other, and both
  crossings are positive for `b = true` and negative for `b = false`
  (`Knot.crossingDet_whiteheadClasp`).  Conjugating the disc coordinate exchanges the two clasps.
* The twist: the `t`-th power of `(θ, w) ↦ (θ, e^{iθ} w)` makes two parallel strands cross `2|t|`
  times in one turn, with crossings of the sign of `t` (`Knot.crossingDet_twist`,
  `Knot.twist_strands_cross_iff`), and the pattern `Knot.whiteheadPattern t b` is the image of
  the clasp; it is again a smooth closed embedded curve in the open solid torus off the core, the
  pattern for `t = 0` is the clasp, and the mirror image of the pattern `(t, b)` is the pattern
  `(-t, !b)`.  The two arms of the pattern over one point of the circle run in opposite
  directions, and wherever they cross the crossing has the sign of `-t`
  (`Knot.crossingDet_whiteheadPattern`).
* Doubles in the 3-sphere: for each orientation of the sphere every knot has a double for each
  `t` and each clasp sign, and any two are isotopic; for the opposite orientation the double is
  the one with the opposite twisting and the other clasp (`Knot.isWhiteheadDouble_neg_iff`), and
  the sphere has no further orientation; the relation depends only on the isotopy classes of the
  two knots; the tube may be any zero-framed orientation-preserving tube, and a tube with
  framing `n` gives the double with `t = n` twists; the `t` turns of the twist may be
  distributed along the circle in any way, for instance over the two parallel strands only
  (`Knot.IsWhiteheadDouble.of_twist_profile`); reversing the companion does nothing, an
  orientation-preserving diffeomorphism of the sphere carries doubles to doubles and an
  orientation-reversing one carries `D_ε(K, t)` to `D_{-ε}(K', -t)`.  For the great circle the
  double is written out in coordinates, and its untwisted doubles are exactly the unknots; the
  left-handed trefoil is not one.  Doubles of torus knots are read off from the standard tube
  around a torus knot.
* Satellites: the clasp is a pattern, so a double of a knotted knot is a satellite of it, and the
  untwisted double of the trefoil is written out in coordinates.
-/

namespace Knot

open scoped Manifold ContDiff
open Metric Real

/-! ### The clasp curve -/

/-- The clasp leaves the meridian disc `θ = 0` at the point `w = 3/4`. -/
theorem whiteheadClasp_zero (b : Bool) : whiteheadClasp b 0 = (0, ((3 / 4 : ℝ) : ℂ)) := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp [whiteheadClasp]
  · simp [whiteheadClasp]
    norm_num
  · simp [whiteheadClasp]

/-- Half a period later the clasp is back on the meridian disc `θ = 0`, at the point
`w = 1/4`. -/
theorem whiteheadClasp_pi (b : Bool) : whiteheadClasp b π = (0, ((1 / 4 : ℝ) : ℂ)) := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp [whiteheadClasp]
  · simp [whiteheadClasp]
    norm_num
  · simp [whiteheadClasp]

/-- The clasp turns back at `θ = 3π/2`, three quarters of the way round the solid torus, at the
point `w = 1/2`. -/
theorem whiteheadClasp_pi_div_two (b : Bool) :
    whiteheadClasp b (π / 2) = (3 * π / 2, ((1 / 2 : ℝ) : ℂ)) := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp [whiteheadClasp]
  · simp [whiteheadClasp]
  · have h : sin (2 * (π / 2)) = 0 := by
      rw [mul_div_cancel₀ π two_ne_zero, sin_pi]
    simp [whiteheadClasp, h]

/-- The clasp turns back a second time at `θ = -3π/2`, three quarters of the way round the solid
torus in the other direction. -/
theorem whiteheadClasp_neg_pi_div_two (b : Bool) :
    whiteheadClasp b (-(π / 2)) = (-(3 * π / 2), ((1 / 2 : ℝ) : ℂ)) := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp [whiteheadClasp]
  · simp [whiteheadClasp]
  · have h : sin (2 * (π / 2)) = 0 := by
      rw [mul_div_cancel₀ π two_ne_zero, sin_pi]
    simp [whiteheadClasp, h]

/-- The height `Im w` of the clasp at `t = π/4` is `1/4` for the clasp `true` and `-1/4` for the
clasp `false`. -/
theorem whiteheadClasp_pi_div_four_im :
    (whiteheadClasp true (π / 4)).2.im = 1 / 4 ∧
      (whiteheadClasp false (π / 4)).2.im = -(1 / 4) := by
  have h : sin (2 * (π / 4)) = 1 := by
    rw [show 2 * (π / 4) = π / 2 by ring, sin_pi_div_two]
  constructor
  · simp [whiteheadClasp, h]
  · simp [whiteheadClasp, h]
    norm_num

/-- The clasp is a closed curve in the coordinates `ℝ × ℂ`: it closes up in the circle coordinate
itself, not only modulo `2π`, so it does not wind around the solid torus. -/
theorem whiteheadClasp_add_two_pi (b : Bool) (t : ℝ) :
    whiteheadClasp b (t + 2 * π) = whiteheadClasp b t := by
  have h : sin (2 * (t + 2 * π)) = sin (2 * t) := by
    rw [show 2 * (t + 2 * π) = 2 * t + 2 * π + 2 * π by ring, sin_add_two_pi, sin_add_two_pi]
  simp only [whiteheadClasp, sin_add_two_pi, cos_add_two_pi, h]

/-- The clasp is a continuous curve. -/
theorem continuous_whiteheadClasp (b : Bool) : Continuous (whiteheadClasp b) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ =>
      (⟨1 / 2 + cos t / 4, (if b then 1 else -1) * sin (2 * t) / 4⟩ : ℂ) :=
    Clasp.contDiff_mk (contDiff_const.add (contDiff_cos.div_const 4))
      ((contDiff_const.mul (contDiff_sin.comp (contDiff_const.mul contDiff_id))).div_const 4)
  exact (continuous_const.mul continuous_sin).prodMk h1.continuous

/-- The circle coordinate of the clasp stays within three quarters of a turn of `θ = 0`. -/
theorem abs_whiteheadClasp_fst_le (b : Bool) (t : ℝ) : |(whiteheadClasp b t).1| ≤ 3 * π / 2 := by
  have h1 := abs_sin_le_one t
  have hπ := pi_pos
  show |3 * π / 2 * sin t| ≤ 3 * π / 2
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * π / 2)]
  nlinarith

/-- The clasp lies in the half `Re w ≥ 1/4` of the disc: it does not turn around the core. -/
theorem whiteheadClasp_re_ge (b : Bool) (t : ℝ) : 1 / 4 ≤ (whiteheadClasp b t).2.re := by
  have h := neg_one_le_cos t
  show 1 / 4 ≤ 1 / 2 + cos t / 4
  linarith

/-- The clasp does not meet the core `w = 0` of the solid torus. -/
theorem whiteheadClasp_snd_ne_zero (b : Bool) (t : ℝ) : (whiteheadClasp b t).2 ≠ 0 := by
  intro h
  have h1 := whiteheadClasp_re_ge b t
  rw [h, Complex.zero_re] at h1
  norm_num at h1

/-- The clasp lies in the open solid torus `|w| < 1`. -/
theorem norm_whiteheadClasp_snd_lt_one (b : Bool) (t : ℝ) : ‖(whiteheadClasp b t).2‖ < 1 := by
  have h1 : ‖(whiteheadClasp b t).2‖ ^ 2 < 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    show (1 / 2 + cos t / 4) * (1 / 2 + cos t / 4) +
      (if b then 1 else -1) * sin (2 * t) / 4 * ((if b then 1 else -1) * sin (2 * t) / 4) < 1 ^ 2
    have hc := cos_le_one t
    have hc' := neg_one_le_cos t
    have hs := sin_sq_le_one (2 * t)
    cases b
    · simp only [Bool.false_eq_true, if_false]
      nlinarith
    · simp only [if_true]
      nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one h1

/-- The clasp is a simple closed curve in the solid torus: two parameters give the same point of
the solid torus, the circle coordinate being read modulo `2π`, only if they differ by a multiple
of the period. -/
theorem whiteheadClasp_injective (b : Bool) {s t : ℝ}
    (hw : (whiteheadClasp b s).2 = (whiteheadClasp b t).2)
    (hθ : ∃ k : ℤ, (whiteheadClasp b s).1 - (whiteheadClasp b t).1 = k * (2 * π)) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  have hπ := pi_pos
  have hre : 1 / 2 + cos s / 4 = 1 / 2 + cos t / 4 := congrArg Complex.re hw
  have him : (if b then 1 else -1) * sin (2 * s) / 4 = (if b then 1 else -1) * sin (2 * t) / 4 :=
    congrArg Complex.im hw
  have hcos : cos s = cos t := by linarith
  have hsin : sin (2 * s) = sin (2 * t) := by
    cases b
    · simp only [Bool.false_eq_true, if_false] at him
      linarith
    · simp only [if_true] at him
      linarith
  exact Clasp.exists_int_of_eq (c := 3 * π / 2) (by positivity) (by linarith) (by linarith [hπ])
    hcos hsin hθ

/-- The clasp is a smooth curve of the coordinates of the solid torus. -/
theorem contDiff_whiteheadClasp (b : Bool) : ContDiff ℝ ∞ (whiteheadClasp b) := by
  unfold whiteheadClasp
  refine ContDiff.prodMk (contDiff_const.mul contDiff_sin) ?_
  refine Clasp.contDiff_mk (contDiff_const.add (contDiff_cos.div_const _)) ?_
  exact (contDiff_const.mul (contDiff_sin.comp (contDiff_const.mul contDiff_id))).div_const _

/-- The two clasps are mirror images of each other in the disc coordinate. -/
theorem whiteheadClasp_not (b : Bool) (t : ℝ) :
    whiteheadClasp (!b) t = ((whiteheadClasp b t).1, (starRingEnd ℂ) (whiteheadClasp b t).2) := by
  refine Prod.ext rfl (Complex.ext rfl ?_)
  cases b
  · simp [whiteheadClasp]
    ring
  · simp [whiteheadClasp]
    ring

/-- Run backwards, the clasp is its image under the half turn `(θ, w) ↦ (-θ, conj w)` of the
solid torus. -/
theorem whiteheadClasp_neg (b : Bool) (t : ℝ) :
    whiteheadClasp b (-t) =
      (-(whiteheadClasp b t).1, (starRingEnd ℂ) (whiteheadClasp b t).2) := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp [whiteheadClasp]
  · simp [whiteheadClasp]
  · simp [whiteheadClasp]
    ring

/-- The clasp meets the meridian disc `θ = 0` of the solid torus exactly at the parameters with
`sin t = 0`, that is twice in each period, at the points `w = 3/4` and `w = 1/4`. -/
theorem whiteheadClasp_fst_eq_int_mul_iff (b : Bool) (t : ℝ) :
    (∃ k : ℤ, (whiteheadClasp b t).1 = k * (2 * π)) ↔ sin t = 0 := by
  have hπ := pi_pos
  constructor
  · rintro ⟨k, hk⟩
    have hk' : 3 * π / 2 * sin t = k * (2 * π) := hk
    have h1 := abs_sin_le_one t
    have h2 : sin t = 4 / 3 * k := by
      field_simp at hk' ⊢
      linarith
    have h3 : |(k : ℝ)| < 1 := by
      have h4 : |4 / 3 * (k : ℝ)| ≤ 1 := h2 ▸ h1
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)] at h4
      linarith
    have h5 : k = 0 := by
      have h6 : |k| < 1 := by exact_mod_cast h3
      exact Int.abs_lt_one_iff.1 h6
    rw [h2, h5]
    simp
  · intro h
    exact ⟨0, by simp [whiteheadClasp, h]⟩

/-- In the projection of the solid torus along the coordinate `Im w`, the clasp crosses itself
only where `|sin s| = 2/3`: if two parameters that are distinct modulo the period lie over the
same point of the annulus with coordinates `(θ mod 2π, Re w)`, then `sin s = ± 2/3` and
`sin t = -sin s`. -/
theorem whiteheadClasp_crossing (b : Bool) {s t : ℝ}
    (hre : (whiteheadClasp b s).2.re = (whiteheadClasp b t).2.re)
    (hθ : ∃ k : ℤ, (whiteheadClasp b s).1 - (whiteheadClasp b t).1 = k * (2 * π))
    (hne : ¬ ∃ k : ℤ, s - t = k * (2 * π)) : |sin s| = 2 / 3 ∧ sin t = -sin s := by
  have hπ := pi_pos
  have hre' : 1 / 2 + cos s / 4 = 1 / 2 + cos t / 4 := hre
  have hcos : cos s = cos t := by linarith
  have hsin : sin t = -sin s := by
    have e1 := sin_sq_add_cos_sq s
    have e2 := sin_sq_add_cos_sq t
    rw [hcos] at e1
    have h0 : (sin s - sin t) * (sin s + sin t) = 0 := by nlinarith
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd (exists_int_sub_eq_of_cos_eq_of_sin_eq hcos (by linarith)) hne
    · linarith
  refine ⟨?_, hsin⟩
  obtain ⟨k, hk⟩ := hθ
  have hk' : 3 * π / 2 * sin s - 3 * π / 2 * sin t = k * (2 * π) := hk
  rw [hsin] at hk'
  have h2 : sin s = 2 / 3 * k := by
    field_simp at hk' ⊢
    linarith
  have h1 := abs_sin_le_one s
  have h3 : |(k : ℝ)| < 2 := by
    have h4 : |2 / 3 * (k : ℝ)| ≤ 1 := h2 ▸ h1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)] at h4
    linarith
  have h5 : |k| < 2 := by exact_mod_cast h3
  have h6 : k ≠ 0 := by
    rintro rfl
    have h7 : sin s = 0 := by simpa using h2
    exact hne (exists_int_sub_eq_of_cos_eq_of_sin_eq hcos (by rw [hsin, h7, neg_zero]))
  have h8 : |k| = 1 := by
    have := abs_pos.2 h6
    omega
  rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
  have h9 : |(k : ℝ)| = 1 := by exact_mod_cast h8
  rw [h9, mul_one]

/-- The two crossings of the clasp: the parameters `arcsin (2/3)` and `-arcsin (2/3)` lie over the
same point of the annulus, the circle coordinates differing by one full turn, and so do the
parameters `π - arcsin (2/3)` and `π + arcsin (2/3)`.  In both pairs the first parameter lies on
the turning loop `0 < t < π` and the second on the turning loop `π < t < 2π`. -/
theorem whiteheadClasp_crossing_points (b : Bool) :
    (whiteheadClasp b (arcsin (2 / 3))).1 - (whiteheadClasp b (-arcsin (2 / 3))).1 = 2 * π ∧
      (whiteheadClasp b (arcsin (2 / 3))).2.re = (whiteheadClasp b (-arcsin (2 / 3))).2.re ∧
      (whiteheadClasp b (π - arcsin (2 / 3))).1 - (whiteheadClasp b (π + arcsin (2 / 3))).1 =
        2 * π ∧
      (whiteheadClasp b (π - arcsin (2 / 3))).2.re =
        (whiteheadClasp b (π + arcsin (2 / 3))).2.re := by
  have hs : sin (arcsin (2 / 3)) = 2 / 3 := sin_arcsin (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 3 * π / 2 * sin (arcsin (2 / 3)) - 3 * π / 2 * sin (-arcsin (2 / 3)) = 2 * π
    rw [sin_neg, hs]
    ring
  · show 1 / 2 + cos (arcsin (2 / 3)) / 4 = 1 / 2 + cos (-arcsin (2 / 3)) / 4
    rw [cos_neg]
  · show 3 * π / 2 * sin (π - arcsin (2 / 3)) - 3 * π / 2 * sin (π + arcsin (2 / 3)) = 2 * π
    rw [sin_pi_sub, sin_add, sin_pi, cos_pi, hs]
    ring
  · show 1 / 2 + cos (π - arcsin (2 / 3)) / 4 = 1 / 2 + cos (π + arcsin (2 / 3)) / 4
    rw [cos_pi_sub, cos_add, sin_pi, cos_pi]
    ring

/-- The two turning loops are clasped: at the two crossings the differences of the heights
`Im w`, taken from the loop `0 < t < π` to the loop `π < t < 2π`, have opposite signs, so each
loop passes once above the other. -/
theorem whiteheadClasp_clasped (b : Bool) :
    ((whiteheadClasp b (arcsin (2 / 3))).2.im - (whiteheadClasp b (-arcsin (2 / 3))).2.im) *
      ((whiteheadClasp b (π - arcsin (2 / 3))).2.im -
        (whiteheadClasp b (π + arcsin (2 / 3))).2.im) < 0 := by
  have hs : sin (arcsin (2 / 3)) = 2 / 3 := sin_arcsin (by norm_num) (by norm_num)
  have hc : 0 < cos (arcsin (2 / 3)) := by
    rw [cos_arcsin]
    exact sqrt_pos.2 (by norm_num)
  have h2 : 0 < sin (2 * arcsin (2 / 3)) := by
    rw [sin_two_mul, hs]
    positivity
  have e1 : sin (2 * -arcsin (2 / 3)) = -sin (2 * arcsin (2 / 3)) := by
    rw [mul_neg, sin_neg]
  have e2 : sin (2 * (π - arcsin (2 / 3))) = -sin (2 * arcsin (2 / 3)) := by
    rw [show 2 * (π - arcsin (2 / 3)) = -(2 * arcsin (2 / 3)) + 2 * π by ring, sin_add_two_pi,
      sin_neg]
  have e3 : sin (2 * (π + arcsin (2 / 3))) = sin (2 * arcsin (2 / 3)) := by
    rw [show 2 * (π + arcsin (2 / 3)) = 2 * arcsin (2 / 3) + 2 * π by ring, sin_add_two_pi]
  show ((if b then 1 else -1) * sin (2 * arcsin (2 / 3)) / 4 -
      (if b then 1 else -1) * sin (2 * -arcsin (2 / 3)) / 4) *
    ((if b then 1 else -1) * sin (2 * (π - arcsin (2 / 3))) / 4 -
      (if b then 1 else -1) * sin (2 * (π + arcsin (2 / 3))) / 4) < 0
  rw [e1, e2, e3]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    nlinarith
  · simp only [if_true]
    nlinarith

/-- The sign of the clasp: for the clasp `true` the loop `0 < t < π` passes above the other loop
at the first crossing and below it at the second; for the clasp `false` it is the other way
round. -/
theorem whiteheadClasp_crossing_heights :
    (whiteheadClasp true (-arcsin (2 / 3))).2.im < (whiteheadClasp true (arcsin (2 / 3))).2.im ∧
      (whiteheadClasp true (π - arcsin (2 / 3))).2.im <
        (whiteheadClasp true (π + arcsin (2 / 3))).2.im ∧
      (whiteheadClasp false (arcsin (2 / 3))).2.im <
        (whiteheadClasp false (-arcsin (2 / 3))).2.im ∧
      (whiteheadClasp false (π + arcsin (2 / 3))).2.im <
        (whiteheadClasp false (π - arcsin (2 / 3))).2.im := by
  have hs : sin (arcsin (2 / 3)) = 2 / 3 := sin_arcsin (by norm_num) (by norm_num)
  have hc : 0 < cos (arcsin (2 / 3)) := by
    rw [cos_arcsin]
    exact sqrt_pos.2 (by norm_num)
  have h2 : 0 < sin (2 * arcsin (2 / 3)) := by
    rw [sin_two_mul, hs]
    positivity
  have e1 : sin (2 * -arcsin (2 / 3)) = -sin (2 * arcsin (2 / 3)) := by
    rw [mul_neg, sin_neg]
  have e2 : sin (2 * (π - arcsin (2 / 3))) = -sin (2 * arcsin (2 / 3)) := by
    rw [show 2 * (π - arcsin (2 / 3)) = -(2 * arcsin (2 / 3)) + 2 * π by ring, sin_add_two_pi,
      sin_neg]
  have e3 : sin (2 * (π + arcsin (2 / 3))) = sin (2 * arcsin (2 / 3)) := by
    rw [show 2 * (π + arcsin (2 / 3)) = 2 * arcsin (2 / 3) + 2 * π by ring, sin_add_two_pi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (if true then 1 else -1) * sin (2 * -arcsin (2 / 3)) / 4 <
      (if true then 1 else -1) * sin (2 * arcsin (2 / 3)) / 4
    rw [e1]
    simp only [if_true]
    linarith
  · show (if true then 1 else -1) * sin (2 * (π - arcsin (2 / 3))) / 4 <
      (if true then 1 else -1) * sin (2 * (π + arcsin (2 / 3))) / 4
    rw [e2, e3]
    simp only [if_true]
    linarith
  · show (if false then 1 else -1) * sin (2 * arcsin (2 / 3)) / 4 <
      (if false then 1 else -1) * sin (2 * -arcsin (2 / 3)) / 4
    rw [e1]
    simp only [Bool.false_eq_true, if_false]
    linarith
  · show (if false then 1 else -1) * sin (2 * (π + arcsin (2 / 3))) / 4 <
      (if false then 1 else -1) * sin (2 * (π - arcsin (2 / 3))) / 4
    rw [e2, e3]
    simp only [Bool.false_eq_true, if_false]
    linarith

/-! ### The sign of the clasp

The sign of a crossing is read from the two velocity vectors and the vector joining the two
points of the crossing.  The coordinates are `θ`, `Re w`, `Im w`, in this order, and the curve is
seen along `Im w`. -/

/-- The sign determinant of a crossing.  Let `c` and `c'` be curves in the coordinates `(θ, w)` of
the solid torus, and let `s` and `s'` be parameters at which `c` and `c'` pass over the same point
of the annulus with coordinates `(θ mod 2π, Re w)`.  In the coordinates `θ`, `Re w`, `Im w` the
vector from `c' s'` to `c s` is `(0, 0, h)`, where `h` is the difference of the heights `Im w`,
and the determinant of the velocity of `c` at `s`, the velocity of `c'` at `s'` and this vector is
`strandCrossingDet c c' s s'`.  It is positive at a positive crossing and negative at a negative one,
for the orientation of the solid torus given by these coordinates; it does not change when the
two strands are exchanged, nor when both are run backwards. -/
noncomputable def strandCrossingDet (c c' : ℝ → ℝ × ℂ) (s s' : ℝ) : ℝ :=
  ((deriv c s).1 * (deriv c' s').2.re - (deriv c s).2.re * (deriv c' s').1) *
    ((c s).2.im - (c' s').2.im)

/-- The sign determinant is the determinant of the matrix whose rows are, in the coordinates `θ`,
`Re w`, `Im w`, the velocity of the first strand, the velocity of the second strand and the
vector from the second strand to the first. -/
theorem crossingDet_eq_det (c c' : ℝ → ℝ × ℂ) (s s' : ℝ) :
    strandCrossingDet c c' s s' = Matrix.det !![(deriv c s).1, (deriv c s).2.re, (deriv c s).2.im;
      (deriv c' s').1, (deriv c' s').2.re, (deriv c' s').2.im;
      0, 0, (c s).2.im - (c' s').2.im] := by
  rw [Matrix.det_fin_three]
  simp [strandCrossingDet]
  ring

/-- The sign determinant does not change when the two strands are exchanged. -/
theorem crossingDet_symm (c c' : ℝ → ℝ × ℂ) (s s' : ℝ) :
    strandCrossingDet c' c s' s = strandCrossingDet c c' s s' := by
  unfold strandCrossingDet
  ring

/-- The standard picture of a positive crossing: seen along `Im w` with `θ` to the right and
`Re w` upwards, the upper strand `s ↦ (s, s + i)` runs from the lower left to the upper right and
the lower strand `s ↦ (-s, s)` from the lower right to the upper left.  Its sign determinant is
`2`. -/
theorem crossingDet_standard :
    strandCrossingDet (fun s : ℝ => (s, (⟨s, 1⟩ : ℂ))) (fun s : ℝ => (-s, (⟨s, 0⟩ : ℂ))) 0 0 = 2 := by
  have h1 : HasDerivAt (fun s : ℝ => (s, (⟨s, 1⟩ : ℂ))) (1, (⟨1, 0⟩ : ℂ)) 0 := by
    have e : (fun s : ℝ => (⟨s, 1⟩ : ℂ)) = fun s : ℝ => (s : ℂ) + Complex.I := by
      funext s
      apply Complex.ext <;> simp
    have h := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).add_const Complex.I
    have e1 : ((⟨1, 0⟩ : ℂ)) = ((1 : ℝ) : ℂ) := by apply Complex.ext <;> simp
    refine (hasDerivAt_id (0 : ℝ)).prodMk ?_
    rw [e, e1]
    exact h
  have h2 : HasDerivAt (fun s : ℝ => (-s, (⟨s, 0⟩ : ℂ))) (-1, (⟨1, 0⟩ : ℂ)) 0 := by
    have e : (fun s : ℝ => (⟨s, 0⟩ : ℂ)) = fun s : ℝ => (s : ℂ) := by
      funext s
      apply Complex.ext <;> simp
    have e1 : ((⟨1, 0⟩ : ℂ)) = ((1 : ℝ) : ℂ) := by apply Complex.ext <;> simp
    refine (hasDerivAt_id (0 : ℝ)).neg.prodMk ?_
    rw [e, e1]
    exact (hasDerivAt_id (0 : ℝ)).ofReal_comp
  unfold strandCrossingDet
  rw [h1.deriv, h2.deriv]
  norm_num

/-- The velocity of the clasp. -/
theorem hasDerivAt_whiteheadClasp (b : Bool) (s : ℝ) :
    HasDerivAt (whiteheadClasp b)
      (3 * π / 2 * cos s, ⟨-(sin s / 4), (if b then 1 else -1) * cos (2 * s) / 2⟩) s := by
  have h1 : HasDerivAt (fun s : ℝ => 3 * π / 2 * sin s) (3 * π / 2 * cos s) s :=
    (hasDerivAt_sin s).const_mul _
  have h2 := Clasp.hasDerivAt_disc (1 / 2) (1 / 4) ((if b then 1 else -1) / 4) s
  have e : whiteheadClasp b = fun s : ℝ => (3 * π / 2 * sin s,
      (⟨1 / 2 + 1 / 4 * cos s, (if b then 1 else -1) / 4 * sin (2 * s)⟩ : ℂ)) := by
    funext x
    refine Prod.ext rfl (Complex.ext ?_ ?_)
    · show 1 / 2 + cos x / 4 = 1 / 2 + 1 / 4 * cos x
      ring
    · show (if b then 1 else -1) * sin (2 * x) / 4 = (if b then 1 else -1) / 4 * sin (2 * x)
      ring
  have e' : ((3 * π / 2 * cos s,
      ⟨-(sin s / 4), (if b then 1 else -1) * cos (2 * s) / 2⟩) : ℝ × ℂ) =
      (3 * π / 2 * cos s, ⟨-(1 / 4 * sin s), (if b then 1 else -1) / 4 * (2 * cos (2 * s))⟩) := by
    refine Prod.ext rfl (Complex.ext ?_ ?_)
    · show -(sin s / 4) = -(1 / 4 * sin s)
      ring
    · show (if b then 1 else -1) * cos (2 * s) / 2 = (if b then 1 else -1) / 4 * (2 * cos (2 * s))
      ring
  rw [e, e']
  exact h1.prodMk h2

/-- **The sign of the clasp.**  At every crossing of the clasp seen along `Im w`, that is, for
any two parameters that are distinct modulo the period and lie over the same point of the annulus
with coordinates `(θ mod 2π, Re w)`, the sign determinant is `5π/27` for the clasp `true` and
`-5π/27` for the clasp `false`: both crossings of the clasp `true` are positive and both
crossings of the clasp `false` are negative. -/
theorem crossingDet_whiteheadClasp (b : Bool) {s s' : ℝ}
    (hre : (whiteheadClasp b s).2.re = (whiteheadClasp b s').2.re)
    (hθ : ∃ k : ℤ, (whiteheadClasp b s).1 - (whiteheadClasp b s').1 = k * (2 * π))
    (hne : ¬ ∃ k : ℤ, s - s' = k * (2 * π)) :
    strandCrossingDet (whiteheadClasp b) (whiteheadClasp b) s s' =
      (if b then 1 else -1) * (5 * π / 27) := by
  obtain ⟨habs, hsin⟩ := whiteheadClasp_crossing b hre hθ hne
  have hre' : 1 / 2 + cos s / 4 = 1 / 2 + cos s' / 4 := hre
  have hcos : cos s' = cos s := by linarith
  have hs2 : sin s ^ 2 = 4 / 9 := by
    rw [← sq_abs, habs]
    norm_num
  have hc2 : cos s ^ 2 = 5 / 9 := by
    have e1 := sin_sq_add_cos_sq s
    linarith
  unfold strandCrossingDet
  rw [(hasDerivAt_whiteheadClasp b s).deriv, (hasDerivAt_whiteheadClasp b s').deriv]
  show (3 * π / 2 * cos s * -(sin s' / 4) - -(sin s / 4) * (3 * π / 2 * cos s')) *
    ((if b then 1 else -1) * sin (2 * s) / 4 - (if b then 1 else -1) * sin (2 * s') / 4) = _
  rw [sin_two_mul, sin_two_mul, hsin, hcos]
  have key : (3 * π / 2 * cos s * -(-sin s / 4) - -(sin s / 4) * (3 * π / 2 * cos s)) *
      ((if b then (1 : ℝ) else -1) * (2 * sin s * cos s) / 4 -
        (if b then 1 else -1) * (2 * -sin s * cos s) / 4) =
      (if b then (1 : ℝ) else -1) * (3 * π / 4) * (sin s ^ 2 * cos s ^ 2) := by ring
  rw [key, hs2, hc2]
  ring

/-- The clasp `true` is the positive clasp and the clasp `false` the negative one: the sign
determinant of every crossing is positive for `true` and negative for `false`. -/
theorem crossingDet_whiteheadClasp_pos_iff (b : Bool) {s s' : ℝ}
    (hre : (whiteheadClasp b s).2.re = (whiteheadClasp b s').2.re)
    (hθ : ∃ k : ℤ, (whiteheadClasp b s).1 - (whiteheadClasp b s').1 = k * (2 * π))
    (hne : ¬ ∃ k : ℤ, s - s' = k * (2 * π)) :
    (0 < strandCrossingDet (whiteheadClasp b) (whiteheadClasp b) s s' ↔ b = true) ∧
      (strandCrossingDet (whiteheadClasp b) (whiteheadClasp b) s s' < 0 ↔ b = false) := by
  have hπ := pi_pos
  rw [crossingDet_whiteheadClasp b hre hθ hne]
  cases b
  · simp only [Bool.false_eq_true, if_false, iff_false, iff_true, not_lt]
    constructor <;> nlinarith
  · simp only [if_true, iff_true, Bool.true_eq_false, iff_false, not_lt]
    constructor <;> nlinarith

/-- A crossing of a curve `c` in the coordinates `(θ, w)` of the solid torus, seen along
`Im w`: two parameters `s` and `s'` that are distinct modulo the period `2π` and at which `c`
passes over the same point of the annulus with coordinates `(θ mod 2π, Re w)`. -/
def IsCrossing (c : ℝ → ℝ × ℂ) (s s' : ℝ) : Prop :=
  (c s).2.re = (c s').2.re ∧ (∃ k : ℤ, (c s).1 - (c s').1 = k * (2 * π)) ∧
    ¬ ∃ k : ℤ, s - s' = k * (2 * π)

/-- The clasp has the two crossings `(arcsin (2/3), -arcsin (2/3))` and
`(π - arcsin (2/3), π + arcsin (2/3))`, both over the point `θ = π` of the circle. -/
theorem isCrossing_whiteheadClasp (b : Bool) :
    IsCrossing (whiteheadClasp b) (arcsin (2 / 3)) (-arcsin (2 / 3)) ∧
      IsCrossing (whiteheadClasp b) (π - arcsin (2 / 3)) (π + arcsin (2 / 3)) := by
  have hπ := pi_pos
  have ha0 : 0 < arcsin (2 / 3) := arcsin_pos.2 (by norm_num)
  have ha1 : arcsin (2 / 3) ≤ π / 2 := arcsin_le_pi_div_two _
  have hne : ∀ k : ℤ, 2 * arcsin (2 / 3) ≠ k * (2 * π) := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by
      by_contra h
      have h' : (k : ℝ) * (2 * π) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)
      linarith
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Int.cast_pos.1 hk0
    nlinarith
  obtain ⟨h1, h2, h3, h4⟩ := whiteheadClasp_crossing_points b
  refine ⟨⟨h2, ⟨1, by rw [h1]; simp⟩, ?_⟩, ⟨h4, ⟨1, by rw [h3]; simp⟩, ?_⟩⟩
  · rintro ⟨k, hk⟩
    exact hne k (by linarith)
  · rintro ⟨k, hk⟩
    refine hne (-k) ?_
    push_cast
    linarith

/-! ### The twisted pattern -/

/-- The velocity of the image of a strand `θ ↦ (θ, w)` under the `t`-th power of the twist. -/
theorem hasDerivAt_twist_strand (t : ℤ) (w : ℂ) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => ((x, Complex.exp (t * x * Complex.I) * w) : ℝ × ℂ))
      (1, Complex.I * (t * (Complex.exp (t * θ * Complex.I) * w))) θ := by
  have h1 : HasDerivAt (fun x : ℝ => (t : ℂ) * (x : ℂ) * Complex.I) ((t : ℂ) * Complex.I) θ := by
    have h := ((hasDerivAt_id θ).ofReal_comp.const_mul (t : ℂ)).mul_const Complex.I
    simpa using h
  have h2 := (h1.cexp).mul_const w
  have e : Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I) * ((t : ℂ) * Complex.I) * w =
      Complex.I * (t * (Complex.exp (t * θ * Complex.I) * w)) := by ring
  rw [e] at h2
  exact (hasDerivAt_id θ).prodMk h2

/-- **The twist is right-handed.**  The `t`-th power of the twist `(θ, w) ↦ (θ, e^{iθ} w)`
carries two strands `θ ↦ (θ, w₁)` and `θ ↦ (θ, w₂)`, which run in the same direction along the
circle, to the strands `θ ↦ (θ, e^{itθ} wⱼ)`.  Wherever these cross, seen along `Im w`, the sign
determinant of the crossing is `t |w₁ - w₂|²`: every crossing is positive when `t > 0` and
negative when `t < 0`. -/
theorem crossingDet_twist (t : ℤ) (w₁ w₂ : ℂ) {θ : ℝ}
    (h : (Complex.exp (t * θ * Complex.I) * w₁).re = (Complex.exp (t * θ * Complex.I) * w₂).re) :
    strandCrossingDet (fun x : ℝ => (x, Complex.exp (t * x * Complex.I) * w₁))
      (fun x : ℝ => (x, Complex.exp (t * x * Complex.I) * w₂)) θ θ = t * ‖w₁ - w₂‖ ^ 2 := by
  set u : ℂ := Complex.exp (t * θ * Complex.I) with hu
  have hu1 : ‖u‖ = 1 := by
    have e : (t : ℂ) * (θ : ℂ) * Complex.I = ((t * θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hu, e, Complex.norm_exp_ofReal_mul_I]
  have hn : ‖w₁ - w₂‖ ^ 2 = ((u * w₁).im - (u * w₂).im) ^ 2 := by
    have e : ‖w₁ - w₂‖ = ‖u * w₁ - u * w₂‖ := by
      rw [← mul_sub, norm_mul, hu1, one_mul]
    rw [e, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, h]
    ring
  unfold strandCrossingDet
  rw [(hasDerivAt_twist_strand t w₁ θ).deriv, (hasDerivAt_twist_strand t w₂ θ).deriv, hn]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_im]
  ring

/-- A full twist has two crossings: under the `t`-th power of the twist, two strands at distinct
real radii cross, seen along `Im w`, exactly over the points `θ` of the circle with
`cos (t θ) = 0`, which are `2 |t|` points of the circle. -/
theorem twist_strands_cross_iff (t : ℤ) {r₁ r₂ : ℝ} (hr : r₁ ≠ r₂) (θ : ℝ) :
    (Complex.exp (t * θ * Complex.I) * r₁).re = (Complex.exp (t * θ * Complex.I) * r₂).re ↔
      cos (t * θ) = 0 := by
  have e : (t : ℂ) * (θ : ℂ) * Complex.I = ((t * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hre : ∀ r : ℝ, (Complex.exp (t * θ * Complex.I) * r).re = cos (t * θ) * r := by
    intro r
    have h1 : Complex.exp (((t * θ : ℝ) : ℂ) * Complex.I) =
        ((cos (t * θ) : ℝ) : ℂ) + ((sin (t * θ) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [e, h1]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre, hre]
  constructor
  · intro h
    have h' : cos (t * θ) * (r₁ - r₂) = 0 := by linarith
    exact (mul_eq_zero.1 h').resolve_right (sub_ne_zero.2 hr)
  · intro h
    rw [h, zero_mul, zero_mul]

/-- Without twists the pattern is the clasp. -/
theorem whiteheadPattern_zero (b : Bool) : whiteheadPattern 0 b = whiteheadClasp b := by
  funext s
  simp [whiteheadPattern]

/-- The untwisted pattern at the parameter `π/4`: the point with `θ = 3π√2/4` and
`w = 1/2 + √2/8 ± i/4`, the sign being `+` for the clasp `true`. -/
theorem whiteheadPattern_zero_pi_div_four (b : Bool) :
    whiteheadPattern 0 b (π / 4) =
      (3 * π * √2 / 4, ⟨1 / 2 + √2 / 8, (if b then 1 else -1) / 4⟩) := by
  have h2 : sin (2 * (π / 4)) = 1 := by
    rw [show 2 * (π / 4) = π / 2 by ring, sin_pi_div_two]
  rw [whiteheadPattern_zero]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · show 3 * π / 2 * sin (π / 4) = 3 * π * √2 / 4
    rw [sin_pi_div_four]
    ring
  · show 1 / 2 + cos (π / 4) / 4 = 1 / 2 + √2 / 8
    rw [cos_pi_div_four]
    ring
  · show (if b then 1 else -1) * sin (2 * (π / 4)) / 4 = (if b then 1 else -1) / 4
    rw [h2, mul_one]

/-- The pattern is the image of the clasp under the twist `Knot.Tube.twistMap t` of `ℝ × ℂ`, the
map by which a tube is twisted `t` times. -/
theorem whiteheadPattern_eq_twistMap (t : ℤ) (b : Bool) (s : ℝ) :
    whiteheadPattern t b s = Tube.twistMap t (whiteheadClasp b s) := rfl

/-- The pattern with `t + 1` twists is the image of the pattern with `t` twists under the twist
`(θ, w) ↦ (θ, e^{iθ} w)`: the patterns are the images of the clasp under the powers of one
twist. -/
theorem whiteheadPattern_add_one (t : ℤ) (b : Bool) (s : ℝ) :
    whiteheadPattern (t + 1) b s = ((whiteheadPattern t b s).1,
      Complex.exp ((whiteheadPattern t b s).1 * Complex.I) * (whiteheadPattern t b s).2) := by
  refine Prod.ext rfl ?_
  show Complex.exp (((t + 1 : ℤ) : ℂ) * ((whiteheadClasp b s).1 : ℂ) * Complex.I) *
      (whiteheadClasp b s).2 = Complex.exp (((whiteheadClasp b s).1 : ℂ) * Complex.I) *
      (Complex.exp ((t : ℂ) * ((whiteheadClasp b s).1 : ℂ) * Complex.I) * (whiteheadClasp b s).2)
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The circle coordinate of the pattern is that of the clasp. -/
theorem whiteheadPattern_fst (t : ℤ) (b : Bool) (s : ℝ) :
    (whiteheadPattern t b s).1 = (whiteheadClasp b s).1 := rfl

/-- The twist does not change the distance to the core. -/
theorem norm_whiteheadPattern_snd (t : ℤ) (b : Bool) (s : ℝ) :
    ‖(whiteheadPattern t b s).2‖ = ‖(whiteheadClasp b s).2‖ := by
  have e : (t : ℂ) * ((whiteheadClasp b s).1 : ℂ) * Complex.I =
      ((t * (whiteheadClasp b s).1 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  show ‖Complex.exp ((t : ℂ) * ((whiteheadClasp b s).1 : ℂ) * Complex.I) *
    (whiteheadClasp b s).2‖ = _
  rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The pattern lies in the open solid torus `|w| < 1`, off the core `w = 0`. -/
theorem whiteheadPattern_snd_mem (t : ℤ) (b : Bool) (s : ℝ) :
    (whiteheadPattern t b s).2 ≠ 0 ∧ ‖(whiteheadPattern t b s).2‖ < 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := norm_whiteheadPattern_snd t b s
    rw [h, norm_zero] at h1
    exact whiteheadClasp_snd_ne_zero b s (norm_eq_zero.1 h1.symm)
  · rw [norm_whiteheadPattern_snd]
    exact norm_whiteheadClasp_snd_lt_one b s

/-- The pattern is a closed curve in the coordinates `ℝ × ℂ`: like the clasp it does not wind
around the solid torus. -/
theorem whiteheadPattern_add_two_pi (t : ℤ) (b : Bool) (s : ℝ) :
    whiteheadPattern t b (s + 2 * π) = whiteheadPattern t b s := by
  unfold whiteheadPattern
  rw [whiteheadClasp_add_two_pi]

/-- The pattern is a smooth curve of the coordinates of the solid torus. -/
theorem contDiff_whiteheadPattern (t : ℤ) (b : Bool) : ContDiff ℝ ∞ (whiteheadPattern t b) :=
  (Tube.contDiff_twistMap t).comp (contDiff_whiteheadClasp b)

/-- The pattern is a simple closed curve in the solid torus: two parameters give the same point of
the solid torus, the circle coordinate being read modulo `2π`, only if they differ by a multiple
of the period. -/
theorem whiteheadPattern_injective (t : ℤ) (b : Bool) {s s' : ℝ}
    (hw : (whiteheadPattern t b s).2 = (whiteheadPattern t b s').2)
    (hθ : ∃ k : ℤ, (whiteheadPattern t b s).1 - (whiteheadPattern t b s').1 = k * (2 * π)) :
    ∃ k : ℤ, s - s' = k * (2 * π) := by
  refine whiteheadClasp_injective b ?_ hθ
  obtain ⟨k, hk⟩ := hθ
  have hk' : (whiteheadClasp b s).1 = (whiteheadClasp b s').1 + k * (2 * π) := by
    have : (whiteheadClasp b s).1 - (whiteheadClasp b s').1 = k * (2 * π) := hk
    linarith
  have hw' : Complex.exp ((t : ℂ) * ((whiteheadClasp b s).1 : ℂ) * Complex.I) *
      (whiteheadClasp b s).2 = Complex.exp ((t : ℂ) * ((whiteheadClasp b s').1 : ℂ) * Complex.I) *
      (whiteheadClasp b s').2 := hw
  have e : (t : ℂ) * ((whiteheadClasp b s).1 : ℂ) * Complex.I =
      (t : ℂ) * ((whiteheadClasp b s').1 : ℂ) * Complex.I +
        ((t * k : ℤ) : ℂ) * (2 * π * Complex.I) := by
    rw [hk']
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one] at hw'
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hw'

/-- The once twisted patterns at the first turning point: the clasp is there at the point
`(3π/2, 1/2)`, which the right-handed twist turns by three quarters of a turn to `(3π/2, -i/2)`
and the left-handed twist to `(3π/2, i/2)`. -/
theorem whiteheadPattern_pi_div_two (b : Bool) :
    whiteheadPattern 1 b (π / 2) = (3 * π / 2, -Complex.I / 2) ∧
      whiteheadPattern (-1) b (π / 2) = (3 * π / 2, Complex.I / 2) := by
  have hc := whiteheadClasp_pi_div_two b
  have h1 : Complex.exp ((3 * π / 2 : ℝ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hcos : cos (3 * π / 2) = 0 := by
      rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
    have hsin : sin (3 * π / 2) = -1 := by
      rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
    rw [hcos, hsin]
    simp
  have h2 : Complex.exp (-((3 * π / 2 : ℝ) * Complex.I)) = Complex.I := by
    rw [Complex.exp_neg, h1, inv_neg, Complex.inv_I, neg_neg]
  constructor
  · refine Prod.ext ?_ ?_
    · rw [whiteheadPattern_fst, hc]
    · show Complex.exp (((1 : ℤ) : ℂ) * ((whiteheadClasp b (π / 2)).1 : ℂ) * Complex.I) *
        (whiteheadClasp b (π / 2)).2 = _
      rw [hc]
      simp only [Int.cast_one, one_mul]
      rw [h1]
      push_cast
      ring
  · refine Prod.ext ?_ ?_
    · rw [whiteheadPattern_fst, hc]
    · show Complex.exp (((-1 : ℤ) : ℂ) * ((whiteheadClasp b (π / 2)).1 : ℂ) * Complex.I) *
        (whiteheadClasp b (π / 2)).2 = _
      rw [hc]
      have e : ((-1 : ℤ) : ℂ) * ((3 * π / 2 : ℝ) : ℂ) * Complex.I =
          -((3 * π / 2 : ℝ) * Complex.I) := by
        push_cast
        ring
      rw [e, h2]
      push_cast
      ring

/-- **The mirror image of a pattern.**  The reflection `(θ, w) ↦ (θ, conj w)` of the solid torus,
which reverses its orientation, carries the `t`-twisted pattern with one clasp to the
`(-t)`-twisted pattern with the other clasp: it changes the sign of the clasp and the handedness
of the twists. -/
theorem whiteheadPattern_neg_not (t : ℤ) (b : Bool) (s : ℝ) :
    whiteheadPattern (-t) (!b) s =
      ((whiteheadPattern t b s).1, (starRingEnd ℂ) (whiteheadPattern t b s).2) := by
  refine Prod.ext ?_ ?_
  · rw [whiteheadPattern_fst, whiteheadPattern_fst, whiteheadClasp_not]
  · show Complex.exp (((-t : ℤ) : ℂ) * ((whiteheadClasp (!b) s).1 : ℂ) * Complex.I) *
        (whiteheadClasp (!b) s).2 =
      (starRingEnd ℂ) (Complex.exp ((t : ℂ) * ((whiteheadClasp b s).1 : ℂ) * Complex.I) *
        (whiteheadClasp b s).2)
    rw [whiteheadClasp_not, map_mul, ← Complex.exp_conj]
    congr 2
    simp

/-- **The pattern run backwards.**  Run backwards, the pattern is its image under the half turn
`(θ, w) ↦ (-θ, conj w)` of the solid torus, which preserves the orientation of the solid torus
and reverses the direction of its core: neither the sign of the clasp nor the handedness of the
twists depends on a direction of the pattern. -/
theorem whiteheadPattern_neg (t : ℤ) (b : Bool) (s : ℝ) :
    whiteheadPattern t b (-s) =
      (-(whiteheadPattern t b s).1, (starRingEnd ℂ) (whiteheadPattern t b s).2) := by
  refine Prod.ext ?_ ?_
  · rw [whiteheadPattern_fst, whiteheadPattern_fst, whiteheadClasp_neg]
  · show Complex.exp ((t : ℂ) * ((whiteheadClasp b (-s)).1 : ℂ) * Complex.I) *
        (whiteheadClasp b (-s)).2 =
      (starRingEnd ℂ) (Complex.exp ((t : ℂ) * ((whiteheadClasp b s).1 : ℂ) * Complex.I) *
        (whiteheadClasp b s).2)
    rw [whiteheadClasp_neg, map_mul, ← Complex.exp_conj]
    congr 2
    simp

/-- The twisted pattern in real coordinates: the point `x + iy` of the clasp, with
`x = 1/2 + cos s / 4` and `y = ± sin (2s) / 4`, turned by the angle `tθ`, where
`θ = (3π/2) sin s`. -/
theorem whiteheadPattern_eq (t : ℤ) (b : Bool) :
    whiteheadPattern t b = fun s : ℝ => (3 * π / 2 * sin s,
      (⟨cos (t * (3 * π / 2 * sin s)) * (1 / 2 + cos s / 4) -
          sin (t * (3 * π / 2 * sin s)) * ((if b then 1 else -1) * sin (2 * s) / 4),
        sin (t * (3 * π / 2 * sin s)) * (1 / 2 + cos s / 4) +
          cos (t * (3 * π / 2 * sin s)) * ((if b then 1 else -1) * sin (2 * s) / 4)⟩ : ℂ)) := by
  funext s
  have e : (t : ℂ) * ((3 * π / 2 * sin s : ℝ) : ℂ) * Complex.I =
      ((t * (3 * π / 2 * sin s) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h1 : Complex.exp (((t * (3 * π / 2 * sin s) : ℝ) : ℂ) * Complex.I) =
      ((cos (t * (3 * π / 2 * sin s)) : ℝ) : ℂ) +
        ((sin (t * (3 * π / 2 * sin s)) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  refine Prod.ext rfl (Complex.ext ?_ ?_)
  · show (Complex.exp ((t : ℂ) * ((3 * π / 2 * sin s : ℝ) : ℂ) * Complex.I) *
      (⟨1 / 2 + cos s / 4, (if b then 1 else -1) * sin (2 * s) / 4⟩ : ℂ)).re = _
    rw [e, h1]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  · show (Complex.exp ((t : ℂ) * ((3 * π / 2 * sin s : ℝ) : ℂ) * Complex.I) *
      (⟨1 / 2 + cos s / 4, (if b then 1 else -1) * sin (2 * s) / 4⟩ : ℂ)).im = _
    rw [e, h1]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring

/-- The velocity of the twisted pattern: its circle coordinate and the real part of its disc
coordinate. -/
theorem deriv_whiteheadPattern (t : ℤ) (b : Bool) (s : ℝ) :
    (deriv (whiteheadPattern t b) s).1 = 3 * π / 2 * cos s ∧
      (deriv (whiteheadPattern t b) s).2.re =
        -sin (t * (3 * π / 2 * sin s)) * (t * (3 * π / 2 * cos s)) * (1 / 2 + cos s / 4) +
          cos (t * (3 * π / 2 * sin s)) * (-sin s / 4) -
          (cos (t * (3 * π / 2 * sin s)) * (t * (3 * π / 2 * cos s)) *
              ((if b then 1 else -1) * sin (2 * s) / 4) +
            sin (t * (3 * π / 2 * sin s)) * ((if b then 1 else -1) * (2 * cos (2 * s)) / 4)) := by
  have hθ : HasDerivAt (fun s : ℝ => (t : ℝ) * (3 * π / 2 * sin s))
      ((t : ℝ) * (3 * π / 2 * cos s)) s := ((hasDerivAt_sin s).const_mul _).const_mul _
  have hx : HasDerivAt (fun s : ℝ => 1 / 2 + cos s / 4) (-sin s / 4) s :=
    ((hasDerivAt_cos s).div_const 4).const_add _
  have hy : HasDerivAt (fun s : ℝ => (if b then 1 else -1) * sin (2 * s) / 4)
      ((if b then 1 else -1) * (2 * cos (2 * s)) / 4) s :=
    ((hasDerivAt_sin_mul 2 s).const_mul _).div_const 4
  have h := ((hasDerivAt_sin s).const_mul (3 * π / 2)).prodMk
    (Clasp.hasDerivAt_mk ((hθ.cos.fun_mul hx).fun_sub (hθ.sin.fun_mul hy))
      ((hθ.sin.fun_mul hx).fun_add (hθ.cos.fun_mul hy)))
  rw [whiteheadPattern_eq, h.deriv]
  exact ⟨rfl, rfl⟩

/-- The parameters `s` and `π - s` lie over the same point `θ = (3π/2) sin s` of the circle, on
two arms of the pattern.  Seen along `Im w`, the two arms cross there exactly when `s` is not a
turning point, `cos s ≠ 0`, and `cos (tθ) = ± 2 sin s sin (tθ)`, with the sign `+` for the clasp
`true`. -/
theorem isCrossing_whiteheadPattern_iff (t : ℤ) (b : Bool) (s : ℝ) :
    IsCrossing (whiteheadPattern t b) s (π - s) ↔ cos s ≠ 0 ∧
      cos (t * (3 * π / 2 * sin s)) =
        2 * (if b then 1 else -1) * sin s * sin (t * (3 * π / 2 * sin s)) := by
  have h2 : sin (2 * (π - s)) = -sin (2 * s) := by
    rw [show 2 * (π - s) = 2 * π - 2 * s by ring, sin_two_pi_sub]
  have hre : (whiteheadPattern t b s).2.re = (whiteheadPattern t b (π - s)).2.re ↔
      cos s * (cos (t * (3 * π / 2 * sin s)) -
        2 * (if b then 1 else -1) * sin s * sin (t * (3 * π / 2 * sin s))) = 0 := by
    rw [whiteheadPattern_eq]
    show cos (t * (3 * π / 2 * sin s)) * (1 / 2 + cos s / 4) -
        sin (t * (3 * π / 2 * sin s)) * ((if b then 1 else -1) * sin (2 * s) / 4) =
      cos (t * (3 * π / 2 * sin (π - s))) * (1 / 2 + cos (π - s) / 4) -
        sin (t * (3 * π / 2 * sin (π - s))) * ((if b then 1 else -1) * sin (2 * (π - s)) / 4) ↔
      _
    rw [sin_pi_sub, cos_pi_sub, h2, sin_two_mul]
    constructor
    · intro h
      linear_combination 2 * h
    · intro h
      linear_combination (1 / 2 : ℝ) * h
  have hne : (¬ ∃ k : ℤ, s - (π - s) = k * (2 * π)) ↔ cos s ≠ 0 := by
    rw [not_iff_not, cos_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [hk]; ring⟩
  unfold IsCrossing
  rw [hre, hne]
  constructor
  · rintro ⟨h, -, hc⟩
    have h4 := (mul_eq_zero.1 h).resolve_left hc
    exact ⟨hc, by linarith⟩
  · rintro ⟨hc, h⟩
    refine ⟨by rw [h]; ring, ⟨0, ?_⟩, hc⟩
    show (whiteheadClasp b s).1 - (whiteheadClasp b (π - s)).1 = ((0 : ℤ) : ℝ) * (2 * π)
    simp [whiteheadClasp]

/-- For one twist and the clasp `false` the two arms of the pattern cross over the point
`θ = 3π/4` of the circle, at the parameters `π/6` and `π - π/6`. -/
theorem isCrossing_whiteheadPattern_one_false :
    IsCrossing (whiteheadPattern 1 false) (π / 6) (π - π / 6) := by
  have h1 : cos ((1 : ℤ) * (3 * π / 2 * sin (π / 6))) = -(√2 / 2) := by
    rw [sin_pi_div_six, show ((1 : ℤ) : ℝ) * (3 * π / 2 * (1 / 2)) = π - π / 4 by push_cast; ring,
      cos_pi_sub, cos_pi_div_four]
  have h2 : sin ((1 : ℤ) * (3 * π / 2 * sin (π / 6))) = √2 / 2 := by
    rw [sin_pi_div_six, show ((1 : ℤ) : ℝ) * (3 * π / 2 * (1 / 2)) = π - π / 4 by push_cast; ring,
      sin_pi_sub, sin_pi_div_four]
  refine (isCrossing_whiteheadPattern_iff 1 false (π / 6)).2 ⟨?_, ?_⟩
  · rw [cos_pi_div_six]
    positivity
  · rw [h1, h2, sin_pi_div_six]
    simp

/-- **The sign of the twist crossings of the pattern.**  The parameters `s` and `π - s` lie over
the same point `θ = (3π/2) sin s` of the circle, on two arms of the pattern that run in opposite
directions.  Where these two arms cross, seen along `Im w`, the sign determinant is
`-sin² (tθ) cos⁴ s (1 + 4 sin² s) (t (9π²/16) (1 + 4 sin² s) ± 3π/4)`, with the sign `+` for the
clasp `true`, and `sin (tθ)` is not zero. -/
theorem crossingDet_whiteheadPattern (t : ℤ) (b : Bool) {s : ℝ}
    (h : IsCrossing (whiteheadPattern t b) s (π - s)) :
    strandCrossingDet (whiteheadPattern t b) (whiteheadPattern t b) s (π - s) =
        -(sin (t * (3 * π / 2 * sin s)) ^ 2 * cos s ^ 4 * (1 + 4 * sin s ^ 2) *
          (t * (9 * π ^ 2 / 16) * (1 + 4 * sin s ^ 2) + (if b then 1 else -1) * (3 * π / 4))) ∧
      sin (t * (3 * π / 2 * sin s)) ≠ 0 := by
  obtain ⟨-, hC⟩ := (isCrossing_whiteheadPattern_iff t b s).1 h
  have h2 : sin (2 * (π - s)) = -sin (2 * s) := by
    rw [show 2 * (π - s) = 2 * π - 2 * s by ring, sin_two_pi_sub]
  have h2' : cos (2 * (π - s)) = cos (2 * s) := by
    rw [show 2 * (π - s) = 2 * π - 2 * s by ring, cos_two_pi_sub]
  have hS : sin (t * (3 * π / 2 * sin s)) ≠ 0 := by
    intro h0
    have h5 := sin_sq_add_cos_sq (t * (3 * π / 2 * sin s))
    rw [hC, h0] at h5
    norm_num at h5
  refine ⟨?_, hS⟩
  obtain ⟨d1, d2⟩ := deriv_whiteheadPattern t b s
  obtain ⟨d1', d2'⟩ := deriv_whiteheadPattern t b (π - s)
  unfold strandCrossingDet
  rw [d1, d2, d1', d2', whiteheadPattern_eq]
  show (3 * π / 2 * cos s * _ - _ * (3 * π / 2 * cos (π - s))) *
    (sin (t * (3 * π / 2 * sin s)) * (1 / 2 + cos s / 4) +
        cos (t * (3 * π / 2 * sin s)) * ((if b then 1 else -1) * sin (2 * s) / 4) -
      (sin (t * (3 * π / 2 * sin (π - s))) * (1 / 2 + cos (π - s) / 4) +
        cos (t * (3 * π / 2 * sin (π - s))) *
          ((if b then 1 else -1) * sin (2 * (π - s)) / 4))) = _
  rw [sin_pi_sub, cos_pi_sub, h2, h2', sin_two_mul, cos_two_mul', hC]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    ring
  · simp only [if_true]
    ring

/-- **The twist is right-handed, seen on the pattern.**  Where the two arms of the pattern over
the same point of the circle cross, the crossing is negative when `t > 0` and positive when
`t < 0`: the two arms run in opposite directions, and a right-handed twist makes two such strands
cross negatively. -/
theorem crossingDet_whiteheadPattern_sign (t : ℤ) (b : Bool) {s : ℝ}
    (h : IsCrossing (whiteheadPattern t b) s (π - s)) :
    (0 < t → strandCrossingDet (whiteheadPattern t b) (whiteheadPattern t b) s (π - s) < 0) ∧
      (t < 0 → 0 < strandCrossingDet (whiteheadPattern t b) (whiteheadPattern t b) s (π - s)) := by
  obtain ⟨e, hS⟩ := crossingDet_whiteheadPattern t b h
  have hc := ((isCrossing_whiteheadPattern_iff t b s).1 h).1
  have hπ := pi_gt_three
  have hp : 0 < sin (t * (3 * π / 2 * sin s)) ^ 2 * cos s ^ 4 * (1 + 4 * sin s ^ 2) := by
    have h1 : 0 < sin (t * (3 * π / 2 * sin s)) ^ 2 := by positivity
    have h2 : 0 < cos s ^ 4 := by positivity
    positivity
  have hε : |(if b then (1 : ℝ) else -1) * (3 * π / 4)| = 3 * π / 4 := by
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [abs_of_neg (by linarith)]
      ring
    · simp only [if_true]
      rw [abs_of_pos (by linarith)]
      ring
  have hε' := abs_le.1 hε.le
  have hq : 3 * π / 4 < 9 * π ^ 2 / 16 * (1 + 4 * sin s ^ 2) := by
    nlinarith [sq_nonneg (sin s)]
  rw [e]
  constructor
  · intro ht
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hb : 0 < t * (9 * π ^ 2 / 16) * (1 + 4 * sin s ^ 2) +
        (if b then 1 else -1) * (3 * π / 4) := by
      nlinarith [hε'.1]
    nlinarith
  · intro ht
    have ht1 : (t : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt ht
    have hb : t * (9 * π ^ 2 / 16) * (1 + 4 * sin s ^ 2) +
        (if b then 1 else -1) * (3 * π / 4) < 0 := by
      nlinarith [hε'.2]
    nlinarith

/-! ### Patterns inside a tube -/

section Tubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Link (𝓡 3) M 1}

/-- Every tube around a knot carries the clasp to a knot, for both clasps. -/
theorem Tube.exists_eq_whiteheadClasp (T : Tube K) (b : Bool) :
    ∃ D : Link (𝓡 3) M 1, ∀ t, D 0 t = T 0 (whiteheadClasp b t) := by
  have hπ := pi_pos
  refine ⟨T.claspKnot 0 (3 * π / 2) (1 / 2) (1 / 4) ((if b then 1 else -1) / 4) (by positivity)
    (by linarith) (by linarith) (by norm_num) (by cases b <;> norm_num), fun t => ?_⟩
  rw [Tube.claspKnot_apply]
  congr 2
  refine Complex.ext ?_ ?_
  · show 1 / 2 + 1 / 4 * cos t = 1 / 2 + cos t / 4
    ring
  · show (if b then 1 else -1) / 4 * sin (2 * t) = (if b then 1 else -1) * sin (2 * t) / 4
    ring

/-- The tube twisted `t` times carries the clasp to the image of the `t`-twisted pattern under
the tube itself. -/
theorem Tube.twist_whiteheadClasp (T : Tube K) (t : ℤ) (b : Bool) (s : ℝ) :
    (T.twist fun _ => t) 0 (whiteheadClasp b s) = T 0 (whiteheadPattern t b s) := rfl

/-- Every tube around a knot carries every twisted pattern to a knot. -/
theorem Tube.exists_eq_whiteheadPattern (T : Tube K) (t : ℤ) (b : Bool) :
    ∃ D : Link (𝓡 3) M 1, ∀ s, D 0 s = T 0 (whiteheadPattern t b s) :=
  (T.twist fun _ => t).exists_eq_whiteheadClasp b

/-- The image of a pattern under a tube around `K` does not meet `K`. -/
theorem Tube.whiteheadPattern_ne (T : Tube K) (t : ℤ) (b : Bool) (s s' : ℝ) :
    T 0 (whiteheadPattern t b s) ≠ K 0 s' := by
  intro h
  rw [← T.core 0 s'] at h
  exact (whiteheadPattern_snd_mem t b s).1 (T.injective h).2.1

/-- The conjugate tube `(θ, w) ↦ T (θ, conj w)` carries each clasp to the image of the other
clasp under `T`. -/
theorem Tube.conj_whiteheadClasp (T : Tube K) (b : Bool) (t : ℝ) :
    T.conj 0 (whiteheadClasp b t) = T 0 (whiteheadClasp (!b) t) := by
  rw [whiteheadClasp_not]
  rfl

/-- The conjugate tube `(θ, w) ↦ T (θ, conj w)` carries the `t`-twisted pattern with one clasp
to the image under `T` of the `(-t)`-twisted pattern with the other clasp. -/
theorem Tube.conj_whiteheadPattern (T : Tube K) (t : ℤ) (b : Bool) (s : ℝ) :
    T.conj 0 (whiteheadPattern t b s) = T 0 (whiteheadPattern (-t) (!b) s) := by
  rw [whiteheadPattern_neg_not]
  rfl

/-- The tube `(θ, w) ↦ T (-θ, conj w)` of the reversed knot carries the pattern to the image of
the pattern under `T`, run backwards. -/
theorem Tube.rev_whiteheadPattern (T : Tube K) (t : ℤ) (b : Bool) (s : ℝ) :
    T.rev 0 (whiteheadPattern t b s) = T 0 (whiteheadPattern t b (-s)) := by
  rw [whiteheadPattern_neg]
  rfl

/-- The clasp rotated by a profile: for a smooth function `ψ` with `ψ (θ + 2π) = ψ θ + 2πt`, the
image of the clasp under `(θ, w) ↦ (θ, e^{iψ(θ)} w)` is carried by a tube to a knot. -/
theorem Tube.exists_eq_whiteheadClasp_profile (T : Tube K) (t : ℤ) (b : Bool) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hper : ∀ θ, ψ (θ + 2 * π) = ψ θ + t * (2 * π)) :
    ∃ D : Link (𝓡 3) M 1, ∀ s, D 0 s = T 0 ((whiteheadClasp b s).1,
      Complex.exp (ψ (whiteheadClasp b s).1 * Complex.I) * (whiteheadClasp b s).2) := by
  have hg : Function.Periodic (fun θ => ψ θ - t * θ) (2 * π) := fun θ => by
    show ψ (θ + 2 * π) - t * (θ + 2 * π) = ψ θ - t * θ
    rw [hper]
    ring
  have hperk : ∀ (k : ℤ) (θ : ℝ), ψ (θ + k * (2 * π)) = ψ θ + (t * k : ℤ) * (2 * π) := by
    intro k θ
    have h : ψ (θ + k * (2 * π)) - t * (θ + k * (2 * π)) = ψ θ - t * θ := hg.int_mul k θ
    push_cast
    linarith
  have hdψ : ∀ θ, HasDerivAt ψ (deriv ψ θ) θ := fun θ =>
    ((hψ.differentiable (by simp)) θ).hasDerivAt
  have hc := contDiff_whiteheadClasp b
  have hc1 : ContDiff ℝ ∞ fun s => (whiteheadClasp b s).1 := contDiff_fst.comp hc
  have hc2 : ContDiff ℝ ∞ fun s => (whiteheadClasp b s).2 := contDiff_snd.comp hc
  have hd1 : ∀ s, HasDerivAt (fun s => (whiteheadClasp b s).1) (3 * π / 2 * cos s) s := fun s =>
    (hasDerivAt_sin s).const_mul _
  have hd2 : ∀ s, HasDerivAt (fun s => (whiteheadClasp b s).2)
      (⟨-(sin s / 4), (if b then 1 else -1) * cos (2 * s) / 2⟩ : ℂ) s := fun s =>
    (hasDerivAt_whiteheadClasp b s).snd
  refine ⟨T.curve 0 (fun s => (whiteheadClasp b s).1)
    (fun s => Complex.exp (ψ (whiteheadClasp b s).1 * Complex.I) * (whiteheadClasp b s).2) 0
    (fun s => 3 * π / 2 * cos s)
    (fun s => Complex.exp (ψ (whiteheadClasp b s).1 * Complex.I) *
        (((deriv ψ (whiteheadClasp b s).1 * (3 * π / 2 * cos s) : ℝ) : ℂ) * Complex.I) *
        (whiteheadClasp b s).2 +
      Complex.exp (ψ (whiteheadClasp b s).1 * Complex.I) *
        (⟨-(sin s / 4), (if b then 1 else -1) * cos (2 * s) / 2⟩ : ℂ))
    hc1 ?_ ?_ ?_ hd1 ?_ ?_ ?_, fun s => rfl⟩
  · refine ContDiff.mul ?_ hc2
    refine (Complex.contDiff_exp.restrict_scalars ℝ (𝕜' := ℂ)).comp ?_
    exact (Complex.ofRealCLM.contDiff.comp (hψ.comp hc1)).mul contDiff_const
  · intro s
    rw [whiteheadClasp_add_two_pi]
    simp
  · intro s
    rw [whiteheadClasp_add_two_pi]
  · intro s
    have h1 : HasDerivAt (fun s => ψ (whiteheadClasp b s).1)
        (deriv ψ (whiteheadClasp b s).1 * (3 * π / 2 * cos s)) s :=
      (hdψ _).comp s (hd1 s)
    have h2 := ((h1.ofReal_comp).mul_const Complex.I).cexp
    exact h2.mul (hd2 s)
  · intro s
    by_cases h0 : 3 * π / 2 * cos s = 0
    · right
      have hw : (⟨-(sin s / 4), (if b then 1 else -1) * cos (2 * s) / 2⟩ : ℂ) ≠ 0 := by
        intro h
        have hπ := pi_pos
        have hcos : cos s = 0 := by
          rcases mul_eq_zero.1 h0 with h' | h'
          · linarith
          · exact h'
        have h1 : -(sin s / 4) = 0 := congrArg Complex.re h
        have e := sin_sq_add_cos_sq s
        have h2 : sin s = 0 := by linarith
        rw [hcos, h2] at e
        norm_num at e
      rw [h0]
      simp only [mul_zero, Complex.ofReal_zero, zero_mul, zero_add]
      exact mul_ne_zero (Complex.exp_ne_zero _) hw
    · exact Or.inl h0
  · intro s s' h2 h1
    refine whiteheadClasp_injective b ?_ h1
    obtain ⟨k, hk⟩ := h1
    have e : (whiteheadClasp b s).1 = (whiteheadClasp b s').1 + k * (2 * π) := by linarith
    have e2 : Complex.exp (ψ (whiteheadClasp b s).1 * Complex.I) =
        Complex.exp (ψ (whiteheadClasp b s').1 * Complex.I) := by
      rw [e, hperk]
      have e3 : ((ψ (whiteheadClasp b s').1 + ((t * k : ℤ) : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I =
          (ψ (whiteheadClasp b s').1 : ℂ) * Complex.I +
            ((t * k : ℤ) : ℂ) * (2 * π * Complex.I) := by
        push_cast
        ring
      rw [e3, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have h3 : Complex.exp (ψ (whiteheadClasp b s).1 * Complex.I) * (whiteheadClasp b s).2 =
        Complex.exp (ψ (whiteheadClasp b s').1 * Complex.I) * (whiteheadClasp b s').2 := h2
    rw [e2] at h3
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) h3

/-- Two profiles with the same number of turns give isotopic knots: the profiles are joined by a
straight line, along which the rotated clasp stays an embedded curve of the tube. -/
theorem Tube.isotopic_whiteheadClasp_profile (T : Tube K) (t : ℤ) (b : Bool) {ψ ψ' : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hper : ∀ θ, ψ (θ + 2 * π) = ψ θ + t * (2 * π))
    (hψ' : ContDiff ℝ ∞ ψ') (hper' : ∀ θ, ψ' (θ + 2 * π) = ψ' θ + t * (2 * π))
    {D D' : Link (𝓡 3) M 1}
    (hD : ∀ s, D 0 s = T 0 ((whiteheadClasp b s).1,
      Complex.exp (ψ (whiteheadClasp b s).1 * Complex.I) * (whiteheadClasp b s).2))
    (hD' : ∀ s, D' 0 s = T 0 ((whiteheadClasp b s).1,
      Complex.exp (ψ' (whiteheadClasp b s).1 * Complex.I) * (whiteheadClasp b s).2)) :
    D.IsotopicB D' := by
  have hsm : ∀ u : ℝ, ContDiff ℝ ∞ fun θ => ψ θ + u * (ψ' θ - ψ θ) := fun u =>
    hψ.add (contDiff_const.mul (hψ'.sub hψ))
  have hpr : ∀ (u : ℝ) (θ : ℝ), ψ (θ + 2 * π) + u * (ψ' (θ + 2 * π) - ψ (θ + 2 * π)) =
      ψ θ + u * (ψ' θ - ψ θ) + t * (2 * π) := fun u θ => by
    rw [hper, hper']
    ring
  choose F hF using fun u : ℝ => T.exists_eq_whiteheadClasp_profile t b (hsm u) (hpr u)
  have hc := contDiff_whiteheadClasp b
  have hfam : Link.IsSmoothFamily F := by
    refine T.isSmoothFamily_of_curves 0 F (fun _ s => (whiteheadClasp b s).1)
      (fun u s => Complex.exp (((ψ (whiteheadClasp b s).1 +
        u * (ψ' (whiteheadClasp b s).1 - ψ (whiteheadClasp b s).1) : ℝ) : ℂ) * Complex.I) *
        (whiteheadClasp b s).2) ?_ ?_ hF
    · exact contDiff_fst.comp (hc.comp contDiff_snd)
    · have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => (whiteheadClasp b x.2).1 :=
        contDiff_fst.comp (hc.comp contDiff_snd)
      have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => (whiteheadClasp b x.2).2 :=
        contDiff_snd.comp (hc.comp contDiff_snd)
      refine ContDiff.mul ?_ h2
      refine (Complex.contDiff_exp.restrict_scalars ℝ (𝕜' := ℂ)).comp ?_
      refine (Complex.ofRealCLM.contDiff.comp ?_).mul contDiff_const
      exact (hψ.comp h1).add (contDiff_fst.mul ((hψ'.comp h1).sub (hψ.comp h1)))
  have h0 : D = F 0 := by
    refine Link.ext fun i s => ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hD, hF]
    simp
  have h1 : D' = F 1 := by
    refine Link.ext fun i s => ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hD', hF]
    simp
  rw [h0, h1]
  exact Link.isotopic_of_isSmoothFamily hfam 0 1

end Tubes

/-! ### Doubles in the 3-sphere

The orientation `o` of the sphere is arbitrary in the general laws, and the standard orientation
`Manifold.sphereOrientation 3` in the examples.  The knots of the examples are given by their
parametrizations in the unit sphere of `ℝ⁴ = ℂ²`: the great circle `s ↦ (cos s, sin s, 0, 0)`,
an unknot, and further down the trefoil `s ↦ (e^{3is}, e^{2is}) / √2`, the torus knot `T(2, 3)`
on the Clifford torus. -/

section Sphere

variable {o o' : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {K K' D D' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {t : ℤ} {b : Bool}

/-- The image of the `t`-twisted pattern under a zero-framed tube around `K` that preserves
orientation is the `t`-twisted Whitehead double of `K`. -/
theorem IsWhiteheadDouble.of_tube (T : Tube K) (hT : T.IsZeroFramed)
    (ho : T.PreservesOrientation o)
    (hD : ∀ s, D 0 s = T 0 (whiteheadPattern t b s)) : IsWhiteheadDouble o K t b D :=
  ⟨T, hT, ho, D, hD, Link.IsotopicB.refl D⟩

/-- **Every knot of the 3-sphere has a `t`-twisted Whitehead double with either clasp**, for
every integer `t` and either orientation of the sphere: the knot has a zero-framed tube that
preserves orientation, and the image of the pattern under the tube is the double. -/
theorem exists_isWhiteheadDouble
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (t : ℤ) (b : Bool) :
    ∃ (T : Tube K) (D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      T.IsZeroFramed ∧ T.PreservesOrientation o ∧
        (∀ s, D 0 s = T 0 (whiteheadPattern t b s)) ∧ IsWhiteheadDouble o K t b D := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨T₀, -, -, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
  obtain ⟨T, hz, ho, -⟩ := Tube.exists_isZeroFramed_preservesOrientation T₀ o
  obtain ⟨D, hD⟩ := T.exists_eq_whiteheadPattern t b
  exact ⟨T, D, hz, ho, hD, IsWhiteheadDouble.of_tube T hz ho hD⟩

/-- **The double is unique up to isotopy.**  Two `t`-twisted Whitehead doubles of a knot with the
same clasp are isotopic: the zero-framed tubes of the knot that preserve orientation carry
isotopic knots from the pattern, so the double `D_ε(K, t)` does not depend on the tube. -/
theorem IsWhiteheadDouble.isotopic (h : IsWhiteheadDouble o K t b D)
    (h' : IsWhiteheadDouble o K t b D') : D.IsotopicB D' := by
  obtain ⟨A, hzA, hoA, D₀, hD₀, hiso⟩ := h
  obtain ⟨B, hzB, hoB, D₁, hD₁, hiso'⟩ := h'
  have key : D₁.IsotopicB D₀ :=
    A.isotopic_of_parallelHomology_eq_one_of_preservesOrientation B 0 (hzA 0) (hzB 0) hoA hoB
      (contDiff_whiteheadPattern t b) (fun s => hD₁ s) fun s => hD₀ s
  exact hiso.trans (key.symm.trans hiso'.symm)

/-- **The choice of the tube is harmless.**  Let `A` be any one zero-framed tube around `K` that
preserves orientation.  The `t`-twisted Whitehead doubles of `K` with clasp `b` are exactly the
knots isotopic to the image of the pattern under `A`. -/
theorem isWhiteheadDouble_iff_of_tube (A : Tube K) (hA : A.IsZeroFramed)
    (hoA : A.PreservesOrientation o) :
    IsWhiteheadDouble o K t b D ↔
      ∃ D' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        (∀ s, D' 0 s = A 0 (whiteheadPattern t b s)) ∧ D.IsotopicB D' := by
  constructor
  · intro h
    obtain ⟨D₀, hD₀⟩ := A.exists_eq_whiteheadPattern t b
    exact ⟨D₀, hD₀, h.isotopic (IsWhiteheadDouble.of_tube A hA hoA hD₀)⟩
  · rintro ⟨D', hD', hD⟩
    exact ⟨A, hA, hoA, D', hD', hD⟩

/-- **The profile of the twist is harmless.**  Let `φ` be a smooth function with
`φ (θ + 2π) = φ θ + 2πt`, and turn the meridian disc over `θ` by the angle `φ θ`: the map
`(θ, w) ↦ (θ, e^{iφ(θ)} w)` is the `t`-th power of a Dehn twist of the solid torus along a
meridian disc, with the rotation by `t` turns distributed along the circle as `φ` prescribes.
The image of the clasp under this map, carried by a zero-framed tube around `K` that preserves
orientation, is the `t`-twisted Whitehead double of `K`.  The pattern of the definition is the
case `φ θ = t θ`.  If `φ` is constant over the half `π/2 ≤ θ ≤ 3π/2` of the circle, over which
the two loops of the clasp lie, then the map turns the clasp as a whole, without changing its
shape, and twists the two parallel strands `t` times around each other; if `φ` is constant away
from a short arc of the circle, the map is a Dehn twist supported near one meridian disc. -/
theorem IsWhiteheadDouble.of_twist_profile {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hper : ∀ θ, φ (θ + 2 * π) = φ θ + t * (2 * π)) (T : Tube K) (hT : T.IsZeroFramed)
    (ho : T.PreservesOrientation o)
    (hD : ∀ s, D 0 s = T 0 ((whiteheadClasp b s).1,
      Complex.exp (φ (whiteheadClasp b s).1 * Complex.I) * (whiteheadClasp b s).2)) :
    IsWhiteheadDouble o K t b D := by
  obtain ⟨D₀, hD₀⟩ := T.exists_eq_whiteheadPattern t b
  refine ⟨T, hT, ho, D₀, hD₀, ?_⟩
  refine T.isotopic_whiteheadClasp_profile t b hφ hper (ψ' := fun θ => t * θ)
    (contDiff_const.mul contDiff_id) (fun θ => by ring) hD fun s => ?_
  rw [hD₀]
  refine congrArg _ (Prod.ext rfl ?_)
  show Complex.exp ((t : ℂ) * ((whiteheadClasp b s).1 : ℂ) * Complex.I) * (whiteheadClasp b s).2 = _
  push_cast
  rfl

/-- A knot isotopic to the `t`-twisted Whitehead double of `K` is the `t`-twisted Whitehead
double of `K`. -/
theorem IsWhiteheadDouble.of_isotopic (h : IsWhiteheadDouble o K t b D) (hD : D'.IsotopicB D) :
    IsWhiteheadDouble o K t b D' := by
  obtain ⟨T, hz, ho, D₀, hD₀, hiso⟩ := h
  exact ⟨T, hz, ho, D₀, hD₀, hD.trans hiso⟩

/-- Doubling is defined on isotopy classes of companions: the `t`-twisted Whitehead double of a
knot is the `t`-twisted Whitehead double of every knot isotopic to it.  The diffeomorphism of
the sphere at the end of an ambient isotopy carries a zero-framed tube that preserves
orientation to such a tube of the other knot. -/
theorem IsWhiteheadDouble.of_isotopic_companion (h : IsWhiteheadDouble o K t b D)
    (hK : K.IsotopicB K') : IsWhiteheadDouble o K' t b D := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hK.exists_diffeomorph_family_sphere
  obtain ⟨T, hz, ho, D₀, hD₀, hiso⟩ := h
  obtain rfl : K.mapDiffeo (ψ 1) = K' := Link.ext hψ1
  refine ⟨T.mapDiffeo (ψ 1), (T.isZeroFramed_mapDiffeo_iff _).2 hz,
    ho.mapDiffeo (o.preserves_of_diffeomorph_family ψ hψ hψ0 1),
    D₀.mapDiffeo (ψ 1), fun s => ?_, hiso.trans ?_⟩
  · rw [Link.mapDiffeo_apply, hD₀ s]
    rfl
  · exact Link.isotopic_of_smoothAmbientIsotopic ⟨inferInstance, inferInstance, ψ, hψ, hψ0, rfl⟩

/-- The relation depends only on the isotopy classes of the companion and of the double. -/
theorem isWhiteheadDouble_congr (hK : K.IsotopicB K') (hD : D.IsotopicB D') :
    IsWhiteheadDouble o K t b D ↔ IsWhiteheadDouble o K' t b D' :=
  ⟨fun h => (h.of_isotopic hD.symm).of_isotopic_companion hK,
    fun h => (h.of_isotopic hD).of_isotopic_companion hK.symm⟩

/-- **The twisting parameter is a framing.**  The `t`-twisted Whitehead double of `K` is the
image of the untwisted pattern, the clasp, under a tube around `K` that preserves orientation
and has framing `t`: the parallel of the tube, along which the two parallel strands of the double
run, is homologous to `t` times the meridian in the complement of `K`, so it winds `t` times
around `K`, in the right-handed sense when `t > 0`. -/
theorem isWhiteheadDouble_iff_hasFraming :
    IsWhiteheadDouble o K t b D ↔
      ∃ T : Tube K, T.HasFraming 0 t ∧ T.PreservesOrientation o ∧
        ∃ D' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
          (∀ s, D' 0 s = T 0 (whiteheadClasp b s)) ∧ D.IsotopicB D' := by
  constructor
  · rintro ⟨T, hz, ho, D', hD', hD⟩
    refine ⟨T.twist fun _ => t, ?_, fun i => (Tube.twist_preserves_iff _).2 (ho i), D', hD', hD⟩
    have h := (T.hasFraming_twist_iff (fun _ => t) 0 0).2
      (T.isZeroFramed_iff_forall_hasFraming_zero.1 hz 0)
    simpa using h
  · rintro ⟨T, hf, ho, D', hD', hD⟩
    refine ⟨T.twist fun _ => -t, ?_, fun i => (Tube.twist_preserves_iff _).2 (ho i), D',
      fun s => ?_, hD⟩
    · rw [Tube.isZeroFramed_iff_forall_hasFraming_zero]
      intro i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have h := (T.hasFraming_twist_iff (fun _ => -t) 0 t).2 hf
      simpa using h
    · rw [hD' s]
      show T 0 (whiteheadClasp b s) =
        T 0 (Tube.twistMap (-t) (Tube.twistMap t (whiteheadClasp b s)))
      rw [Tube.twistMap_neg_twistMap]

/-- Reversing both knots preserves the relation, with the same twisting and the same clasp: the
reversed pattern is the pattern in the tube `(θ, w) ↦ T (-θ, conj w)` of the reversed companion,
which is zero-framed and preserves orientation when `T` does. -/
theorem IsWhiteheadDouble.reverse (h : IsWhiteheadDouble o K t b D) :
    IsWhiteheadDouble o K.reverse t b D.reverse := by
  obtain ⟨T, hz, ho, D₀, hD₀, hiso⟩ := h
  refine ⟨T.rev, T.isZeroFramed_rev_iff.2 hz, fun i => Tube.rev_preserves (ho i), D₀.reverse,
    fun s => ?_, hiso.reverse⟩
  rw [Link.reverse_apply, hD₀ (-s), Tube.rev_whiteheadPattern]

/-- A knot is a double of the reversed companion exactly when its reverse is a double of the
companion. -/
theorem isWhiteheadDouble_reverse_iff :
    IsWhiteheadDouble o K.reverse t b D ↔ IsWhiteheadDouble o K t b D.reverse := by
  constructor
  · intro h
    have h' := h.reverse
    rwa [Link.reverse_reverse] at h'
  · intro h
    have h' := h.reverse
    rwa [Link.reverse_reverse] at h'

/-- A diffeomorphism of the 3-sphere that carries the orientation `o` to the orientation `o'`
carries the `t`-twisted Whitehead double of `K` with clasp `b`, for the orientation `o`, to that
of the image of `K`, for the orientation `o'`. -/
theorem IsWhiteheadDouble.mapDiffeo_of_preserves (h : IsWhiteheadDouble o K t b D)
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : o.Preserves o' Φ) :
    IsWhiteheadDouble o' (K.mapDiffeo Φ) t b (D.mapDiffeo Φ) := by
  obtain ⟨T, hz, ho, D₀, hD₀, hiso⟩ := h
  exact ⟨T.mapDiffeo Φ, (T.isZeroFramed_mapDiffeo_iff Φ).2 hz, ho.mapDiffeo hΦ, D₀.mapDiffeo Φ,
    fun s => by rw [Link.mapDiffeo_apply, hD₀ s, Tube.mapDiffeo_apply], hiso.mapDiffeo Φ⟩

/-- **The mirror image of a double.**  A diffeomorphism of the 3-sphere that reverses
orientation, for instance a reflection, carries the `t`-twisted Whitehead double of `K` with one
clasp to the `(-t)`-twisted Whitehead double of the image of `K` with the other clasp: the mirror
image of `D_+(K, t)` is `D_-(K̄, -t)`, where `K̄` is the mirror image of `K`. -/
theorem IsWhiteheadDouble.mapDiffeo_of_reverses (h : IsWhiteheadDouble o K t b D)
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : o.Reverses o' Φ) :
    IsWhiteheadDouble o' (K.mapDiffeo Φ) (-t) (!b) (D.mapDiffeo Φ) := by
  obtain ⟨T, hz, ho, D₀, hD₀, hiso⟩ := h
  have ho' : (T.mapDiffeo Φ).PreservesOrientation (-o') :=
    ho.mapDiffeo hΦ
  refine ⟨(T.mapDiffeo Φ).conj,
    (T.mapDiffeo Φ).isZeroFramed_conj_iff.2 ((T.isZeroFramed_mapDiffeo_iff Φ).2 hz),
    fun i => ?_, D₀.mapDiffeo Φ, fun s => ?_, hiso.mapDiffeo Φ⟩
  · have h4 := Tube.conj_preserves_neg (ho' i)
    rwa [Manifold.Orientation.neg_neg] at h4
  · rw [Link.mapDiffeo_apply, hD₀ s, Tube.conj_whiteheadPattern, neg_neg, Bool.not_not,
      Tube.mapDiffeo_apply]

/-- The 3-sphere has a diffeomorphism that reverses orientation, a reflection, and it exchanges
the doubles as a mirror does: it carries every `t`-twisted double with clasp `b` to a
`(-t)`-twisted double with the other clasp. -/
theorem exists_reverses_forall_isWhiteheadDouble
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      o.Reverses o Φ ∧
        ∀ (K D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (t : ℤ) (b : Bool),
          IsWhiteheadDouble o K t b D →
            IsWhiteheadDouble o (K.mapDiffeo Φ) (-t) (!b) (D.mapDiffeo Φ) := by
  obtain ⟨Φ, hΦ⟩ := Manifold.Orientation.diffeomorphic_neg_sphere (n := 3) (by norm_num) o
  exact ⟨Φ, hΦ, fun K D t b h => h.mapDiffeo_of_reverses hΦ⟩

/-- **The opposite orientation of the sphere.**  For the opposite orientation of the 3-sphere,
the `t`-twisted Whitehead double of `K` with clasp `b` is the `(-t)`-twisted Whitehead double of
`K` with the other clasp: a tube preserves one orientation exactly when the tube with the
conjugate disc coordinate preserves the other, and conjugation turns a pattern into its mirror
image. -/
theorem isWhiteheadDouble_neg_iff :
    IsWhiteheadDouble (-o) K t b D ↔ IsWhiteheadDouble o K (-t) (!b) D := by
  have key : ∀ {o₁ : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      {t₁ : ℤ} {b₁ : Bool}, IsWhiteheadDouble (-o₁) K t₁ b₁ D →
      IsWhiteheadDouble o₁ K (-t₁) (!b₁) D := by
    rintro o₁ t₁ b₁ ⟨T, hz, ho, D₀, hD₀, hiso⟩
    refine ⟨T.conj, T.isZeroFramed_conj_iff.2 hz, fun i => ?_, D₀, fun s => ?_, hiso⟩
    · have h4 := Tube.conj_preserves_neg (ho i)
      rwa [Manifold.Orientation.neg_neg] at h4
    · rw [hD₀ s, Tube.conj_whiteheadPattern, neg_neg, Bool.not_not]
  refine ⟨key, fun h => ?_⟩
  have h' : IsWhiteheadDouble (- -o) K (-t) (!b) D := by
    rwa [Manifold.Orientation.neg_neg]
  have h'' := key h'
  rwa [neg_neg, Bool.not_not] at h''

/-- **The two orientations of the sphere.**  The 3-sphere has two orientations, the standard one
and its opposite.  For the first the doubles are those of the standard orientation, and for the
second they are the doubles of the standard orientation with the opposite twisting and the other
clasp. -/
theorem isWhiteheadDouble_iff_sphereOrientation_or
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    (∀ (K D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (t : ℤ) (b : Bool),
        IsWhiteheadDouble o K t b D ↔ IsWhiteheadDouble (Manifold.sphereOrientation 3) K t b D) ∨
      ∀ (K D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (t : ℤ) (b : Bool),
        IsWhiteheadDouble o K t b D ↔
          IsWhiteheadDouble (Manifold.sphereOrientation 3) K (-t) (!b) D := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  rcases Manifold.Orientation.eq_or_eq_neg o (Manifold.sphereOrientation 3) with rfl | rfl
  · exact Or.inl fun K D t b => Iff.rfl
  · exact Or.inr fun K D t b => isWhiteheadDouble_neg_iff

/-- **Untwisted doubles with either clasp do not depend on the orientation.**  A knot `D` is an
untwisted Whitehead double of `K` for one of the two clasps exactly if, up to isotopy of `K` and
of `D`, it is the image of a clasp under some zero-framed tube, whether or not the tube preserves
orientation: conjugating the disc coordinate of a tube that reverses orientation gives one that
preserves it and exchanges the two clasps. -/
theorem exists_isWhiteheadDouble_zero_iff :
    (∃ b : Bool, IsWhiteheadDouble o K 0 b D) ↔
      ∃ (K₀ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K₀) (b : Bool)
        (D₀ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
        K.IsotopicB K₀ ∧ T.IsZeroFramed ∧ (∀ s, D₀ 0 s = T 0 (whiteheadClasp b s)) ∧
          D.IsotopicB D₀ := by
  constructor
  · rintro ⟨b, T, hz, -, D₀, hD₀, hD⟩
    refine ⟨K, T, b, D₀, Link.IsotopicB.refl K, hz, fun s => ?_, hD⟩
    rw [hD₀ s, whiteheadPattern_zero]
  · rintro ⟨K₀, T, b, D₀, hK, hz, hD₀, hD⟩
    rcases T.preserves_or_preserves_neg 0 o Manifold3.stdOrientationRealComplex with h | h
    · refine ⟨b, ((IsWhiteheadDouble.of_tube T hz (fun i => ?_) fun s => ?_).of_isotopic
        hD).of_isotopic_companion hK.symm⟩
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        exact h
      · rw [hD₀ s, whiteheadPattern_zero]
    · refine ⟨!b, ((IsWhiteheadDouble.of_tube T.conj (T.isZeroFramed_conj_iff.2 hz)
        (fun i => ?_) fun s => ?_).of_isotopic hD).of_isotopic_companion hK.symm⟩
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        exact T.preserves_comp_discConj 0 h
      · rw [hD₀ s, whiteheadPattern_zero, Tube.conj_whiteheadClasp, Bool.not_not]

/-- A knot of the 3-sphere with the parametrization `s ↦ (cos s, sin s, 0, 0)` is the great
circle `Knot.SphereTube.greatCircle`. -/
theorem eq_greatCircle_of_apply {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : ∀ s, ((K 0 s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      !₂[cos s, sin s, 0, 0]) : K = SphereTube.greatCircle :=
  Link.ext fun i s => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Subtype.ext ((hK s).trans (SphereTube.coe_greatCircle 0 s).symm)

/-- **The twisted doubles of the unknot, in coordinates.**  Let `K` be the great circle
`s ↦ (cos s, sin s, 0, 0)` of the 3-sphere and let `(θ, w)` be the clasp `b`.  For the standard
orientation of the sphere, the `t`-twisted Whitehead doubles of `K` with clasp `b` are exactly
the knots isotopic to the closed curve
`s ↦ (cos θ, sin θ, Re (e^{itθ} w), Im (e^{itθ} w)) / √(1 + |w|²)`, which is a knot: the image of
the clasp under the standard tube of the great circle twisted `t` times. -/
theorem isWhiteheadDouble_greatCircle_iff
    (hK : ∀ s, ((K 0 s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      !₂[cos s, sin s, 0, 0]) (t : ℤ) (b : Bool) :
    IsWhiteheadDouble (Manifold.sphereOrientation 3) K t b D ↔
      ∃ D' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        (∀ s, ((D' 0 s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
          (√(1 + ‖(whiteheadClasp b s).2‖ ^ 2))⁻¹ •
            !₂[cos (whiteheadClasp b s).1, sin (whiteheadClasp b s).1,
              (Complex.exp (t * (whiteheadClasp b s).1 * Complex.I) * (whiteheadClasp b s).2).re,
              (Complex.exp (t * (whiteheadClasp b s).1 * Complex.I) *
                (whiteheadClasp b s).2).im]) ∧
          D.IsotopicB D' := by
  obtain rfl := eq_greatCircle_of_apply hK
  rw [isWhiteheadDouble_iff_of_tube (SphereTube.tube 0)
    ((SphereTube.tube_isZeroFramed_iff 0).2 rfl) (SphereTube.preservesOrientation_tube 0)]
  have key : ∀ s, ((SphereTube.tube 0 0 (whiteheadPattern t b s) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      (√(1 + ‖(whiteheadClasp b s).2‖ ^ 2))⁻¹ •
        !₂[cos (whiteheadClasp b s).1, sin (whiteheadClasp b s).1,
          (Complex.exp (t * (whiteheadClasp b s).1 * Complex.I) * (whiteheadClasp b s).2).re,
          (Complex.exp (t * (whiteheadClasp b s).1 * Complex.I) *
            (whiteheadClasp b s).2).im] := by
    intro s
    have h1 : SphereTube.tube 0 0 (whiteheadPattern t b s) =
        SphereTube.tube t 0 (whiteheadClasp b s) := by
      rw [SphereTube.tube_eq_twist t]
      rfl
    rw [h1]
    rfl
  constructor
  · rintro ⟨D', hD', hD⟩
    exact ⟨D', fun s => by rw [hD' s, key s], hD⟩
  · rintro ⟨D', hD', hD⟩
    exact ⟨D', fun s => Subtype.ext ((hD' s).trans (key s).symm), hD⟩

/-- The untwisted Whitehead doubles of the unknot drawn in its standard tube are unknots: the
image of either clasp under the standard tube of the great circle of the 3-sphere is isotopic to
the great circle. -/
theorem isotopic_greatCircle_of_eq_tube_whiteheadClasp (b : Bool)
    (D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hD : ∀ t, D 0 t = SphereTube.tube 0 0 (whiteheadClasp b t)) :
    D.IsotopicB SphereTube.greatCircle := by
  have hπ := pi_pos
  refine SphereTube.clasp_isotopic_greatCircle (c := 3 * π / 2) (a := 1 / 2) (r := 1 / 4)
    (ρ := (if b then 1 else -1) / 4) (by linarith) (by linarith) (by norm_num)
    (by cases b <;> norm_num) D fun t => ?_
  rw [hD t]
  refine congrArg _ (Prod.ext rfl (Complex.ext ?_ ?_))
  · show 1 / 2 + cos t / 4 = 1 / 2 + 1 / 4 * cos t
    ring
  · show (if b then 1 else -1) * sin (2 * t) / 4 = (if b then 1 else -1) / 4 * sin (2 * t)
    ring

/-- **The untwisted Whitehead doubles of the unknot are the unknots.**  Let `K` be the great
circle `s ↦ (cos s, sin s, 0, 0)` of the 3-sphere.  For either clasp and either orientation of
the sphere, the untwisted Whitehead doubles of `K` are exactly the knots isotopic to `K`. -/
theorem isWhiteheadDouble_zero_iff_isotopic_of_greatCircle
    (hK : ∀ s, ((K 0 s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      !₂[cos s, sin s, 0, 0]) (b : Bool) :
    IsWhiteheadDouble o K 0 b D ↔ D.IsotopicB K := by
  obtain rfl := eq_greatCircle_of_apply hK
  have key : ∀ b : Bool, IsWhiteheadDouble (Manifold.sphereOrientation 3) SphereTube.greatCircle
      0 b D ↔ D.IsotopicB SphereTube.greatCircle := by
    intro b
    rw [isWhiteheadDouble_iff_of_tube (SphereTube.tube 0)
      ((SphereTube.tube_isZeroFramed_iff 0).2 rfl) (SphereTube.preservesOrientation_tube 0)]
    constructor
    · rintro ⟨D', hD', hD⟩
      refine hD.trans (isotopic_greatCircle_of_eq_tube_whiteheadClasp b D' fun s => ?_)
      rw [hD' s, whiteheadPattern_zero]
    · intro h
      obtain ⟨D', hD'⟩ := (SphereTube.tube 0).exists_eq_whiteheadPattern 0 b
      refine ⟨D', hD',
        h.trans (isotopic_greatCircle_of_eq_tube_whiteheadClasp b D' fun s => ?_).symm⟩
      rw [hD' s, whiteheadPattern_zero]
  rcases isWhiteheadDouble_iff_sphereOrientation_or o with h | h
  · rw [h]
    exact key b
  · rw [h, neg_zero]
    exact key (!b)

/-- The trefoil of `ℝ³`, seen in the 3-sphere, is not an untwisted Whitehead double of the round
circle of `ℝ³`, for either clasp: it is knotted. -/
theorem not_isWhiteheadDouble_unknot_leftTrefoil (b : Bool) :
    ¬ IsWhiteheadDouble o unknot.toSphere 0 b leftTrefoil.toSphere := by
  rw [← SphereTube.greatCircle_eq_unknot_toSphere,
    isWhiteheadDouble_zero_iff_isotopic_of_greatCircle (SphereTube.coe_greatCircle 0),
    SphereTube.greatCircle_eq_unknot_toSphere, Link.isotopic_toSphere_iff]
  exact not_isotopic_leftTrefoil_unknot

/-- **The twisted doubles of a torus knot, in its tube.**  The tube of the torus knot `T(p, q)`
twisted `t - p q` times with respect to the Clifford torus preserves the standard orientation of
the sphere and has framing `t`, so the image of the clasp `b` under it is the `t`-twisted
Whitehead double of `T(p, q)` with clasp `b`, for the standard orientation. -/
theorem exists_isWhiteheadDouble_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) (t : ℤ) (b : Bool) :
    ∃ D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (∀ s, D 0 s = TorusKnotTube.tube p q h (t - p * q) 0 (whiteheadClasp b s)) ∧
        IsWhiteheadDouble (Manifold.sphereOrientation 3) (torusKnot p q h) t b D := by
  obtain ⟨D, hD⟩ := (TorusKnotTube.tube p q h (t - p * q)).exists_eq_whiteheadClasp b
  refine ⟨D, hD, isWhiteheadDouble_iff_hasFraming.2 ⟨_, ?_,
    TorusKnotTube.preservesOrientation_tube p q h _, D, hD, Link.IsotopicB.refl D⟩⟩
  have h1 := TorusKnotTube.hasFraming_tube p q h (t - p * q)
  rwa [show p * q + (t - p * q) = t by ring] at h1

end Sphere

/-! ### The clasp is a pattern, and doubles are satellites

These tests link the clasp and the doubles to the notions `Knot.IsPattern`, `Knot.IsSatellite`
and `Knot.IsKnotted` of satellite knots: in the model solid torus `S¹ × D²` the point with
coordinates `(θ, w)` is `(exp (iθ), w)`. -/

section Satellite

variable {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The clasp is a pattern: read in the model solid torus, it is a tame knot that lies in no ball
of the solid torus and is not isotopic there to the core. -/
theorem isPattern_whiteheadClasp (b : Bool) :
    IsPattern {p : Circle × closedBall (0 : ℂ) 1 |
      ∃ t : ℝ, p.1 = Circle.exp (whiteheadClasp b t).1 ∧ (p.2 : ℂ) = (whiteheadClasp b t).2} := by
  have h : {p : Circle × closedBall (0 : ℂ) 1 |
      ∃ t : ℝ, p.1 = Circle.exp (whiteheadClasp b t).1 ∧ (p.2 : ℂ) = (whiteheadClasp b t).2} =
      Set.range (WhiteheadClasp.curve b) := by
    rw [WhiteheadClasp.range_curve_eq_setOf]
    rfl
  rw [h]
  exact ⟨WhiteheadClasp.exists_isTube_range_curve b,
    fun ⟨_, hβ, hsub⟩ => WhiteheadClasp.not_range_curve_subset_range b hβ
      (hsub.trans (Set.image_subset_range _ _)),
    WhiteheadClasp.not_ambientIsotopic_range_curve_core b⟩

/-- **A double is clasped inside its tube.**  The `t`-twisted double of `K` drawn in a
zero-framed tube that preserves orientation, the image of the pattern under the tube, is
contained in no embedded ball of the closed tube: no embedding of a closed ball with image in the
closed tube has the double in its image.  So the two loops of the clasp are hooked, and the
double cannot be pulled off itself inside the tube. -/
theorem Tube.exists_isWhiteheadDouble_not_subset_ball
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K)
    (hT : T.IsZeroFramed) (ho : T.PreservesOrientation o) (t : ℤ)
    (b : Bool) :
    ∃ D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (∀ s, D 0 s = T 0 (whiteheadPattern t b s)) ∧ IsWhiteheadDouble o K t b D ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {β : closedBall (0 : E) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1},
        Topology.IsEmbedding β → Set.range β ⊆ T.closedTube → ¬ D.carrier ⊆ Set.range β := by
  obtain ⟨D, hD⟩ := T.exists_eq_whiteheadPattern t b
  refine ⟨D, hD, IsWhiteheadDouble.of_tube T hT ho hD, fun hβ hβT hsub => ?_⟩
  refine WhiteheadClasp.not_range_tube_subset_range (T.twist fun _ => t) b hβ
    (by rw [Tube.closedTube_twist]; exact hβT) ?_
  rintro _ ⟨s, rfl⟩
  exact hsub (Set.mem_iUnion.2 ⟨0, s, hD s⟩)

/-- **The Whitehead doubles of a non-trivial knot are satellite knots**, whatever the twisting
and the clasp: the image of a double of a knot of the 3-sphere with knotted image is the image of
a pattern, the clasp, under a tube around a knotted companion. -/
theorem IsWhiteheadDouble.isSatellite_carrier
    {K D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {t : ℤ} {b : Bool}
    (h : IsWhiteheadDouble o K t b D) (hK : IsKnotted K.carrier) : IsSatellite D.carrier := by
  obtain ⟨T, -, -, D', hD', hDD'⟩ := h
  obtain ⟨e, he, hcore, hD⟩ := WhiteheadClasp.exists_isEmbedding_of_tube
    (Link.IsotopicB.refl K) (T.twist fun _ => t) b hD' hDD' hK
  refine isSatellite_iff_exists_isEmbedding.2 ⟨e, _, he, hcore, isPattern_whiteheadClasp b, ?_⟩
  rw [hD, WhiteheadClasp.range_curve_eq_setOf]
  rfl

/-- A knot of the 3-sphere with the parametrization `s ↦ (e^{3is}, e^{2is}) / √2` is the torus
knot `T(2, 3)`. -/
theorem eq_torusKnot_two_three_of_apply (h : Int.gcd 2 3 = 1)
    {J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hJ : ∀ t, ((J 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      !₂[cos (3 * t) / √2, sin (3 * t) / √2, cos (2 * t) / √2, sin (2 * t) / √2]) :
    J = torusKnot 2 3 h :=
  Link.ext fun i t => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine Subtype.ext ((hJ t).trans ?_)
    rw [TorusKnotTube.coe_torusKnot, torusPoint, euclidean_four_ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- The trefoil `T(2, 3)` of the 3-sphere, the curve `s ↦ (e^{3is}, e^{2is}) / √2`, is a
non-trivial knot: the exchange of the two complex coordinates maps it onto the curve
`s ↦ (s², s³) / √2`, and the fundamental group of the complement of that curve is not
commutative. -/
theorem isKnotted_carrier_torusKnot_two_three (h : Int.gcd 2 3 = 1) :
    IsKnotted (torusKnot 2 3 h).carrier := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h32 : Int.gcd 3 2 = 1 := by decide
  let Φ := (Manifold.sphereDiffeomorph (n := 3) Manifold.swapPairs).toHomeomorph
  have hΦ : ∀ t, torusKnot 2 3 h 0 t = Φ (torusKnot 3 2 h32 0 t) := by
    intro t
    refine Subtype.ext ?_
    show _ = Manifold.swapPairs _
    rw [TorusKnotTube.coe_torusKnot, TorusKnotTube.coe_torusKnot, Manifold.swapPairs_apply,
      torusPoint, torusPoint, euclidean_four_ext_iff]
    simp
  have hc : (torusKnot 2 3 h).carrier = Φ '' Set.range SphereTrefoil.curve := by
    rw [← Kirby.range_torusKnot_three_two h32, ← Set.range_comp]
    ext x
    simp only [Link.carrier, Set.mem_iUnion, Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨i, t, ht⟩ => ⟨t, (hΦ t).symm.trans (Subsingleton.elim i 0 ▸ ht)⟩,
      fun ⟨t, ht⟩ => ⟨0, t, (hΦ t).trans ht⟩⟩
  rw [hc]
  refine ⟨IsTame.of_isEmbedding (Φ.isEmbedding.comp SphereTrefoil.isEmbedding_tube)
    (by rw [Set.image_comp, SphereTrefoil.tube_image_core]), ?_⟩
  rintro ⟨f, hf⟩
  exact SphereTrefoil.not_exists_homeomorph_image_range_curve
    ⟨Φ.trans f, (Set.image_image f Φ _).symm.trans hf⟩

/-- **The twisted Whitehead doubles of the trefoil, written out.**  Let `J` be the trefoil
`s ↦ (e^{3is}, e^{2is}) / √2` and let `(θ, w)` be the clasp `b`.  With
`u = e^{i(t - 6)θ} w / (28 √(1 + |w|²))`, the closed curve
`s ↦ (cos (π/4 - Im u) e^{i(3θ - 2 Re u)}, sin (π/4 - Im u) e^{i(2θ + 3 Re u)})` of the 3-sphere
is a knot, and it is the `t`-twisted Whitehead double of `J` with clasp `b` for the standard
orientation of the sphere: it is the image of the clasp under the tube of radius `1/28` around
`J` that turns `t - 6` times with respect to the Clifford torus, which has framing `t`.  For
`t = 0` this is the untwisted double. -/
theorem exists_isWhiteheadDouble_trefoil_apply (t : ℤ) (b : Bool)
    {J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hJ : ∀ s, ((J 0 s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      !₂[cos (3 * s) / √2, sin (3 * s) / √2, cos (2 * s) / √2, sin (2 * s) / √2])
    (θ : ℝ → ℝ) (w u : ℝ → ℂ) (hc : ∀ s, whiteheadClasp b s = (θ s, w s))
    (hu : ∀ s, u s = Complex.exp ((t - 6) * θ s * Complex.I) * w s /
      (28 * √(1 + ‖w s‖ ^ 2) : ℝ)) :
    ∃ D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (∀ s, ((D 0 s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        !₂[cos (π / 4 - (u s).im) * cos (3 * θ s - 2 * (u s).re),
          cos (π / 4 - (u s).im) * sin (3 * θ s - 2 * (u s).re),
          sin (π / 4 - (u s).im) * cos (2 * θ s + 3 * (u s).re),
          sin (π / 4 - (u s).im) * sin (2 * θ s + 3 * (u s).re)]) ∧
        IsWhiteheadDouble (Manifold.sphereOrientation 3) J t b D := by
  have h : Int.gcd 2 3 = 1 := by decide
  obtain rfl := eq_torusKnot_two_three_of_apply h hJ
  obtain ⟨D, hD, hWD⟩ := exists_isWhiteheadDouble_torusKnot 2 3 h t b
  refine ⟨D, fun s => ?_, hWD⟩
  rw [hD s, TorusKnotTube.coe_tube, hc s]
  have hb : TorusKnotTube.bend 2 3 (t - 2 * 3) (θ s, w s) = u s := by
    rw [hu s]
    unfold TorusKnotTube.bend TorusKnotTube.eps SphereTube.rho SphereTube.twist
    have hρ : (0 : ℝ) < √(1 + ‖w s‖ ^ 2) := by positivity
    push_cast
    field_simp
    ring_nf
  unfold TorusKnotTube.tubeFun
  rw [hb, torusPoint]
  push_cast
  rfl

/-- The Whitehead doubles of the trefoil `s ↦ (e^{3is}, e^{2is}) / √2` are satellite knots,
whatever the twisting and the clasp. -/
theorem IsWhiteheadDouble.isSatellite_carrier_of_trefoil
    {J D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {t : ℤ} {b : Bool}
    (hJ : ∀ s, ((J 0 s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      !₂[cos (3 * s) / √2, sin (3 * s) / √2, cos (2 * s) / √2, sin (2 * s) / √2])
    (h : IsWhiteheadDouble o J t b D) : IsSatellite D.carrier := by
  have h23 : Int.gcd 2 3 = 1 := by decide
  obtain rfl := eq_torusKnot_two_three_of_apply h23 hJ
  exact h.isSatellite_carrier (isKnotted_carrier_torusKnot_two_three h23)

/-- **A knot of the 3-sphere that is not an untwisted double of the unknot**: the trefoil
`s ↦ (e^{3is}, e^{2is}) / √2` is knotted, so it is not an untwisted Whitehead double of the great
circle `s ↦ (cos s, sin s, 0, 0)`, for either clasp. -/
theorem not_isWhiteheadDouble_greatCircle_trefoil
    {K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : ∀ s, ((K 0 s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      !₂[cos s, sin s, 0, 0])
    (hJ : ∀ s, ((J 0 s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      !₂[cos (3 * s) / √2, sin (3 * s) / √2, cos (2 * s) / √2, sin (2 * s) / √2]) (b : Bool) :
    ¬ IsWhiteheadDouble o K 0 b J := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h23 : Int.gcd 2 3 = 1 := by decide
  intro hKJ
  have hiso := (isWhiteheadDouble_zero_iff_isotopic_of_greatCircle hK b).1 hKJ
  obtain rfl := eq_greatCircle_of_apply hK
  obtain rfl := eq_torusKnot_two_three_of_apply h23 hJ
  obtain ⟨f, hf⟩ := hiso.coarseEquivalent_carrier_sphere
  exact (isKnotted_carrier_torusKnot_two_three h23).2 ⟨f, hf.trans SphereTube.carrier_greatCircle⟩

/-- The untwisted Whitehead doubles of the great circle `s ↦ (cos s, sin s, 0, 0)` are not
knotted: by contrast with the doubles of a knotted knot, their images are equivalent to the round
circle. -/
theorem IsWhiteheadDouble.not_isKnotted_carrier_of_greatCircle
    {K D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {b : Bool}
    (hK : ∀ s, ((K 0 s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      !₂[cos s, sin s, 0, 0])
    (h : IsWhiteheadDouble o K 0 b D) : ¬ IsKnotted D.carrier := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rintro ⟨-, hD⟩
  have hiso := (isWhiteheadDouble_zero_iff_isotopic_of_greatCircle hK b).1 h
  obtain rfl := eq_greatCircle_of_apply hK
  obtain ⟨f, hf⟩ := hiso.coarseEquivalent_carrier_sphere
  exact hD ⟨f, hf.trans SphereTube.carrier_greatCircle⟩

/-- **The twists are right-handed for `t > 0`, seen on the crossings of a double.**  Every knot
`K` of the 3-sphere has a `t`-twisted Whitehead double `D` with either clasp that is the image of
the pattern under a zero-framed tube `T` around `K` which preserves orientation.  The parameters
`s` and `π - s` lie on two arms of the pattern over the same point of the circle, which run in
opposite directions.  Wherever these two arms cross, seen along `Im w`, the crossing is negative
when `t > 0` and positive when `t < 0`, as it is for a right-handed twist of two strands that
run in opposite directions; the pattern with one twist and the clasp `false` has such a crossing
at `s = π/6`.  With left-handed twists for `t > 0` the signs would be the opposite ones. -/
theorem exists_isWhiteheadDouble_crossingDet_pattern
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (t : ℤ) (b : Bool) :
    ∃ (T : Tube K) (D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      T.IsZeroFramed ∧ T.PreservesOrientation o ∧ IsWhiteheadDouble o K t b D ∧
        (∀ s, D 0 s = T 0 (whiteheadPattern t b s)) ∧
        IsCrossing (whiteheadPattern 1 false) (π / 6) (π - π / 6) ∧
        ∀ s, IsCrossing (whiteheadPattern t b) s (π - s) →
          (0 < t → strandCrossingDet (whiteheadPattern t b) (whiteheadPattern t b) s (π - s) < 0) ∧
            (t < 0 → 0 < strandCrossingDet (whiteheadPattern t b) (whiteheadPattern t b) s (π - s)) := by
  obtain ⟨T, D, hz, ho, hD, h⟩ := exists_isWhiteheadDouble o K t b
  exact ⟨T, D, hz, ho, h, hD, isCrossing_whiteheadPattern_one_false,
    fun s hs => crossingDet_whiteheadPattern_sign t b hs⟩

/-- **The direction of the twist, seen on a double.**  Every knot `K` of the 3-sphere has a once
twisted Whitehead double `D`, with either clasp, that is the image of the pattern under a
zero-framed tube `T` around `K` which preserves orientation and that passes, at the parameter
`π/2`, through the point `T (3π/2, -i/2)`: the first turning point `(3π/2, 1/2)` of the clasp,
turned by the right-handed twist through three quarters of a turn.  A left-handed twist would
carry it to `T (3π/2, i/2)`. -/
theorem exists_isWhiteheadDouble_one_apply_pi_div_two
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (b : Bool) :
    ∃ (T : Tube K) (D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      T.IsZeroFramed ∧ T.PreservesOrientation o ∧ IsWhiteheadDouble o K 1 b D ∧
        (∀ s, D 0 s = T 0 (whiteheadPattern 1 b s)) ∧
          D 0 (π / 2) = T 0 (3 * π / 2, -Complex.I / 2) := by
  obtain ⟨T, D, hz, ho, hD, h⟩ := exists_isWhiteheadDouble o K 1 b
  exact ⟨T, D, hz, ho, h, hD, by rw [hD, (whiteheadPattern_pi_div_two b).1]⟩

/-- **The sign of the clasp, seen on a double.**  Every knot `K` of the 3-sphere has an untwisted
Whitehead double `D` with the clasp `true` that is the image of the pattern under a zero-framed
tube `T` around `K` which preserves orientation and that passes, at the parameter `π/4`, through
the point `T (θ, w)` with `θ = 3π√2/4` and `w = 1/2 + √2/8 + i/4`, above the disc `Im w = 0`. -/
theorem exists_isWhiteheadDouble_zero_true_apply_pi_div_four
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (T : Tube K) (D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      T.IsZeroFramed ∧ T.PreservesOrientation o ∧ IsWhiteheadDouble o K 0 true D ∧
        (∀ s, D 0 s = T 0 (whiteheadPattern 0 true s)) ∧
          D 0 (π / 4) = T 0 (3 * π * √2 / 4, ⟨1 / 2 + √2 / 8, 1 / 4⟩) := by
  obtain ⟨T, D, hz, ho, hD, h⟩ := exists_isWhiteheadDouble o K 0 true
  refine ⟨T, D, hz, ho, h, hD, ?_⟩
  rw [hD, whiteheadPattern_zero_pi_div_four true]
  simp

/-- The untwisted double with the clasp `false` that is drawn in the same way passes, at the
parameter `π/4`, through the point with `w = 1/2 + √2/8 - i/4`, below the disc `Im w = 0`. -/
theorem exists_isWhiteheadDouble_zero_false_apply_pi_div_four
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (T : Tube K) (D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      T.IsZeroFramed ∧ T.PreservesOrientation o ∧ IsWhiteheadDouble o K 0 false D ∧
        (∀ s, D 0 s = T 0 (whiteheadPattern 0 false s)) ∧
          D 0 (π / 4) = T 0 (3 * π * √2 / 4, ⟨1 / 2 + √2 / 8, -(1 / 4)⟩) := by
  obtain ⟨T, D, hz, ho, hD, h⟩ := exists_isWhiteheadDouble o K 0 false
  refine ⟨T, D, hz, ho, h, hD, ?_⟩
  rw [hD, whiteheadPattern_zero_pi_div_four false]
  norm_num

/-- **Both crossings of the clasp `true` are positive, seen on a double.**  Every knot `K` of the
3-sphere has an untwisted Whitehead double `D` with the clasp `b` that is the image of the clasp
curve under a zero-framed tube `T` around `K` which preserves orientation, from the coordinates
`θ`, `Re w`, `Im w` to the orientation `o`.  Seen along `Im w`, the curve has the two crossings
with `sin s = 2/3` and, up to the period and the order of the two parameters, no others; at
every crossing the sign determinant is `5π/27` for `b = true` and `-5π/27` for `b = false`. -/
theorem exists_isWhiteheadDouble_zero_crossingDet
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (b : Bool) :
    ∃ (T : Tube K) (D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      T.IsZeroFramed ∧ T.PreservesOrientation o ∧ IsWhiteheadDouble o K 0 b D ∧
        (∀ s, D 0 s = T 0 (whiteheadClasp b s)) ∧
        IsCrossing (whiteheadClasp b) (arcsin (2 / 3)) (-arcsin (2 / 3)) ∧
        IsCrossing (whiteheadClasp b) (π - arcsin (2 / 3)) (π + arcsin (2 / 3)) ∧
        ∀ s s', IsCrossing (whiteheadClasp b) s s' → |sin s| = 2 / 3 ∧ sin s' = -sin s ∧
          strandCrossingDet (whiteheadClasp b) (whiteheadClasp b) s s' =
            (if b then 1 else -1) * (5 * π / 27) := by
  obtain ⟨T, D, hz, ho, hD, h⟩ := exists_isWhiteheadDouble o K 0 b
  refine ⟨T, D, hz, ho, h, fun s => by rw [hD, whiteheadPattern_zero],
    (isCrossing_whiteheadClasp b).1, (isCrossing_whiteheadClasp b).2, ?_⟩
  rintro s s' ⟨hre, hθ, hne⟩
  obtain ⟨h1, h2⟩ := whiteheadClasp_crossing b hre hθ hne
  exact ⟨h1, h2, crossingDet_whiteheadClasp b hre hθ hne⟩

/-- **The twists are right-handed for `t > 0`, seen on a double.**  Every knot `K` of the
3-sphere has a `t`-twisted Whitehead double `D` with either clasp that is the image, under a
zero-framed tube `T` around `K` which preserves orientation, of the clasp curve carried along by
the map `(θ, w) ↦ (θ, e^{itθ} w)` of the solid torus.  This map carries two strands
`θ ↦ (θ, w₁)` and `θ ↦ (θ, w₂)`, which run in the same direction along the circle, to strands
all of whose crossings, seen along `Im w`, have the sign determinant `t |w₁ - w₂|²`: they are
positive for `t > 0` and negative for `t < 0`. -/
theorem exists_isWhiteheadDouble_crossingDet_twist
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (t : ℤ) (b : Bool) :
    ∃ (T : Tube K) (D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      T.IsZeroFramed ∧ T.PreservesOrientation o ∧ IsWhiteheadDouble o K t b D ∧
        (∀ s, D 0 s = T 0 ((whiteheadClasp b s).1,
          Complex.exp (t * (whiteheadClasp b s).1 * Complex.I) * (whiteheadClasp b s).2)) ∧
        ∀ (w₁ w₂ : ℂ) (θ : ℝ),
          (Complex.exp (t * θ * Complex.I) * w₁).re = (Complex.exp (t * θ * Complex.I) * w₂).re →
          strandCrossingDet (fun x : ℝ => (x, Complex.exp (t * x * Complex.I) * w₁))
            (fun x : ℝ => (x, Complex.exp (t * x * Complex.I) * w₂)) θ θ = t * ‖w₁ - w₂‖ ^ 2 := by
  obtain ⟨T, D, hz, ho, hD, h⟩ := exists_isWhiteheadDouble o K t b
  exact ⟨T, D, hz, ho, h, hD, fun w₁ w₂ θ hc => crossingDet_twist t w₁ w₂ hc⟩

end Satellite

end Knot
