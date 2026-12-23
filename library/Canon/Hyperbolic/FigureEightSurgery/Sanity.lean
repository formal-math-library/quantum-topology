/-
Tests for the generalized Dehn surgery coefficient of the figure-eight knot complement.
-/
import Canon.Hyperbolic.FigureEightSurgery
import Canon.Lemmas.Hyperbolic.FigureEightShapes

/-!
# Tests for `Hyperbolic.IsFigureEightDehnSurgeryCoefficient`

* The coefficient is unique (`isFigureEightDehnSurgeryCoefficient_unique`), it exists for every
  solution of the gluing equation in the upper half plane whose two logarithms are linearly
  independent over the real numbers (`exists_isFigureEightDehnSurgeryCoefficient`), and it is
  given by a formula in the real and imaginary parts of the two logarithms
  (`isFigureEightDehnSurgeryCoefficient_iff`). For shapes in the upper half plane the linear
  independence follows from the other conditions
  (`isFigureEightDehnSurgeryCoefficient_iff_combination`).
* Values: the shapes `((1 + (2 - √3) i) / 2, (1 + (2 + √3) i) / 2)` have the coefficient
  `(6, 0)`: the holonomy of the meridian is a rotation by `π / 3`
  (`isFigureEightDehnSurgeryCoefficient_six`). The shapes `((-1 + √7 i) / 4, (5 + √7 i) / 4)`
  have the coefficient `(0, π / arccos (1 / 8))`
  (`isFigureEightDehnSurgeryCoefficient_arccos`).
* The complete structure has no coefficient (`not_isFigureEightDehnSurgeryCoefficient_complete`),
  nor do shapes in the upper half plane that do not satisfy the gluing equation
  (`not_isFigureEightDehnSurgeryCoefficient_double`), nor solutions of the gluing equation with
  a shape in the lower half plane, among them the complex conjugates of the shapes with the
  coefficient `(6, 0)` (`not_isFigureEightDehnSurgeryCoefficient_lowerLeft`,
  `not_isFigureEightDehnSurgeryCoefficient_lowerRight`,
  `not_isFigureEightDehnSurgeryCoefficient_lower`).
* A structure with a coefficient is incomplete, its first logarithm is not zero and the second
  is no real multiple of it (`IsFigureEightDehnSurgeryCoefficient.log_ne_zero`,
  `IsFigureEightDehnSurgeryCoefficient.ne_real_mul`); the coefficient is never `(0, 0)`
  (`IsFigureEightDehnSurgeryCoefficient.ne_zero`); if it is `(n, 0)`, the holonomy of the
  meridian is an `n`-th root of unity (`IsFigureEightDehnSurgeryCoefficient.pow_eq_one`).
-/

namespace Hyperbolic.FigureEightSurgerySanity

open Complex FigureEightShapes

/-- The pair is given by a formula: with `u` and `v` the two logarithms and
`D = re u * im v - im u * re v`, a pair exists exactly when the shapes lie in the upper half
plane, the gluing equation holds and `D` is not zero, and it is
`(-2 π re v / D, 2 π re u / D)`. -/
theorem isFigureEightDehnSurgeryCoefficient_iff (z w u v : ℂ) (hu : u = log (w * (1 - z)))
    (hv : v = 2 * log (z * (1 - z))) (d : ℝ × ℝ) :
    IsFigureEightDehnSurgeryCoefficient z w d ↔ 0 < z.im ∧ 0 < w.im ∧
      z * w * (z - 1) * (w - 1) = 1 ∧ u.re * v.im - u.im * v.re ≠ 0 ∧
      d = (-(2 * Real.pi * v.re) / (u.re * v.im - u.im * v.re),
        2 * Real.pi * u.re / (u.re * v.im - u.im * v.re)) := by
  subst hu hv
  rw [IsFigureEightDehnSurgeryCoefficient, linearIndependent_pair_iff_det_ne_zero]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun hD => ?_
  rw [real_combination_eq_iff hD, Prod.ext_iff]
  simp only [mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    mul_one, zero_mul, sub_zero, add_zero, zero_sub]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans (by ring), h2.trans (by ring)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans (by ring), h2.trans (by ring)⟩

/-- The generalized Dehn surgery coefficient of a structure is unique. -/
theorem isFigureEightDehnSurgeryCoefficient_unique {z w : ℂ} {d d' : ℝ × ℝ}
    (h : IsFigureEightDehnSurgeryCoefficient z w d)
    (h' : IsFigureEightDehnSurgeryCoefficient z w d') : d = d' := by
  rw [isFigureEightDehnSurgeryCoefficient_iff z w _ _ rfl rfl] at h h'
  rw [h.2.2.2.2, h'.2.2.2.2]

/-- Every solution of the gluing equation in the upper half plane whose two logarithms are
linearly independent over the real numbers has a generalized Dehn surgery coefficient. -/
theorem exists_isFigureEightDehnSurgeryCoefficient {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (hg : z * w * (z - 1) * (w - 1) = 1)
    (hi : LinearIndependent ℝ ![log (w * (1 - z)), 2 * log (z * (1 - z))]) :
    ∃ d, IsFigureEightDehnSurgeryCoefficient z w d :=
  ⟨_, (isFigureEightDehnSurgeryCoefficient_iff z w _ _ rfl rfl _).2
    ⟨hz, hw, hg, (linearIndependent_pair_iff_det_ne_zero _ _).1 hi, rfl⟩⟩

/-- For shapes in the upper half plane the linear independence follows from the other
conditions: the pair `d = (p, q)` is the generalized Dehn surgery coefficient exactly when the
shapes lie in the upper half plane, satisfy the gluing equation and `p u + q v = 2 π i`. -/
theorem isFigureEightDehnSurgeryCoefficient_iff_combination (z w : ℂ) (d : ℝ × ℝ) :
    IsFigureEightDehnSurgeryCoefficient z w d ↔ 0 < z.im ∧ 0 < w.im ∧
      z * w * (z - 1) * (w - 1) = 1 ∧
      d.1 * log (w * (1 - z)) + d.2 * (2 * log (z * (1 - z))) = 2 * Real.pi * I :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.1,
    linearIndependent_of_combination_eq h.1 h.2.1 h.2.2.1 h.2.2.2, h.2.2.2⟩⟩

/-- The shapes `z = (1 + (2 - √3) i) / 2` and `w = (1 + (2 + √3) i) / 2`, both in the upper half
plane, solve the gluing equation with `u = π i / 3` and `v = 2 log (2 - √3)`, and the
generalized Dehn surgery coefficient of their structure is `(6, 0)`. -/
theorem isFigureEightDehnSurgeryCoefficient_six :
    IsFigureEightDehnSurgeryCoefficient ((1 + (2 - √3 : ℝ) * I) / 2)
      ((1 + (2 + √3 : ℝ) * I) / 2) (6, 0) := by
  refine ⟨six_im_left, six_im_right, six_gluing, ?_, ?_⟩
  · rw [six_meridian, six_longitude, linearIndependent_pair_iff_det_ne_zero]
    simp only [mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      mul_one, zero_mul, sub_zero, add_zero, zero_sub]
    have := log_two_sub_sqrt_three_ne_zero
    have hpi := Real.pi_pos
    intro h
    have h2 : Real.pi * Real.log (2 - √3) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hpi.ne' h3
    · exact this h3
  · rw [six_meridian, six_longitude]
    push_cast
    ring

/-- The shapes `z = (-1 + √7 i) / 4` and `w = (5 + √7 i) / 4` solve the gluing equation with
`u = log 2` and `v = 2 i arccos (1 / 8)`, and the generalized Dehn surgery coefficient of their
structure is `(0, π / arccos (1 / 8))`. -/
theorem isFigureEightDehnSurgeryCoefficient_arccos :
    IsFigureEightDehnSurgeryCoefficient ((-1 + (√7 : ℝ) * I) / 4) ((5 + (√7 : ℝ) * I) / 4)
      (0, Real.pi / Real.arccos (1 / 8)) := by
  have ha := arccos_one_div_eight_pos
  refine ⟨arccos_im_left, arccos_im_right, arccos_gluing, ?_, ?_⟩
  · rw [arccos_meridian, arccos_longitude, linearIndependent_pair_iff_det_ne_zero]
    simp only [mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      mul_one, zero_mul, sub_zero, add_zero]
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  · rw [arccos_meridian, arccos_longitude]
    have hne : ((Real.arccos (1 / 8) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
    push_cast
    field_simp
    ring

/-- The complete structure, with both shapes equal to `(1 + √3 i) / 2`, has no generalized Dehn
surgery coefficient: its two logarithms vanish. -/
theorem not_isFigureEightDehnSurgeryCoefficient_complete (d : ℝ × ℝ) :
    ¬ IsFigureEightDehnSurgeryCoefficient ((1 + (√3 : ℝ) * I) / 2) ((1 + (√3 : ℝ) * I) / 2) d := by
  rintro ⟨-, -, -, -, h⟩
  rw [complete_mul, log_one, mul_zero, mul_zero, mul_zero, add_zero] at h
  have h2 := congrArg Complex.im h
  simp [Real.pi_pos.ne'] at h2

/-- The shapes `z = (-1 + √7 i) / 4` and `w = (5 + √7 i) / 2` lie in the upper half plane but do
not satisfy the gluing equation, and have no generalized Dehn surgery coefficient, although
`q v = 2 π i` with `q = π / arccos (1 / 8)` for their logarithms `u = log 4` and
`v = 2 i arccos (1 / 8)`, which are linearly independent over the real numbers. -/
theorem not_isFigureEightDehnSurgeryCoefficient_double (d : ℝ × ℝ) :
    ¬ IsFigureEightDehnSurgeryCoefficient ((-1 + (√7 : ℝ) * I) / 4) ((5 + (√7 : ℝ) * I) / 2) d := by
  rintro ⟨-, -, h, -⟩
  exact double_not_gluing h

/-- The shapes `z = (1 - (2 - √3) i) / 2` and `w = (1 + (2 + √3) i) / 2` solve the gluing
equation, and `4 u = 2 π i` for their logarithms `u = π i / 2` and `v = 2 log (2 - √3)`, but `z`
lies in the lower half plane: they have no generalized Dehn surgery coefficient. -/
theorem not_isFigureEightDehnSurgeryCoefficient_lowerLeft (d : ℝ × ℝ) :
    ¬ IsFigureEightDehnSurgeryCoefficient ((1 - (2 - √3 : ℝ) * I) / 2)
      ((1 + (2 + √3 : ℝ) * I) / 2) d := by
  rintro ⟨h, -⟩
  exact lt_asymm h lowerLeft_im_left

/-- The shapes `z = (1 + (2 - √3) i) / 2` and `w = (1 - (2 + √3) i) / 2` solve the gluing
equation, and `-4 u = 2 π i` for their logarithms `u = -π i / 2` and `v = 2 log (2 - √3)`, but
`w` lies in the lower half plane: they have no generalized Dehn surgery coefficient. -/
theorem not_isFigureEightDehnSurgeryCoefficient_lowerRight (d : ℝ × ℝ) :
    ¬ IsFigureEightDehnSurgeryCoefficient ((1 + (2 - √3 : ℝ) * I) / 2)
      ((1 - (2 + √3 : ℝ) * I) / 2) d := by
  rintro ⟨-, h, -⟩
  exact lt_asymm h lowerRight_im_right

/-- The complex conjugates `z = (1 - (2 - √3) i) / 2` and `w = (1 - (2 + √3) i) / 2` of the
shapes with the coefficient `(6, 0)` solve the gluing equation, and `-6 u = 2 π i` for their
logarithms `u = -π i / 3` and `v = 2 log (2 - √3)`, but they lie in the lower half plane and are
not the shapes of ideal hyperbolic tetrahedra: they have no generalized Dehn surgery
coefficient. -/
theorem not_isFigureEightDehnSurgeryCoefficient_lower (d : ℝ × ℝ) :
    ¬ IsFigureEightDehnSurgeryCoefficient ((1 - (2 - √3 : ℝ) * I) / 2)
      ((1 - (2 + √3 : ℝ) * I) / 2) d := by
  rintro ⟨h, -⟩
  exact lt_asymm h lowerLeft_im_left

/-- A structure with a generalized Dehn surgery coefficient is not complete: the logarithm of
the holonomy of its meridian is not zero. -/
theorem IsFigureEightDehnSurgeryCoefficient.log_ne_zero {z w : ℂ} {d : ℝ × ℝ}
    (h : IsFigureEightDehnSurgeryCoefficient z w d) : log (w * (1 - z)) ≠ 0 :=
  h.2.2.2.1.ne_zero 0

/-- For a structure with a generalized Dehn surgery coefficient the logarithm `v` is no real
multiple of the logarithm `u`. -/
theorem IsFigureEightDehnSurgeryCoefficient.ne_real_mul {z w : ℂ} {d : ℝ × ℝ}
    (h : IsFigureEightDehnSurgeryCoefficient z w d) (r : ℝ) :
    2 * log (z * (1 - z)) ≠ r * log (w * (1 - z)) := by
  intro hr
  have := (LinearIndependent.pair_iff.1 h.2.2.2.1) r (-1) (by
    rw [hr]
    simp)
  exact one_ne_zero (neg_eq_zero.1 this.2)

/-- A generalized Dehn surgery coefficient is never the pair `(0, 0)`. -/
theorem IsFigureEightDehnSurgeryCoefficient.ne_zero {z w : ℂ} {d : ℝ × ℝ}
    (h : IsFigureEightDehnSurgeryCoefficient z w d) : d ≠ (0, 0) := by
  rintro rfl
  have h2 := congrArg Complex.im h.2.2.2.2
  simp [Real.pi_pos.ne'] at h2

/-- If the generalized Dehn surgery coefficient is `(n, 0)` for a natural number `n`, the
holonomy `w (1 - z)` of the meridian is an `n`-th root of unity: a rotation by `2 π / n`. -/
theorem IsFigureEightDehnSurgeryCoefficient.pow_eq_one {z w : ℂ} {n : ℕ}
    (h : IsFigureEightDehnSurgeryCoefficient z w ((n : ℝ), 0)) : (w * (1 - z)) ^ n = 1 := by
  have hne : w * (1 - z) ≠ 0 := by
    intro h0
    exact IsFigureEightDehnSurgeryCoefficient.log_ne_zero h (by rw [h0, log_zero])
  have h2 := h.2.2.2.2
  simp only [ofReal_natCast, ofReal_zero, zero_mul, add_zero] at h2
  rw [← exp_log hne, ← exp_nat_mul, h2, exp_two_pi_mul_I]

end Hyperbolic.FigureEightSurgerySanity
