/-
Tests for the lifted Dehn surgery invariant of the figure-eight knot complement.
-/
import Canon.Hyperbolic.FigureEightLiftedInvariant
import Canon.Lemmas.Hyperbolic.FigureEightShapes

/-!
# Tests for `FigureEight.liftedDehnSurgeryInvariant`

* The invariant is the pair `d` exactly when `d` is the generalized Dehn surgery coefficient of
  the structure, which is unique (`liftedDehnSurgeryInvariant_eq_coe_iff`, `coefficient_unique`),
  and `∞` exactly when there is none (`liftedDehnSurgeryInvariant_eq_infty_iff`).
* On the source's domain, the shapes with positive imaginary parts that satisfy the gluing
  equation `z (1 - z) w (1 - w) = 1`, the shape `w` determines `z` (`eq_of_gluing_of_im_pos`),
  the lifted holonomies are the sums of the logarithms of the corner parameters
  (`log_meridian_of_im_pos`, `log_longitude_of_im_pos`), with angles of rotation in `(-π, π)`
  and `(-2 π, 2 π)` (`abs_im_log_lt_of_im_pos`), and the invariant is the pair `(μ, λ)` exactly
  when they are linearly independent over the real numbers and
  `μ H̃(m) + λ H̃(l) = 2 π i` (`liftedDehnSurgeryInvariant_eq_coe_iff_of_im_pos`,
  `liftedDehnSurgeryInvariant_ne_infty_iff_of_im_pos`, `liftedDehnSurgeryInvariant_eq_formula`).
* Values: `∞` at the complete structure (`liftedDehnSurgeryInvariant_complete`), the only
  point of the domain where the lifted holonomy of the meridian is zero
  (`eq_complete_of_log_meridian_eq_zero`); `(6, 0)` and `(0, π / arccos (1 / 8))` at two
  points of the domain (`liftedDehnSurgeryInvariant_six`, `liftedDehnSurgeryInvariant_arccos`);
  the default `∞` away from the domain (`liftedDehnSurgeryInvariant_two_neg_two`,
  `liftedDehnSurgeryInvariant_of_im_nonpos`, `liftedDehnSurgeryInvariant_lower`).
* The sign is determined (`liftedDehnSurgeryInvariant_ne_neg`), the origin is not a value
  (`liftedDehnSurgeryInvariant_ne_zero`), exchanging the two tetrahedra changes the sign
  (`liftedDehnSurgeryInvariant_swap`), and the value `(n, 0)` makes the holonomy of the meridian
  an `n`-th root of unity (`pow_eq_one_of_liftedDehnSurgeryInvariant_eq`).
-/

namespace FigureEight.LiftedInvariantSanity

open Complex Hyperbolic Hyperbolic.FigureEightShapes
open scoped OnePoint

/-- A structure has at most one generalized Dehn surgery coefficient. -/
theorem coefficient_unique {z w : ℂ} {d d' : ℝ × ℝ}
    (h : IsFigureEightDehnSurgeryCoefficient z w d)
    (h' : IsFigureEightDehnSurgeryCoefficient z w d') : d = d' := by
  have key := LinearIndependent.pair_iff.1 h.2.2.2.1 (d.1 - d'.1) (d.2 - d'.2) (by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    linear_combination h.2.2.2.2 - h'.2.2.2.2)
  exact Prod.ext (sub_eq_zero.1 key.1) (sub_eq_zero.1 key.2)

/-- The invariant is the pair `d` exactly when `d` is the generalized Dehn surgery coefficient of
the structure; in particular the invariant does not depend on a choice. -/
theorem liftedDehnSurgeryInvariant_eq_coe_iff {z w : ℂ} {d : ℝ × ℝ} :
    liftedDehnSurgeryInvariant z w = (d : OnePoint (ℝ × ℝ)) ↔
      IsFigureEightDehnSurgeryCoefficient z w d := by
  unfold liftedDehnSurgeryInvariant
  split_ifs with h
  · rw [OnePoint.coe_eq_coe]
    constructor
    · rintro rfl
      exact h.exists.choose_spec
    · intro hd
      exact coefficient_unique h.exists.choose_spec hd
  · constructor
    · intro h1
      exact absurd h1 (OnePoint.infty_ne_coe d)
    · intro hd
      exact absurd ⟨d, hd, fun d' hd' => coefficient_unique hd' hd⟩ h

/-- The invariant is `∞` exactly when the structure has no generalized Dehn surgery
coefficient. -/
theorem liftedDehnSurgeryInvariant_eq_infty_iff {z w : ℂ} :
    liftedDehnSurgeryInvariant z w = ∞ ↔
      ∀ d, ¬ IsFigureEightDehnSurgeryCoefficient z w d := by
  constructor
  · intro h d hd
    rw [liftedDehnSurgeryInvariant_eq_coe_iff.2 hd] at h
    exact OnePoint.coe_ne_infty d h
  · intro h
    unfold liftedDehnSurgeryInvariant
    rw [dif_neg]
    rintro ⟨d, hd, -⟩
    exact h d hd

/-! ### The lifted holonomies at shapes with positive imaginary parts -/

/-- The argument of a complex number with positive imaginary part is between `0` and `π`. -/
theorem arg_mem_Ioo_of_im_pos {z : ℂ} (hz : 0 < z.im) : arg z ∈ Set.Ioo 0 Real.pi := by
  refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 hz.le) fun h => ?_,
    lt_of_le_of_ne (arg_le_pi z) fun h => ?_⟩
  · exact hz.ne' (arg_eq_zero_iff.1 h.symm).2
  · exact hz.ne' (arg_eq_pi_iff.1 h).2

/-- The argument of `1 - z` for `z` with positive imaginary part is between `-π` and `0`. -/
theorem arg_one_sub_mem_Ioo_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    arg (1 - z) ∈ Set.Ioo (-Real.pi) 0 :=
  ⟨neg_pi_lt_arg _, arg_neg_iff.2 (by simpa using hz)⟩

/-- At shapes with positive imaginary parts the lifted holonomy of the meridian is the sum of
the principal logarithms of the two corner parameters `w` and `1 - z`. -/
theorem log_meridian_of_im_pos {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    log (w * (1 - z)) = log w + log (1 - z) := by
  have h1 := arg_mem_Ioo_of_im_pos hw
  have h2 := arg_one_sub_mem_Ioo_of_im_pos hz
  refine (log_mul_eq_add_log_iff ?_ ?_).2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  · rintro rfl
    simp at hw
  · intro h
    have := congrArg Complex.im h
    simp at this
    exact hz.ne' this

/-- At a shape with positive imaginary part the lifted holonomy of the longitude is twice the
sum of the principal logarithms of the corner parameters `z` and `1 - z`. -/
theorem log_longitude_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    2 * log (z * (1 - z)) = 2 * log z + 2 * log (1 - z) := by
  rw [log_meridian_of_im_pos hz hz, mul_add]

/-- At shapes with positive imaginary parts the imaginary parts of the lifted holonomies, the
angles of rotation, are in `(-π, π)` for the meridian and in `(-2 π, 2 π)` for the longitude. -/
theorem abs_im_log_lt_of_im_pos {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    |(log (w * (1 - z))).im| < Real.pi ∧ |(2 * log (z * (1 - z))).im| < 2 * Real.pi := by
  have h1 := arg_mem_Ioo_of_im_pos hw
  have h2 := arg_one_sub_mem_Ioo_of_im_pos hz
  have h3 := arg_mem_Ioo_of_im_pos hz
  rw [log_meridian_of_im_pos hz hw, log_meridian_of_im_pos hz hz]
  simp only [add_im, log_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]
  exact ⟨abs_lt.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩,
    abs_lt.2 ⟨by linarith [h3.1, h2.1], by linarith [h3.2, h2.2]⟩⟩

/-- The source's form `z (1 - z) w (1 - w) = 1` of the gluing equation is the form used here. -/
theorem gluing_iff (z w : ℂ) :
    z * (1 - z) * (w * (1 - w)) = 1 ↔ z * w * (z - 1) * (w - 1) = 1 := by
  constructor <;> intro h <;> linear_combination h

/-- The shape `w` determines the shape `z`: for a given `w` the gluing equation has at most one
solution `z` with positive imaginary part. -/
theorem eq_of_gluing_of_im_pos {z z' w : ℂ} (hz : 0 < z.im) (hz' : 0 < z'.im)
    (h : z * (1 - z) * (w * (1 - w)) = 1) (h' : z' * (1 - z') * (w * (1 - w)) = 1) : z = z' := by
  have hw : w * (1 - w) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  have h2 : (z - z') * (1 - z - z') = 0 := by
    have h3 : (z * (1 - z) - z' * (1 - z')) * (w * (1 - w)) = 0 := by
      linear_combination h - h'
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linear_combination h4
    · exact absurd h4 hw
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact sub_eq_zero.1 h3
  · have h4 := congrArg Complex.im h3
    simp at h4
    linarith

/-- On the source's domain the invariant is the pair `(μ, λ)` exactly when the lifted holonomies
`H̃(m) = log w + log (1 - z)` and `H̃(l) = 2 log z + 2 log (1 - z)`, the sums of the logarithms
of the corner parameters, are linearly independent over the real numbers and satisfy
`μ H̃(m) + λ H̃(l) = 2 π i`. -/
theorem liftedDehnSurgeryInvariant_eq_coe_iff_of_im_pos {z w : ℂ} (hz : 0 < z.im)
    (hw : 0 < w.im) (hg : z * (1 - z) * (w * (1 - w)) = 1) (d : ℝ × ℝ) :
    liftedDehnSurgeryInvariant z w = (d : OnePoint (ℝ × ℝ)) ↔
      LinearIndependent ℝ ![log w + log (1 - z), 2 * log z + 2 * log (1 - z)] ∧
        d.1 * (log w + log (1 - z)) + d.2 * (2 * log z + 2 * log (1 - z)) =
          2 * Real.pi * I := by
  rw [liftedDehnSurgeryInvariant_eq_coe_iff, IsFigureEightDehnSurgeryCoefficient,
    log_longitude_of_im_pos hz, log_meridian_of_im_pos hz hw]
  exact ⟨fun h => h.2.2.2, fun h => ⟨hz, hw, (gluing_iff z w).1 hg, h⟩⟩

/-! ### Values -/

/-- The complete structure, with both shapes equal to `(1 + √3 i) / 2`, has the invariant `∞`. -/
theorem liftedDehnSurgeryInvariant_complete :
    liftedDehnSurgeryInvariant ((1 + (√3 : ℝ) * I) / 2) ((1 + (√3 : ℝ) * I) / 2) = ∞ := by
  rw [liftedDehnSurgeryInvariant_eq_infty_iff]
  rintro d ⟨-, -, -, -, h⟩
  rw [complete_mul, log_one, mul_zero, mul_zero, mul_zero, add_zero] at h
  have h2 := congrArg Complex.im h
  simp [Real.pi_pos.ne'] at h2

/-- The shapes `z = (1 + (2 - √3) i) / 2` and `w = (1 + (2 + √3) i) / 2` are in the source's
domain: their imaginary parts are positive and they satisfy the gluing equation. -/
theorem six_mem_domain :
    0 < ((1 + (2 - √3 : ℝ) * I) / 2).im ∧ 0 < ((1 + (2 + √3 : ℝ) * I) / 2).im ∧
      ((1 + (2 - √3 : ℝ) * I) / 2) * (1 - (1 + (2 - √3 : ℝ) * I) / 2) *
        (((1 + (2 + √3 : ℝ) * I) / 2) * (1 - (1 + (2 + √3 : ℝ) * I) / 2)) = 1 := by
  refine ⟨?_, ?_, (gluing_iff _ _).2 six_gluing⟩
  · simp
    nlinarith [sqrt_three_mul_self, Real.sqrt_nonneg 3]
  · simp
    positivity

/-- At the shapes `z = (1 + (2 - √3) i) / 2` and `w = (1 + (2 + √3) i) / 2` the lifted holonomy of
the meridian is the rotation through `π / 3` and that of the longitude is a translation, so that
the invariant is `(6, 0)`. -/
theorem liftedDehnSurgeryInvariant_six :
    liftedDehnSurgeryInvariant ((1 + (2 - √3 : ℝ) * I) / 2) ((1 + (2 + √3 : ℝ) * I) / 2) =
      (((6, 0) : ℝ × ℝ) : OnePoint (ℝ × ℝ)) := by
  rw [liftedDehnSurgeryInvariant_eq_coe_iff]
  refine ⟨six_im_left, six_im_right, six_gluing, ?_, ?_⟩
  · rw [six_meridian, six_longitude, linearIndependent_pair_iff_det_ne_zero]
    simp only [mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      mul_one, zero_mul, sub_zero, add_zero, zero_sub]
    intro h
    have h2 : Real.pi * Real.log (2 - √3) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact Real.pi_pos.ne' h3
    · exact log_two_sub_sqrt_three_ne_zero h3
  · rw [six_meridian, six_longitude]
    push_cast
    ring

/-- At the shapes `z = (-1 + √7 i) / 4` and `w = (5 + √7 i) / 4`, which have positive imaginary
parts, the lifted holonomy of the meridian is the translation by `log 2` and that of the
longitude is the rotation through `2 arccos (1 / 8)`, so that the invariant is
`(0, π / arccos (1 / 8))`. -/
theorem liftedDehnSurgeryInvariant_arccos :
    liftedDehnSurgeryInvariant ((-1 + (√7 : ℝ) * I) / 4) ((5 + (√7 : ℝ) * I) / 4) =
      (((0, Real.pi / Real.arccos (1 / 8)) : ℝ × ℝ) : OnePoint (ℝ × ℝ)) := by
  have ha := arccos_one_div_eight_pos
  rw [liftedDehnSurgeryInvariant_eq_coe_iff]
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

/-- Away from the source's domain the value is a default: the real numbers `z = 2` and `w = -2`
do not satisfy the gluing equation, and the value is `∞`. -/
theorem liftedDehnSurgeryInvariant_two_neg_two :
    liftedDehnSurgeryInvariant 2 (-2) = ∞ := by
  rw [liftedDehnSurgeryInvariant_eq_infty_iff]
  rintro d ⟨-, -, h, -⟩
  norm_num at h

/-- Away from the upper half plane the value is the default `∞`: a pair of shapes of which one
has a non-positive imaginary part has no generalized Dehn surgery coefficient. -/
theorem liftedDehnSurgeryInvariant_of_im_nonpos {z w : ℂ} (h : z.im ≤ 0 ∨ w.im ≤ 0) :
    liftedDehnSurgeryInvariant z w = ∞ := by
  rw [liftedDehnSurgeryInvariant_eq_infty_iff]
  rintro d ⟨hz, hw, -⟩
  rcases h with h | h
  · exact absurd hz (not_lt.2 h)
  · exact absurd hw (not_lt.2 h)

/-- The complex conjugates `z = (1 - (2 - √3) i) / 2` and `w = (1 - (2 + √3) i) / 2` of the
shapes with the invariant `(6, 0)` solve the gluing equation, and `-6 u = 2 π i` for their
logarithms `u = -π i / 3` and `v = 2 log (2 - √3)`, but they lie in the lower half plane, away
from the source's domain: the value there is the default `∞`, not `(-6, 0)`. -/
theorem liftedDehnSurgeryInvariant_lower :
    liftedDehnSurgeryInvariant ((1 - (2 - √3 : ℝ) * I) / 2) ((1 - (2 + √3 : ℝ) * I) / 2) = ∞ :=
  liftedDehnSurgeryInvariant_of_im_nonpos (Or.inl lowerLeft_im_left.le)

/-! ### Properties -/

/-- The invariant is never the origin of the plane. -/
theorem liftedDehnSurgeryInvariant_ne_zero (z w : ℂ) :
    liftedDehnSurgeryInvariant z w ≠ (((0, 0) : ℝ × ℝ) : OnePoint (ℝ × ℝ)) := by
  rw [Ne, liftedDehnSurgeryInvariant_eq_coe_iff]
  rintro ⟨-, -, -, -, h⟩
  have h2 := congrArg Complex.im h
  simp [Real.pi_pos.ne'] at h2

/-- The sign of the invariant is determined: the opposite pair `-(μ, λ)`, for which
`μ H̃(m) + λ H̃(l)` is the rotation through `-2 π`, is not the invariant. -/
theorem liftedDehnSurgeryInvariant_ne_neg {z w : ℂ} {d : ℝ × ℝ}
    (h : liftedDehnSurgeryInvariant z w = (d : OnePoint (ℝ × ℝ))) :
    (-d).1 * log (w * (1 - z)) + (-d).2 * (2 * log (z * (1 - z))) = -(2 * Real.pi * I) ∧
      liftedDehnSurgeryInvariant z w ≠ ((-d : ℝ × ℝ) : OnePoint (ℝ × ℝ)) := by
  have hd := liftedDehnSurgeryInvariant_eq_coe_iff.1 h
  refine ⟨?_, fun h' => ?_⟩
  · rw [Prod.fst_neg, Prod.snd_neg]
    push_cast
    linear_combination -hd.2.2.2.2
  · have h2 : d = -d := OnePoint.coe_injective (h.symm.trans h')
    have h3 : d = (0, 0) := by
      ext
      · have := congrArg Prod.fst h2
        simp only [Prod.fst_neg] at this
        show d.1 = 0
        linarith
      · have := congrArg Prod.snd h2
        simp only [Prod.snd_neg] at this
        show d.2 = 0
        linarith
    rw [h3] at h
    exact liftedDehnSurgeryInvariant_ne_zero z w h

/-- On the source's domain the lifted holonomy of the meridian is zero only for the complete
structure `z = w = (1 + √3 i) / 2`. -/
theorem eq_complete_of_log_meridian_eq_zero {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (hg : z * (1 - z) * (w * (1 - w)) = 1) (hu : log (w * (1 - z)) = 0) :
    z = (1 + (√3 : ℝ) * I) / 2 ∧ w = (1 + (√3 : ℝ) * I) / 2 := by
  have hne : w * (1 - z) ≠ 0 := by
    intro h0
    have h1 : z * (1 - z) * (w * (1 - w)) = z * (1 - w) * (w * (1 - z)) := by ring
    rw [h1, h0, mul_zero] at hg
    exact zero_ne_one hg
  have h1 : w * (1 - z) = 1 := by
    rw [← exp_log hne, hu, exp_zero]
  have h2 : z * (1 - w) = 1 := by linear_combination hg - z * (1 - w) * h1
  have hzw : z = w := by linear_combination h2 - h1
  subst hzw
  have h3 : z = (1 + (√3 : ℝ) * I) / 2 := by
    have h4 : (z - (1 + (√3 : ℝ) * I) / 2) * (z - (1 - (√3 : ℝ) * I) / 2) = 0 := by
      have h5 : ((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) = 3 := by
        rw [← ofReal_mul, sqrt_three_mul_self]
        norm_num
      linear_combination -h1 - I * I / 4 * h5 - 3 / 4 * I_mul_I
    rcases mul_eq_zero.1 h4 with h6 | h6
    · exact sub_eq_zero.1 h6
    · have h7 := congrArg Complex.im (sub_eq_zero.1 h6)
      simp at h7
      have := Real.sqrt_nonneg 3
      linarith
  exact ⟨h3, h3⟩

/-- Exchanging the two tetrahedra, the involution of the source's domain that interchanges the
solutions `z` and `w` of the gluing equation, inverts both holonomies and so takes the invariant
`(μ, λ)` to `(-μ, -λ)`. -/
theorem liftedDehnSurgeryInvariant_swap {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    {d : ℝ × ℝ} (h : liftedDehnSurgeryInvariant z w = (d : OnePoint (ℝ × ℝ))) :
    liftedDehnSurgeryInvariant w z = ((-d : ℝ × ℝ) : OnePoint (ℝ × ℝ)) := by
  rw [liftedDehnSurgeryInvariant_eq_coe_iff] at h ⊢
  obtain ⟨-, -, hg, hi, he⟩ := h
  have hg' : z * (1 - z) * (w * (1 - w)) = 1 := (gluing_iff z w).2 hg
  have h1 : z * (1 - w) = (w * (1 - z))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by linear_combination hg')
  have h2 : w * (1 - w) = (z * (1 - z))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by linear_combination hg')
  have ha1 : arg (w * (1 - z)) ≠ Real.pi := by
    have := (abs_lt.1 (abs_im_log_lt_of_im_pos hz hw).1).2
    rw [log_im] at this
    exact this.ne
  have ha2 : arg (z * (1 - z)) ≠ Real.pi := by
    have := (abs_lt.1 (abs_im_log_lt_of_im_pos hz hz).1).2
    rw [log_im] at this
    exact this.ne
  have hu : log (z * (1 - w)) = -log (w * (1 - z)) := by rw [h1, log_inv _ ha1]
  have hv : log (w * (1 - w)) = -log (z * (1 - z)) := by rw [h2, log_inv _ ha2]
  refine ⟨hw, hz, by linear_combination hg, ?_, ?_⟩
  · rw [hu, hv, LinearIndependent.pair_iff]
    intro s t hst
    refine LinearIndependent.pair_iff.1 hi s t ?_
    simp only [Complex.real_smul] at hst ⊢
    linear_combination -hst
  · rw [hu, hv, Prod.fst_neg, Prod.snd_neg]
    push_cast
    linear_combination he

/-- The invariant by a formula: for a solution of the gluing equation in the upper half plane
whose lifted holonomies `u` of the meridian and `v` of the longitude have
`D = re u * im v - im u * re v` not zero, the invariant is the pair
`(-2 π re v / D, 2 π re u / D)`. -/
theorem liftedDehnSurgeryInvariant_eq_formula {z w u v : ℂ} (hu : u = log (w * (1 - z)))
    (hv : v = 2 * log (z * (1 - z))) (hz : 0 < z.im) (hw : 0 < w.im)
    (hg : z * w * (z - 1) * (w - 1) = 1) (hD : u.re * v.im - u.im * v.re ≠ 0) :
    liftedDehnSurgeryInvariant z w =
      (((-(2 * Real.pi * v.re) / (u.re * v.im - u.im * v.re),
        2 * Real.pi * u.re / (u.re * v.im - u.im * v.re)) : ℝ × ℝ) : OnePoint (ℝ × ℝ)) := by
  subst hu hv
  rw [liftedDehnSurgeryInvariant_eq_coe_iff]
  refine ⟨hz, hw, hg, (linearIndependent_pair_iff_det_ne_zero _ _).2 hD, ?_⟩
  rw [real_combination_eq_iff hD]
  have hx : (2 * (Real.pi : ℂ) * I).re = 0 := by simp
  have hx' : (2 * (Real.pi : ℂ) * I).im = 2 * Real.pi := by simp
  dsimp only
  rw [hx, hx']
  exact ⟨by ring, by ring⟩

/-- On the source's domain the invariant is a pair of real numbers, and not `∞`, exactly when
the lifted holonomies of the meridian and of the longitude are linearly independent over the
real numbers. -/
theorem liftedDehnSurgeryInvariant_ne_infty_iff_of_im_pos {z w : ℂ} (hz : 0 < z.im)
    (hw : 0 < w.im) (hg : z * (1 - z) * (w * (1 - w)) = 1) :
    liftedDehnSurgeryInvariant z w ≠ ∞ ↔
      LinearIndependent ℝ ![log w + log (1 - z), 2 * log z + 2 * log (1 - z)] := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := OnePoint.ne_infty_iff_exists.1 h
    exact ((liftedDehnSurgeryInvariant_eq_coe_iff_of_im_pos hz hw hg d).1 hd.symm).1
  · intro hi
    rw [← log_meridian_of_im_pos hz hw, ← log_longitude_of_im_pos hz,
      linearIndependent_pair_iff_det_ne_zero] at hi
    rw [liftedDehnSurgeryInvariant_eq_formula rfl rfl hz hw ((gluing_iff z w).1 hg) hi]
    exact OnePoint.coe_ne_infty _

/-- If the invariant is `(n, 0)` for a natural number `n`, the holonomy `w (1 - z)` of the
meridian is an `n`-th root of unity: the rotation through `2 π / n`. -/
theorem pow_eq_one_of_liftedDehnSurgeryInvariant_eq {z w : ℂ} {n : ℕ}
    (h : liftedDehnSurgeryInvariant z w = ((((n : ℝ), 0) : ℝ × ℝ) : OnePoint (ℝ × ℝ))) :
    (w * (1 - z)) ^ n = 1 := by
  obtain ⟨-, -, -, hi, he⟩ := liftedDehnSurgeryInvariant_eq_coe_iff.1 h
  have hne : w * (1 - z) ≠ 0 := by
    intro h0
    exact hi.ne_zero 0 (by simp [h0])
  simp only [ofReal_natCast, ofReal_zero, zero_mul, add_zero] at he
  rw [← exp_log hne, ← exp_nat_mul, he, exp_two_pi_mul_I]

/-- The shapes `z = (-1 + √7 i) / 4` and `w = (5 + √7 i) / 4` are in the source's domain. -/
theorem arccos_mem_domain :
    0 < ((-1 + (√7 : ℝ) * I) / 4).im ∧ 0 < ((5 + (√7 : ℝ) * I) / 4).im ∧
      ((-1 + (√7 : ℝ) * I) / 4) * (1 - (-1 + (√7 : ℝ) * I) / 4) *
        (((5 + (√7 : ℝ) * I) / 4) * (1 - (5 + (√7 : ℝ) * I) / 4)) = 1 := by
  refine ⟨?_, ?_, (gluing_iff _ _).2 arccos_gluing⟩
  · simp
  · simp

end FigureEight.LiftedInvariantSanity
