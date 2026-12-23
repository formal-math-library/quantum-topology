/-
The linking numbers of the leaves that replace a box.
-/
import Canon.Topology.Knot.LinkingNumber

/-!
# Linking numbers of ovals

An oval spans a flat disc.  A knot which crosses this disc once has the linking number `1` or `-1`
with the oval.  So a flat oval and a smaller tilted one, which lies across its upper edge, have
linking number `1` or `-1`, as the tilt says, if both run anticlockwise seen from above.

## Main results

* `ComplementaryLemmas.LeafLinking.isLinkingNumber_of_crosses_once`: a knot which crosses a flat disc once.
* `ComplementaryLemmas.LeafLinking.isLinkingNumber_flat_tilted`: the two linked ovals.
* `ComplementaryLemmas.LeafLinking.eq_flat`, `eq_tilted`: these ovals are known by their values.
-/

noncomputable section

open Function Set Metric Real ParametrizedKnot
open scoped ContDiff

namespace ComplementaryLemmas.LeafLinking

/-- The derivative of `t ↦ p + cos t • e + sin t • f`. -/
theorem hasDerivAt_oval (p e f : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun t => p + (cos t • e + sin t • f)) (-sin t • e + cos t • f) t :=
  (((hasDerivAt_cos t).smul_const e).add ((hasDerivAt_sin t).smul_const f)).const_add p

/-- The oval with the centre `p` and the half-axes `e` and `f`. -/
def oval (p e f : EuclideanSpace ℝ (Fin 3)) (h : ∀ a b : ℝ, a • e + b • f = 0 → a = 0 ∧ b = 0) :
    ParametrizedKnot where
  toFun z := p + ((z : ℂ).re • e + (z : ℂ).im • f)
  injective' z w hzw := by
    have h1 := add_left_cancel hzw
    have h2 : ((z : ℂ).re - (w : ℂ).re) • e + ((z : ℂ).im - (w : ℂ).im) • f = 0 := by
      rw [sub_smul, sub_smul, sub_add_sub_comm, h1, sub_self]
    obtain ⟨h3, h4⟩ := h _ _ h2
    exact Circle.ext (Complex.ext (sub_eq_zero.1 h3) (sub_eq_zero.1 h4))
  contDiff' := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    fun_prop
  deriv_ne_zero' t := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [(hasDerivAt_oval _ _ _ t).deriv]
    intro h0
    obtain ⟨h1, h2⟩ := h _ _ h0
    have := sin_sq_add_cos_sq t
    rw [neg_eq_zero.1 h1, h2] at this
    norm_num at this

variable {p e f : EuclideanSpace ℝ (Fin 3)} {h : ∀ a b : ℝ, a • e + b • f = 0 → a = 0 ∧ b = 0}

/-- The velocity of an oval. -/
theorem velocity_oval (t : ℝ) : (oval p e f h).velocity t = -sin t • e + cos t • f := by
  have h1 : (fun t => oval p e f h (Circle.exp t)) = fun t => p + (cos t • e + sin t • f) := by
    funext t
    rw [← Complex.exp_ofReal_mul_I_re, ← Complex.exp_ofReal_mul_I_im, ← Circle.coe_exp]
    rfl
  rw [ParametrizedKnot.velocity, h1]
  exact (hasDerivAt_oval _ _ _ t).deriv

/-- The linear part of the flat disc spanned by an oval. -/
def flatMap (e f : EuclideanSpace ℝ (Fin 3)) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Complex.reCLM.smulRight e + Complex.imCLM.smulRight f

/-- The flat disc spanned by an oval. -/
def flatDisk : (oval p e f h).SpanningDisk where
  toFun w := p + flatMap e f w
  contDiff' := contDiff_const.add (flatMap e f).contDiff
  injective_fderiv' w _ a b hab := by
    rw [fderiv_const_add, ContinuousLinearMap.fderiv] at hab
    have h1 : flatMap e f (a - b) = 0 := by rw [map_sub, hab, sub_self]
    obtain ⟨h2, h3⟩ := h (a - b).re (a - b).im h1
    exact sub_eq_zero.1 (Complex.ext h2 h3)
  boundary' _ := rfl

/-- The frame determinant of the flat disc. -/
theorem frameDet_flatDisk (B : ParametrizedKnot) (w : ℂ) (t : ℝ) :
    (flatDisk (p := p) (h := h)).frameDet B w t =
      Matrix.det (Matrix.of ![⇑e, ⇑f, ⇑(B.velocity t)]) := by
  have h1 : fderiv ℝ (flatDisk (p := p) (h := h)).toFun w = flatMap e f := by
    show fderiv ℝ (fun w => p + flatMap e f w) w = _
    rw [fderiv_const_add, ContinuousLinearMap.fderiv]
  have h2 : flatMap e f 1 = e := by simp [flatMap]
  have h3 : flatMap e f Complex.I = f := by simp [flatMap]
  rw [SpanningDisk.frameDet, h1, h2, h3]

/-- **The linking number with a flat oval.**  If a knot crosses the flat disc of an oval in one
point only, inside the disc, then their linking number is the sign of the crossing. -/
theorem isLinkingNumber_of_crosses_once {B : ParametrizedKnot} {w₀ : ℂ} (hw₀ : ‖w₀‖ < 1)
    (hB : ∃ t, p + (w₀.re • e + w₀.im • f) = B (Circle.exp t)) {n : ℤ} (hn : n = 1 ∨ n = -1)
    (hone : ∀ w : ℂ, ‖w‖ ≤ 1 → ∀ t, p + (w.re • e + w.im • f) = B (Circle.exp t) →
      w = w₀ ∧ 0 < n * Matrix.det (Matrix.of ![⇑e, ⇑f, ⇑(B.velocity t)])) :
    (oval p e f h).IsLinkingNumber B n := by
  set D : (oval p e f h).SpanningDisk := flatDisk with hD
  obtain ⟨t₀, ht₀⟩ := hB
  have hint : D.intersections B = {w₀} := by
    refine eq_singleton_iff_unique_mem.2 ⟨⟨mem_closedBall_zero_iff.2 hw₀.le, _, ht₀.symm⟩, ?_⟩
    rintro w ⟨hw, z, hz⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact (hone w (mem_closedBall_zero_iff.1 hw) t hz.symm).1
  have hdet : ∀ w ∈ closedBall (0 : ℂ) 1, ∀ t, D.toFun w = B (Circle.exp t) →
      0 < n * D.frameDet B w t := fun w hw t ht => by
    rw [hD, frameDet_flatDisk]
    exact (hone w (mem_closedBall_zero_iff.1 hw) t ht).2
  have hw₀' : w₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw₀.le
  refine ⟨?_, D, ⟨hint ▸ finite_singleton _, fun w hw t ht h0 => ?_⟩, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z'
    have h1 := (hone (z : ℂ) (Circle.norm_coe z).le t hz'.symm).1
    rw [← h1, Circle.norm_coe] at hw₀
    exact lt_irrefl _ hw₀
  · have h1 := hdet w hw.1 t ht
    rw [h0, mul_zero] at h1
    exact lt_irrefl _ h1
  · rw [SpanningDisk.intersectionNumber, hint, finsum_mem_singleton, SpanningDisk.localSign]
    have h1 := hdet w₀ hw₀' t₀ ht₀
    rcases hn with rfl | rfl
    · push_cast at h1
      exact if_pos ⟨t₀, ht₀, by linarith⟩
    · push_cast at h1
      refine (if_neg ?_).trans (if_pos ⟨t₀, ht₀, by linarith⟩)
      rintro ⟨t, ht, h2⟩
      have h3 := hdet w₀ hw₀' t ht
      push_cast at h3
      linarith

/-- The flat ellipse with the half-axes `2 r` and `r`, anticlockwise seen from above. -/
def flat (r : ℝ) (hr : r ≠ 0) : ParametrizedKnot :=
  oval 0 !₂[2 * r, 0, 0] !₂[0, r, 0] fun a b h => by
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    simp [hr] at h0 h1
    exact ⟨h0, h1⟩

/-- The curve over the circle of radius `r` about `(c, 1)`, anticlockwise seen from above, in the
plane with the slope `s` through the line over `(c, 1)` in the second direction. -/
def tilted (c s r : ℝ) (hr : r ≠ 0) : ParametrizedKnot :=
  oval !₂[c, 1, 0] !₂[r, 0, s * r] !₂[0, r, 0] fun a b h => by
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    simp [hr] at h0 h1
    exact ⟨h0, h1⟩

/-- The flat ellipse in coordinates. -/
theorem flat_apply (r : ℝ) (hr : r ≠ 0) (z : Circle) :
    flat r hr z = !₂[2 * r * (z : ℂ).re, r * (z : ℂ).im, 0] := by
  show 0 + ((z : ℂ).re • !₂[2 * r, 0, 0] + (z : ℂ).im • !₂[0, r, 0]) = _
  ext i
  fin_cases i <;> simp [mul_comm]

/-- The tilted curve in coordinates. -/
theorem tilted_apply (c s r : ℝ) (hr : r ≠ 0) (z : Circle) :
    tilted c s r hr z = !₂[c + r * (z : ℂ).re, 1 + r * (z : ℂ).im, s * (r * (z : ℂ).re)] := by
  show !₂[c, 1, 0] + ((z : ℂ).re • !₂[r, 0, s * r] + (z : ℂ).im • !₂[0, r, 0]) = _
  ext i
  fin_cases i <;> simp [mul_comm, mul_left_comm]

/-- A knot with the values of the flat ellipse is the flat ellipse. -/
theorem eq_flat {A : ParametrizedKnot} {r : ℝ} (hr : r ≠ 0)
    (h : ∀ z : Circle, A z 0 = 2 * r * (z : ℂ).re ∧ A z 1 = r * (z : ℂ).im ∧ A z 2 = 0) :
    A = flat r hr := by
  refine DFunLike.ext _ _ fun z => ?_
  rw [flat_apply]
  ext i
  fin_cases i
  exacts [(h z).1, (h z).2.1, (h z).2.2]

/-- A knot over the same circle and in the same plane as the tilted curve is the tilted curve. -/
theorem eq_tilted {B : ParametrizedKnot} {c s r : ℝ} (hr : r ≠ 0)
    (h : ∀ z : Circle, B z 0 = c + r * (z : ℂ).re ∧ B z 1 = 1 + r * (z : ℂ).im ∧
      B z 2 = s * (B z 0 - c)) : B = tilted c s r hr := by
  refine DFunLike.ext _ _ fun z => ?_
  obtain ⟨h0, h1, h2⟩ := h z
  rw [h0, add_sub_cancel_left] at h2
  rw [tilted_apply]
  ext i
  fin_cases i
  exacts [h0, h1, h2]

/-- **The linking number of the leaves of a box.**  The flat ellipse and the tilted curve are linked
once.  Their linking number is the sign of the slope. -/
theorem isLinkingNumber_flat_tilted {c s r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hr1 : r ≤ 1)
    (hc : (c / (2 * r)) ^ 2 + ((1 - r') / r) ^ 2 < 1) {n : ℤ} (hn : n = 1 ∨ n = -1)
    (hs : 0 < n * s) : (flat r hr.ne').IsLinkingNumber (tilted c s r' hr'.ne') n := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  refine isLinkingNumber_of_crosses_once (w₀ := ⟨c / (2 * r), (1 - r') / r⟩) ?_ ⟨-(π / 2), ?_⟩ hn ?_
  · have h1 := Complex.sq_norm ⟨c / (2 * r), (1 - r') / r⟩
    rw [Complex.normSq_mk, ← sq, ← sq] at h1
    nlinarith [norm_nonneg (⟨c / (2 * r), (1 - r') / r⟩ : ℂ)]
  · rw [tilted_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ext i
    fin_cases i <;> simp <;> field_simp
    ring
  · intro w hw t h
    rw [tilted_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    have h2 := congrArg (· 2) h
    simp [hs0, hr'.ne'] at h0 h1 h2
    have h3 := (abs_le.1 ((Complex.abs_im_le_norm w).trans hw)).2
    have h4 : (sin t - 1) * (sin t + 1) = 0 := by
      have := sin_sq_add_cos_sq t
      rw [h2] at this
      linear_combination this
    have h5 : sin t = -1 := by
      rcases mul_eq_zero.1 h4 with h5 | h5
      · nlinarith
      · linarith
    rw [h2, mul_zero, add_zero] at h0
    rw [h5] at h1
    refine ⟨Complex.ext ?_ ?_, ?_⟩
    · show w.re = c / (2 * r)
      rw [← h0]
      field_simp
    · show w.im = (1 - r') / r
      rw [eq_div_iff hr.ne']
      linarith
    · rw [tilted, velocity_oval, h5, h2]
      simp [Matrix.det_fin_three]
      have := mul_pos (mul_pos (mul_pos two_pos hr) hr) (mul_pos hs hr')
      nlinarith

end ComplementaryLemmas.LeafLinking
