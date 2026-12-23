/-
A homeomorphism of the torus which straightens the seam of the one-holed torus.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Surface

/-!
# Straightening the seam

In the coordinates of the one-holed torus the seam between the two holes of the pair of pants is
the graph `Re w = tilt (Re u)` over the first circle.  A homeomorphism of the torus, supported
in the band `|Re w| ≤ 13/20` of the upper half of the second circle, carries this graph to
`w = i`.  The band is interior to the surface.

## Main definitions

* `BordismPresentation.OneHoledTorus.straighten`: the homeomorphism.

## Main results

* `BordismPresentation.OneHoledTorus.straighten_graph`: the graph goes to `w = i`.
* `BordismPresentation.OneHoledTorus.straighten_of_outside`: off the band it is the identity.
-/

open Set Function

noncomputable section

namespace BordismPresentation.OneHoledTorus

/-- The real part of the seam over the point with real part `r` of the first circle. -/
def tilt (r : ℝ) : ℝ :=
  ((3 - r) - √(48 - 3 * (3 - r) ^ 2)) / 8

theorem continuous_tilt : Continuous tilt := by
  unfold tilt
  fun_prop

theorem abs_tilt_le {r : ℝ} (h1 : -1 ≤ r) (h2 : r ≤ 1) : |tilt r| ≤ 1 / 2 := by
  have hs := Real.sqrt_nonneg (48 - 3 * (3 - r) ^ 2)
  have hle : √(48 - 3 * (3 - r) ^ 2) ≤ (3 - r) + 4 :=
    (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
  rw [tilt, abs_le]
  constructor <;> linarith

/-- The seam solves the quadratic equation of the coordinates. -/
theorem tilt_spec {r : ℝ} (h1 : -1 ≤ r) (h2 : r ≤ 1) :
    ((3 - r) / 2 - tilt r) ^ 2 = 3 * (1 - tilt r ^ 2) := by
  have hs : √(48 - 3 * (3 - r) ^ 2) ^ 2 = 48 - 3 * (3 - r) ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  rw [tilt]
  linear_combination hs / 16

/-- The Möbius motion of the interval `[-1, 1]`. -/
def slide (σ t : ℝ) : ℝ :=
  (t - σ) / (1 - σ * t)

theorem slide_den_pos {σ t : ℝ} (hσ : |σ| < 1) (ht : |t| ≤ 1) : 0 < 1 - σ * t := by
  have h : |σ * t| ≤ |σ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg σ) ht
  linarith [le_abs_self (σ * t)]

theorem abs_slide_le {σ t : ℝ} (hσ : |σ| < 1) (ht : |t| ≤ 1) : |slide σ t| ≤ 1 := by
  have h := slide_den_pos hσ ht
  obtain ⟨h1, h2⟩ := abs_lt.1 hσ
  obtain ⟨h3, h4⟩ := abs_le.1 ht
  rw [slide, abs_le, le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> nlinarith

theorem abs_slide_lt {σ t : ℝ} (hσ : |σ| < 1) (ht : |t| < 1) : |slide σ t| < 1 := by
  have h := slide_den_pos hσ ht.le
  obtain ⟨h1, h2⟩ := abs_lt.1 hσ
  obtain ⟨h3, h4⟩ := abs_lt.1 ht
  rw [slide, abs_lt, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> nlinarith

theorem slide_neg_slide {σ t : ℝ} (hσ : |σ| < 1) (ht : |t| ≤ 1) :
    slide (-σ) (slide σ t) = t := by
  have h := (slide_den_pos hσ ht).ne'
  have h' := (slide_den_pos (σ := -σ) (by rwa [abs_neg]) (abs_slide_le hσ ht)).ne'
  rw [slide] at h' ⊢
  rw [slide, div_eq_iff h', neg_mul, sub_neg_eq_add, sub_neg_eq_add,
    div_add' _ _ _ h, mul_div_assoc', add_div' _ _ _ h, mul_div_assoc', div_left_inj' h]
  ring

/-- The height at which the band of the motion ends. -/
def bandRadius : ℝ := 13 / 20

/-- The real part after the motion by `σ` of a point of real part `R` of the upper half circle. -/
def moveRe (σ R : ℝ) : ℝ :=
  R + bandRadius * (slide σ (max (-1) (min 1 (R / bandRadius))) - max (-1) (min 1 (R / bandRadius)))

theorem abs_clamp (t : ℝ) : |max (-1) (min 1 t)| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp_of_abs_le {t : ℝ} (h : |t| ≤ 1) : max (-1) (min 1 t) = t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [min_eq_right h2, max_eq_right h1]

theorem moveRe_of_abs_le {σ R : ℝ} (hR : |R| ≤ bandRadius) :
    moveRe σ R = bandRadius * slide σ (R / bandRadius) := by
  have h : |R / bandRadius| ≤ 1 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < bandRadius by norm_num [bandRadius]),
      div_le_one (by norm_num [bandRadius])]
    exact hR
  rw [moveRe, clamp_of_abs_le h]
  field_simp [bandRadius]
  ring

theorem moveRe_of_le_abs {σ R : ℝ} (hσ : |σ| < 1) (hR : bandRadius ≤ |R|) : moveRe σ R = R := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hσ
  have hb : (0 : ℝ) < bandRadius := by norm_num [bandRadius]
  rcases le_abs.1 hR with h | h
  · have h' : 1 ≤ R / bandRadius := (one_le_div hb).2 h
    rw [moveRe, min_eq_left h', max_eq_right (by norm_num), slide, mul_one,
      div_self (by linarith), sub_self, mul_zero, add_zero]
  · have h' : R / bandRadius ≤ -1 := (div_le_iff₀ hb).2 (by linarith)
    rw [moveRe, min_eq_right (h'.trans (by norm_num)), max_eq_left h', slide,
      show (-1 : ℝ) - σ = -(1 - σ * -1) by ring, neg_div, div_self (by linarith), sub_self,
      mul_zero, add_zero]

theorem abs_moveRe_lt {σ R : ℝ} (hσ : |σ| < 1) (hR : |R| < bandRadius) :
    |moveRe σ R| < bandRadius := by
  have hb : (0 : ℝ) < bandRadius := by norm_num [bandRadius]
  rw [moveRe_of_abs_le hR.le, abs_mul, abs_of_pos hb]
  refine mul_lt_of_lt_one_right hb (abs_slide_lt hσ ?_)
  rwa [abs_div, abs_of_pos hb, div_lt_one hb]

theorem abs_moveRe_le_one {σ R : ℝ} (hσ : |σ| < 1) (hR : |R| ≤ 1) : |moveRe σ R| ≤ 1 := by
  rcases lt_or_ge |R| bandRadius with h | h
  · exact ((abs_moveRe_lt hσ h).le).trans (by norm_num [bandRadius])
  · rwa [moveRe_of_le_abs hσ h]

theorem moveRe_neg_moveRe {σ R : ℝ} (hσ : |σ| < 1) : moveRe (-σ) (moveRe σ R) = R := by
  have hb : (0 : ℝ) < bandRadius := by norm_num [bandRadius]
  rcases lt_or_ge |R| bandRadius with h | h
  · rw [moveRe_of_abs_le (abs_moveRe_lt hσ h).le, moveRe_of_abs_le h.le,
      mul_div_cancel_left₀ _ hb.ne', slide_neg_slide hσ (by
        rw [abs_div, abs_of_pos hb, div_le_one hb]; exact h.le), mul_div_cancel₀ _ hb.ne']
  · rw [moveRe_of_le_abs hσ h, moveRe_of_le_abs (by rwa [abs_neg]) h]

/-- The motion by `σ` of the second circle. -/
def moveW (σ : ℝ) (w : ℂ) : ℂ :=
  if w.im ≤ 0 then w else ⟨moveRe σ w.re, √(1 - moveRe σ w.re ^ 2)⟩

theorem circle_re_im (w : Circle) : (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 :=
  sq_add_sq (Circle.norm_coe w)

theorem abs_circle_re_le (w : Circle) : |(w : ℂ).re| ≤ 1 := by
  have := Complex.abs_re_le_norm (w : ℂ)
  rwa [Circle.norm_coe] at this

/-- Real points of the circle are off the band. -/
theorem band_le_of_im_eq_zero {w : Circle} (h : (w : ℂ).im = 0) :
    bandRadius ≤ |(w : ℂ).re| := by
  have h1 := circle_re_im w
  rw [h, mul_zero, add_zero] at h1
  rcases mul_self_eq_one_iff.1 h1 with e | e <;> rw [e] <;> norm_num [bandRadius]

/-- Off the band the motion is the identity. -/
theorem moveW_of_outside {σ : ℝ} (hσ : |σ| < 1) {w : Circle}
    (h : (w : ℂ).im ≤ 0 ∨ bandRadius ≤ |(w : ℂ).re|) : moveW σ w = w := by
  unfold moveW
  split_ifs with hi
  · rfl
  · rw [moveRe_of_le_abs hσ (h.resolve_left hi)]
    apply Complex.ext
    · rfl
    · show √(1 - (w : ℂ).re ^ 2) = _
      rw [show 1 - (w : ℂ).re ^ 2 = (w : ℂ).im ^ 2 by linear_combination - (circle_re_im w),
        Real.sqrt_sq (le_of_not_ge hi)]

theorem norm_moveW {σ : ℝ} (hσ : |σ| < 1) (w : Circle) : ‖moveW σ w‖ = 1 := by
  unfold moveW
  split_ifs
  · exact Circle.norm_coe w
  · have h := abs_moveRe_le_one hσ (abs_circle_re_le w)
    obtain ⟨h1, h2⟩ := abs_le.1 h
    rw [Complex.norm_def, Complex.normSq_mk, Real.mul_self_sqrt (by nlinarith)]
    norm_num [← sq]

theorem moveW_neg_moveW {σ : ℝ} (hσ : |σ| < 1) (w : Circle) :
    moveW (-σ) (moveW σ w) = w := by
  by_cases h : (w : ℂ).im ≤ 0 ∨ bandRadius ≤ |(w : ℂ).re|
  · rw [moveW_of_outside hσ h, moveW_of_outside (by rwa [abs_neg]) h]
  · simp only [not_or, not_le] at h
    have hlt := abs_moveRe_lt hσ h.2
    have hpos : 0 < √(1 - moveRe σ (w : ℂ).re ^ 2) := by
      obtain ⟨h1, h2⟩ := abs_lt.1 hlt
      exact Real.sqrt_pos.2 (by norm_num [bandRadius] at h1 h2; nlinarith)
    have e : moveW σ w = ⟨moveRe σ (w : ℂ).re, √(1 - moveRe σ (w : ℂ).re ^ 2)⟩ :=
      if_neg (not_le.2 h.1)
    rw [e, moveW, if_neg (not_le.2 hpos), moveRe_neg_moveRe hσ]
    apply Complex.ext
    · rfl
    · show √(1 - (w : ℂ).re ^ 2) = _
      rw [show 1 - (w : ℂ).re ^ 2 = (w : ℂ).im ^ 2 by linear_combination - (circle_re_im w),
        Real.sqrt_sq h.1.le]

/-- The shift of the band over a point of the first circle. -/
def shift (u : Circle) : ℝ :=
  tilt (u : ℂ).re / bandRadius

theorem abs_shift_lt (u : Circle) : |shift u| < 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_circle_re_le u)
  have h := abs_tilt_le h1 h2
  rw [shift, abs_div, abs_of_pos (show (0 : ℝ) < bandRadius by norm_num [bandRadius]),
    div_lt_one (by norm_num [bandRadius])]
  exact h.trans_lt (by norm_num [bandRadius])

theorem continuous_shift : Continuous shift := by
  unfold shift
  exact (continuous_tilt.comp (Complex.continuous_re.comp continuous_subtype_val)).div_const _

theorem continuous_moveW {X : Type*} [TopologicalSpace X] {σ : X → ℝ} {w : X → Circle}
    (hσ : Continuous σ) (hσ1 : ∀ x, |σ x| < 1) (hw : Continuous w) :
    Continuous fun x => moveW (σ x) (w x) := by
  have hre : Continuous fun x => (w x : ℂ).re :=
    Complex.continuous_re.comp (continuous_subtype_val.comp hw)
  have him : Continuous fun x => (w x : ℂ).im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp hw)
  have hcl : Continuous fun x => max (-1) (min 1 ((w x : ℂ).re / bandRadius)) :=
    continuous_const.max (continuous_const.min (hre.div_const _))
  have hm : Continuous fun x => moveRe (σ x) (w x : ℂ).re := by
    unfold moveRe slide
    exact hre.add (continuous_const.mul (((hcl.sub hσ).div (continuous_const.sub (hσ.mul hcl))
      fun x => (slide_den_pos (hσ1 x) (abs_clamp _)).ne').sub hcl))
  have hc : Continuous fun x => (⟨moveRe (σ x) (w x : ℂ).re,
      √(1 - moveRe (σ x) (w x : ℂ).re ^ 2)⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (hm.prodMk (continuous_const.sub (hm.pow 2)).sqrt)
  unfold moveW
  refine Continuous.if_le (continuous_subtype_val.comp hw) hc him continuous_const fun x hx => ?_
  apply Complex.ext
  · exact (moveRe_of_le_abs (hσ1 x) (band_le_of_im_eq_zero hx)).symm
  · show (w x : ℂ).im = √(1 - moveRe (σ x) _ ^ 2)
    rw [moveRe_of_le_abs (hσ1 x) (band_le_of_im_eq_zero hx),
      show 1 - (w x : ℂ).re ^ 2 = (w x : ℂ).im ^ 2 by linear_combination - (circle_re_im (w x)),
      hx]
    simp

/-- The motion of the torus by a multiple of the shift. -/
def moveTorus (s : ℝ) (hs : |s| ≤ 1) (p : Circle × Circle) : Circle × Circle :=
  (p.1, ⟨moveW (s * shift p.1) p.2,
    mem_sphere_zero_iff_norm.2 (norm_moveW (mul_shift_lt hs p.1) p.2)⟩)
where
  mul_shift_lt {s : ℝ} (hs : |s| ≤ 1) (u : Circle) : |s * shift u| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans_lt (abs_shift_lt u)

theorem coe_moveTorus (s : ℝ) (hs : |s| ≤ 1) (p : Circle × Circle) :
    ((moveTorus s hs p).2 : ℂ) = moveW (s * shift p.1) p.2 :=
  rfl

theorem moveTorus_neg (s : ℝ) (hs : |s| ≤ 1) (hs' : |-s| ≤ 1) (p : Circle × Circle) :
    moveTorus (-s) hs' (moveTorus s hs p) = p := by
  refine Prod.ext rfl (Subtype.ext ?_)
  rw [coe_moveTorus, coe_moveTorus, show (moveTorus s hs p).1 = p.1 from rfl, neg_mul]
  exact moveW_neg_moveW (moveTorus.mul_shift_lt hs p.1) p.2

theorem continuous_moveTorus (s : ℝ) (hs : |s| ≤ 1) : Continuous (moveTorus s hs) :=
  continuous_fst.prodMk (Continuous.subtype_mk (continuous_moveW
    (continuous_const.mul (continuous_shift.comp continuous_fst))
    (fun p => moveTorus.mul_shift_lt hs p.1) continuous_snd) _)

/-- The straightening of the seam. -/
def straighten : Circle × Circle ≃ₜ Circle × Circle where
  toFun := moveTorus 1 (by norm_num)
  invFun := moveTorus (-1) (by norm_num)
  left_inv := moveTorus_neg 1 _ _
  right_inv p := by
    have h := moveTorus_neg (-1) (by norm_num) (by norm_num) p
    simpa using h
  continuous_toFun := continuous_moveTorus _ _
  continuous_invFun := continuous_moveTorus _ _

/-- The straightening keeps the first coordinate. -/
theorem straighten_fst (p : Circle × Circle) : (straighten p).1 = p.1 := rfl

theorem straighten_symm_fst (p : Circle × Circle) : (straighten.symm p).1 = p.1 := rfl

/-- Off the band the straightening is the identity. -/
theorem straighten_of_outside {p : Circle × Circle}
    (h : (p.2 : ℂ).im ≤ 0 ∨ bandRadius ≤ |(p.2 : ℂ).re|) :
    straighten p = p ∧ straighten.symm p = p :=
  ⟨Prod.ext rfl (Subtype.ext (moveW_of_outside (moveTorus.mul_shift_lt (by norm_num) p.1) h)),
    Prod.ext rfl (Subtype.ext (moveW_of_outside (moveTorus.mul_shift_lt (by norm_num) p.1) h))⟩

/-- The band is interior to the surface. -/
theorem level_pos_of_band {p : Circle × Circle} (h : |(p.2 : ℂ).re| < bandRadius) :
    0 < level (coords p) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_circle_re_le p.1)
  obtain ⟨h3, h4⟩ := abs_lt.1 h
  norm_num [bandRadius] at h4
  show 0 < 39 - 13 * (p.1 : ℂ).re - 38 * (p.2 : ℂ).re
  linarith

/-- The straightening does not change on which side of the boundary a point lies. -/
theorem straighten_level (p : Circle × Circle) :
    (straighten p = p) ∨ 0 < level (coords p) ∧ 0 < level (coords (straighten p)) := by
  by_cases h : (p.2 : ℂ).im ≤ 0 ∨ bandRadius ≤ |(p.2 : ℂ).re|
  · exact Or.inl (straighten_of_outside h).1
  · simp only [not_or, not_le] at h
    refine Or.inr ⟨level_pos_of_band h.2, level_pos_of_band ?_⟩
    show |(moveW (1 * shift p.1) p.2).re| < bandRadius
    rw [moveW, if_neg (not_le.2 h.1)]
    exact abs_moveRe_lt (moveTorus.mul_shift_lt (by norm_num) p.1) h.2

/-- The graph of the tilt goes to `w = i`. -/
theorem straighten_graph {p : Circle × Circle} (hre : (p.2 : ℂ).re = tilt (p.1 : ℂ).re)
    (him : 0 < (p.2 : ℂ).im) : ((straighten p).2 : ℂ) = Complex.I := by
  show moveW (1 * shift p.1) p.2 = _
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_circle_re_le p.1)
  have h : |(p.2 : ℂ).re| ≤ bandRadius := hre ▸ (abs_tilt_le h1 h2).trans (by norm_num [bandRadius])
  rw [moveW, if_neg (not_le.2 him), moveRe_of_abs_le h, one_mul, shift, ← hre, slide, sub_self,
    zero_div, mul_zero]
  apply Complex.ext <;> simp

end BordismPresentation.OneHoledTorus
