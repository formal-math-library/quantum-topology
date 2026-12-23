/-
A circle-valued function on the complement of the core of the standard solid torus of a graph
clasper which winds once around the core, and its degrees along the curves of the standard model.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Clasper.CoreLinking
import Canon.Lemmas.Clasper.ClaspSweep

/-!
# Winding around the core of the standard solid torus

The core of the standard solid torus `Clasper.stdTube` is the curve
`t ↦ (-sin (3t) / 4, 1 + 2 e^{it})`.  The map `Clasper.coreLevel` sends a point `(h, ζ)` of the
model space to the pair `(|ζ - 1| - 2, h + Im ((ζ - 1)³) / 32)`, which vanishes exactly on the
core: the first number is negative inside the cylinder over the circle and the second is the
height over the spanning disc of the core.  `Clasper.wedgeCollapse` maps the plane without the
origin to the circle, winding once around the origin and equal to `1` outside a thin wedge
around the negative real axis.  The composite `Clasper.coreWinding` is a circle-valued function
on the complement of the core which is `1` away from the spanning disc; its degree along a
closed curve is the linking number of the curve with the core.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The level of a point `(h, ζ)` of the model space with respect to the core of the standard
solid torus: the complex number with real part `|ζ - 1| - 2` and imaginary part
`h + Im ((ζ - 1)³) / 32`.  It vanishes exactly on the core. -/
def coreLevel (p : ℝ × ℂ) : ℂ := ⟨‖p.2 - 1‖ - 2, p.1 + ((p.2 - 1) ^ 3).im / 32⟩

/-- The collapse of the plane onto the circle along a wedge: a point `u` with negative real
part is sent to `exp (2πi s)`, where `s` is `(8 Im u / min 1 (-Re u) + 1) / 2` cut off to
`[0, 1]`; all other points are sent to `1`.  The value is `1` unless `Re u < 0` and
`8 |Im u| < min 1 (-Re u)`. -/
def wedgeCollapse (u : ℂ) : Circle :=
  if u.re < 0 then
    Circle.exp (2 * Real.pi * max 0 (min 1 ((u.im / (min 1 (-u.re) / 8) + 1) / 2)))
  else 1

/-- The winding function of the core of the standard solid torus: the collapse of the level. -/
def coreWinding (p : ℝ × ℂ) : Circle := wedgeCollapse (coreLevel p)

/-! ### The level -/

/-- The level is a continuous function on the model space. -/
theorem continuous_coreLevel : Continuous coreLevel := by
  have h : coreLevel = fun p : ℝ × ℂ => ((‖p.2 - 1‖ - 2 : ℝ) : ℂ) +
      ((p.1 + ((p.2 - 1) ^ 3).im / 32 : ℝ) : ℂ) * Complex.I := by
    funext p
    exact Complex.ext (by simp [coreLevel]) (by simp [coreLevel])
  rw [h]
  fun_prop

/-- The imaginary part of the cube of the point of argument `θ` of the circle of radius `2`
about the origin is `8 sin (3θ)`. -/
theorem im_two_mul_exp_pow_three (θ : ℝ) :
    ((2 * Complex.exp ((θ : ℂ) * Complex.I)) ^ 3).im = 8 * Real.sin (3 * θ) := by
  have e : (2 * Complex.exp ((θ : ℂ) * Complex.I)) ^ 3 =
      ((8 : ℝ) : ℂ) * Complex.exp (((3 * θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [e, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- A point at which the level vanishes lies on the core of the standard solid torus. -/
theorem exists_eq_stdTube_of_coreLevel_eq_zero {p : ℝ × ℂ} (h : coreLevel p = 0) :
    ∃ t : ℝ, p = stdTube (t, 0) := by
  have hre : ‖p.2 - 1‖ - 2 = 0 := congrArg Complex.re h
  have him : p.1 + ((p.2 - 1) ^ 3).im / 32 = 0 := congrArg Complex.im h
  obtain ⟨θ, hz⟩ : ∃ θ : ℝ, p.2 - 1 = 2 * Complex.exp ((θ : ℂ) * Complex.I) := by
    refine ⟨Complex.arg (p.2 - 1), ?_⟩
    have h1 := Complex.norm_mul_exp_arg_mul_I (p.2 - 1)
    rw [show ‖p.2 - 1‖ = 2 by linarith] at h1
    exact_mod_cast h1.symm
  have h3 : ((p.2 - 1) ^ 3).im = 8 * Real.sin (3 * θ) := by
    rw [hz, im_two_mul_exp_pow_three]
  refine ⟨θ, Prod.ext ?_ ?_⟩
  · show p.1 = -(Real.sin (3 * θ) / 4) - (0 : ℂ).im / 20
    rw [h3] at him
    rw [Complex.zero_im]
    linarith
  · show p.2 = 1 + ((2 + (0 : ℂ).re / 20 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    rw [Complex.zero_re, zero_div, add_zero]
    push_cast
    linear_combination hz

/-- The horizontal coordinate of a point of the standard solid torus, measured from the point
`1`: the point of argument `t` of the circle of radius `2 + Re w / 20`. -/
theorem stdTube_snd_sub_one (t : ℝ) (w : ℂ) :
    (stdTube (t, w)).2 - 1 = ((2 + w.re / 20 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  show 1 + ((2 + w.re / 20 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - 1 = _
  exact add_sub_cancel_left _ _

/-- The real part of the level of a point of the standard solid torus is `Re w / 20`. -/
theorem coreLevel_stdTube_re (t : ℝ) {w : ℂ} (hw : -40 ≤ w.re) :
    (coreLevel (stdTube (t, w))).re = w.re / 20 := by
  show ‖(stdTube (t, w)).2 - 1‖ - 2 = w.re / 20
  rw [stdTube_snd_sub_one, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]
  ring

/-- The imaginary part of the level of a point of the meridian disc at `t = 0` of the standard
solid torus is `-Im w / 20`. -/
theorem coreLevel_stdTube_zero_im (w : ℂ) :
    (coreLevel (stdTube (0, w))).im = -(w.im / 20) := by
  show (stdTube (0, w)).1 + (((stdTube (0, w)).2 - 1) ^ 3).im / 32 = -(w.im / 20)
  have e : (stdTube (0, w)).2 - 1 = ((2 + w.re / 20 : ℝ) : ℂ) := by
    rw [stdTube_snd_sub_one, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [e, ← Complex.ofReal_pow, Complex.ofReal_im, (stdTube_coords 0 w).1, mul_zero,
    Real.sin_zero]
  ring

/-! ### The collapse -/

/-- The collapse is `1` on the closed right half plane. -/
theorem wedgeCollapse_of_re_nonneg {u : ℂ} (h : 0 ≤ u.re) : wedgeCollapse u = 1 :=
  if_neg (not_lt.2 h)

/-- The collapse is `1` outside the wedge `Re u < 0`, `8 |Im u| < min 1 (-Re u)`. -/
theorem wedgeCollapse_eq_one {u : ℂ} (h : ¬ (u.re < 0 ∧ 8 * |u.im| < min 1 (-u.re))) :
    wedgeCollapse u = 1 := by
  rcases le_or_gt 0 u.re with hre | hre
  · exact wedgeCollapse_of_re_nonneg hre
  have hm : 0 < min 1 (-u.re) := lt_min one_pos (by linarith)
  have h8 : min 1 (-u.re) ≤ 8 * |u.im| := not_lt.1 fun h' => h ⟨hre, h'⟩
  rw [wedgeCollapse, if_pos hre]
  rcases le_or_gt 0 u.im with him | him
  · have h1 : 1 ≤ (u.im / (min 1 (-u.re) / 8) + 1) / 2 := by
      rw [abs_of_nonneg him] at h8
      have h2 : 1 ≤ u.im / (min 1 (-u.re) / 8) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    rw [min_eq_left h1, max_eq_right zero_le_one, mul_one, Circle.exp_two_pi]
  · have h1 : (u.im / (min 1 (-u.re) / 8) + 1) / 2 ≤ 0 := by
      rw [abs_of_neg him] at h8
      have h2 : u.im / (min 1 (-u.re) / 8) ≤ -1 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1, mul_zero, Circle.exp_zero]

/-- The collapse sends the negative real axis to the point `-1` of the circle. -/
theorem wedgeCollapse_of_im_eq_zero {u : ℂ} (hre : u.re < 0) (him : u.im = 0) :
    wedgeCollapse u = -1 := by
  apply Circle.ext
  rw [wedgeCollapse, if_pos hre, him, zero_div, zero_add, min_eq_right (by norm_num),
    max_eq_right (by norm_num), show 2 * Real.pi * (1 / 2) = Real.pi by ring, Circle.coe_exp,
    Complex.exp_pi_mul_I]
  rfl

/-- The collapse sends the upper half plane to the lower half of the circle and the lower half
plane to the upper half: the imaginary parts of a point and of its image have opposite signs. -/
theorem wedgeCollapse_im_mul_im_nonpos (u : ℂ) : (wedgeCollapse u : ℂ).im * u.im ≤ 0 := by
  rcases lt_or_ge u.re 0 with hre | hre
  · have hm : 0 < min 1 (-u.re) / 8 := by
      have : 0 < min 1 (-u.re) := lt_min one_pos (by linarith)
      positivity
    rw [wedgeCollapse, if_pos hre, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have hs1 : max 0 (min 1 ((u.im / (min 1 (-u.re) / 8) + 1) / 2)) ≤ 1 :=
      max_le zero_le_one (min_le_left _ _)
    have hs0 : 0 ≤ max 0 (min 1 ((u.im / (min 1 (-u.re) / 8) + 1) / 2)) := le_max_left _ _
    rcases le_total 0 u.im with him | him
    · have hq : 0 ≤ u.im / (min 1 (-u.re) / 8) := div_nonneg him hm.le
      have hs2 : 1 / 2 ≤ max 0 (min 1 ((u.im / (min 1 (-u.re) / 8) + 1) / 2)) :=
        le_max_of_le_right (le_min (by norm_num) (by linarith))
      have hsin : Real.sin (2 * Real.pi *
          max 0 (min 1 ((u.im / (min 1 (-u.re) / 8) + 1) / 2))) ≤ 0 := by
        rw [← Real.sin_sub_two_pi]
        refine Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_ <;> nlinarith [Real.pi_pos]
      exact mul_nonpos_of_nonpos_of_nonneg hsin him
    · have hq : u.im / (min 1 (-u.re) / 8) ≤ 0 := div_nonpos_of_nonpos_of_nonneg him hm.le
      have hs2 : max 0 (min 1 ((u.im / (min 1 (-u.re) / 8) + 1) / 2)) ≤ 1 / 2 :=
        max_le (by norm_num) ((min_le_right _ _).trans (by linarith))
      have hsin : 0 ≤ Real.sin (2 * Real.pi *
          max 0 (min 1 ((u.im / (min 1 (-u.re) / 8) + 1) / 2))) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      exact mul_nonpos_of_nonneg_of_nonpos hsin him
  · rw [wedgeCollapse_of_re_nonneg hre]
    simp

/-- The collapse is continuous on the plane without the origin. -/
theorem continuousOn_wedgeCollapse : ContinuousOn wedgeCollapse {u : ℂ | u ≠ 0} := by
  intro u hu
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_or_ge u.re 0 with hre | hre
  · have hopen : IsOpen {v : ℂ | v.re < 0} := isOpen_lt Complex.continuous_re continuous_const
    have hev : (fun v : ℂ => Circle.exp (2 * Real.pi *
        max 0 (min 1 ((v.im / (min 1 (-v.re) / 8) + 1) / 2)))) =ᶠ[nhds u] wedgeCollapse := by
      filter_upwards [hopen.mem_nhds hre] with v hv
      exact (if_pos hv).symm
    refine ContinuousAt.congr ?_ hev
    have hm : min 1 (-u.re) / 8 ≠ 0 := by
      have : 0 < min 1 (-u.re) := lt_min one_pos (by linarith)
      positivity
    have hden : ContinuousAt (fun v : ℂ => min 1 (-v.re) / 8) u := by fun_prop
    have hq : ContinuousAt (fun v : ℂ => v.im / (min 1 (-v.re) / 8)) u :=
      Complex.continuous_im.continuousAt.div hden hm
    exact Circle.exp.continuous.continuousAt.comp (continuousAt_const.mul
      (continuousAt_const.max (continuousAt_const.min
        ((hq.add continuousAt_const).div_const 2))))
  · have hopen : IsOpen {v : ℂ | -v.re < 8 * |v.im|} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    have hmem : -u.re < 8 * |u.im| := by
      rcases hre.lt_or_eq with h | h
      · have := abs_nonneg u.im
        linarith
      · have him : u.im ≠ 0 := fun him => hu (Complex.ext h.symm him)
        have := abs_pos.2 him
        linarith
    have hev : (fun _ : ℂ => (1 : Circle)) =ᶠ[nhds u] wedgeCollapse := by
      filter_upwards [hopen.mem_nhds hmem] with v hv
      refine (wedgeCollapse_eq_one ?_).symm
      rintro ⟨-, h2⟩
      have h3 := min_le_right 1 (-v.re)
      have h4 : -v.re < 8 * |v.im| := hv
      linarith
    exact continuousAt_const.congr hev

/-! ### The winding function -/

/-- The winding function is continuous on the complement of the core. -/
theorem continuousOn_coreWinding :
    ContinuousOn coreWinding {p : ℝ × ℂ | ∀ t : ℝ, p ≠ stdTube (t, 0)} := by
  show ContinuousOn (wedgeCollapse ∘ coreLevel) _
  refine continuousOn_wedgeCollapse.comp continuous_coreLevel.continuousOn ?_
  intro p hp h0
  obtain ⟨t, ht⟩ := exists_eq_stdTube_of_coreLevel_eq_zero h0
  exact hp t ht

/-- The winding function is continuous along a continuous map that does not meet the core. -/
theorem continuous_coreWinding_comp {X : Type*} [TopologicalSpace X] {γ : X → ℝ × ℂ}
    (hγ : Continuous γ) (hcore : ∀ (x : X) (t : ℝ), γ x ≠ stdTube (t, 0)) :
    Continuous fun x => coreWinding (γ x) :=
  continuousOn_coreWinding.comp_continuous hγ hcore

/-- The winding function is `1` outside the open cylinder of radius `2` about the vertical line
over the point `1`, and at the heights `3/8` and more in absolute value. -/
theorem coreWinding_eq_one {p : ℝ × ℂ} (hp : ¬ (‖p.2 - 1‖ < 2 ∧ |p.1| < 3 / 8)) :
    coreWinding p = 1 := by
  refine wedgeCollapse_eq_one ?_
  rintro ⟨hre, him⟩
  have hre' : ‖p.2 - 1‖ - 2 < 0 := hre
  have him' : 8 * |p.1 + ((p.2 - 1) ^ 3).im / 32| < min 1 (-(‖p.2 - 1‖ - 2)) := him
  have hρ : ‖p.2 - 1‖ < 2 := by linarith
  have hh : 3 / 8 ≤ |p.1| := not_lt.1 fun h => hp ⟨hρ, h⟩
  have h3 : |((p.2 - 1) ^ 3).im| ≤ ‖p.2 - 1‖ ^ 3 := by
    have h := Complex.abs_im_le_norm ((p.2 - 1) ^ 3)
    rwa [norm_pow] at h
  have h4 : ‖p.2 - 1‖ ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hρ.le 3
  have h5 : |p.1| - |((p.2 - 1) ^ 3).im / 32| ≤ |p.1 + ((p.2 - 1) ^ 3).im / 32| := by
    have h := abs_sub_abs_le_abs_sub p.1 (-(((p.2 - 1) ^ 3).im / 32))
    rwa [abs_neg, sub_neg_eq_add] at h
  have h6 : |((p.2 - 1) ^ 3).im / 32| = |((p.2 - 1) ^ 3).im| / 32 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
  have h7 := min_le_left 1 (-(‖p.2 - 1‖ - 2))
  rw [h6] at h5
  linarith

/-- The winding function is `1` on the part `0 < Re w` of the standard solid torus. -/
theorem coreWinding_stdTube_of_re_pos (t : ℝ) {w : ℂ} (hw : 0 < w.re) :
    coreWinding (stdTube (t, w)) = 1 := by
  refine wedgeCollapse_of_re_nonneg ?_
  rw [coreLevel_stdTube_re t (by linarith)]
  positivity

/-- A self-map of the circle that does not take the value `-1` has degree `0`. -/
theorem _root_.Circle.degree_eq_zero_of_forall_ne_neg_one {g : C(Circle, Circle)}
    (h : ∀ z, g z ≠ -1) : Circle.degree g = 0 := by
  have hmem : ∀ z, (g z : ℂ) ∈ Complex.slitPlane := by
    intro z
    rw [Complex.mem_slitPlane_iff]
    by_contra hcon
    rw [not_or, not_lt, not_not] at hcon
    obtain ⟨hre, him⟩ := hcon
    have hn : (g z : ℂ).re * (g z : ℂ).re + (g z : ℂ).im * (g z : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    rw [him, mul_zero, add_zero] at hn
    have hre' : (g z : ℂ).re = -1 := by nlinarith
    exact h z (Circle.ext (Complex.ext (by simpa using hre') (by simpa using him)))
  have hcoe : Continuous fun t : ℝ => (g (Circle.exp t) : ℂ) :=
    continuous_subtype_val.comp (g.continuous.comp Circle.exp.continuous)
  have hF : Continuous fun t : ℝ => Complex.arg (g (Circle.exp t)) :=
    continuous_iff_continuousAt.2 fun t =>
      ContinuousAt.comp (g := Complex.arg) (f := fun t : ℝ => (g (Circle.exp t) : ℂ))
        (Complex.continuousAt_arg (hmem _)) hcoe.continuousAt
  refine Circle.degree_eq_of_lift hF (fun t => Circle.exp_arg _) (t := 0) ?_
  simp only [Int.cast_zero, zero_mul, add_zero, zero_add]
  rw [Circle.exp_two_pi, Circle.exp_zero]

/-- A self-map of the circle that sends no point to its antipode has degree `1`. -/
theorem _root_.Circle.degree_eq_one_of_forall_ne_neg {f : C(Circle, Circle)}
    (h : ∀ z, f z ≠ -z) : Circle.degree f = 1 := by
  have h1 := Circle.degree_zpow_mul_zpow f (ContinuousMap.id Circle) 1 (-1)
  rw [Circle.degree_eq_zero_of_forall_ne_neg_one, Circle.degree_id] at h1
  · omega
  · intro z hz
    apply h z
    simp only [ContinuousMap.coe_mk, ContinuousMap.id_apply, zpow_one, zpow_neg] at hz
    rw [mul_inv_eq_iff_eq_mul] at hz
    rw [hz, neg_one_mul]

/-- On a meridian circle of the standard solid torus the winding function does not send the
point of parameter `z` to the antipode of `z`. -/
theorem coreWinding_stdTube_zero_ne_neg {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) (z : Circle) :
    coreWinding (stdTube (0, (r : ℂ) * z)) ≠ -z := by
  intro h
  have hn : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  have hre1 : -1 ≤ (z : ℂ).re := by nlinarith
  have hw : -40 ≤ ((r : ℂ) * z).re := by
    rw [Complex.re_ofReal_mul]
    nlinarith
  have hure : (coreLevel (stdTube (0, (r : ℂ) * z))).re = r * (z : ℂ).re / 20 := by
    rw [coreLevel_stdTube_re 0 hw, Complex.re_ofReal_mul]
  have huim : (coreLevel (stdTube (0, (r : ℂ) * z))).im = -(r * (z : ℂ).im / 20) := by
    rw [coreLevel_stdTube_zero_im, Complex.im_ofReal_mul]
  have h2 : (coreWinding (stdTube (0, (r : ℂ) * z)) : ℂ).im *
      (coreLevel (stdTube (0, (r : ℂ) * z))).im ≤ 0 := wedgeCollapse_im_mul_im_nonpos _
  rw [h, huim, Circle.coe_neg, Complex.neg_im] at h2
  have him : (z : ℂ).im = 0 := by
    by_contra hne
    have h3 : 0 < (z : ℂ).im * (z : ℂ).im := mul_self_pos.2 hne
    nlinarith
  rw [him, mul_zero, add_zero] at hn
  rcases mul_self_eq_one_iff.1 hn with hre | hre
  · have h4 : coreWinding (stdTube (0, (r : ℂ) * z)) = 1 :=
      wedgeCollapse_of_re_nonneg (by rw [hure, hre]; positivity)
    have h5 := congrArg (fun c : Circle => (c : ℂ).re) (h4.symm.trans h)
    simp only [Circle.coe_one, Circle.coe_neg, Complex.one_re, Complex.neg_re, hre] at h5
    norm_num at h5
  · have h4 : coreWinding (stdTube (0, (r : ℂ) * z)) = -1 :=
      wedgeCollapse_of_im_eq_zero (by rw [hure, hre]; linarith) (by rw [huim, him]; simp)
    have h5 := congrArg (fun c : Circle => (c : ℂ).re) (h4.symm.trans h)
    simp only [Circle.coe_one, Circle.coe_neg, Complex.one_re, Complex.neg_re, hre] at h5
    norm_num at h5

/-- The winding function has degree `1` along the meridian circles of the standard solid
torus. -/
theorem degree_coreWinding_meridian {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) (f : C(Circle, Circle))
    (hf : ∀ z : Circle, f z = coreWinding (stdTube (0, (r : ℂ) * z))) : Circle.degree f = 1 := by
  refine Circle.degree_eq_one_of_forall_ne_neg fun z => ?_
  rw [hf]
  exact coreWinding_stdTube_zero_ne_neg h0 h1 z

/-- The degree of the winding function along a closed curve does not change in a continuous
family of closed curves that do not meet the core. -/
theorem degree_coreWinding_eq_of_family {H : ℝ × Circle → ℝ × ℂ} (hH : Continuous H)
    (hcore : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ (z : Circle) (t : ℝ), H (u, z) ≠ stdTube (t, 0))
    (f g : C(Circle, Circle)) (hf : ∀ z : Circle, f z = coreWinding (H (0, z)))
    (hg : ∀ z : Circle, g z = coreWinding (H (1, z))) : Circle.degree f = Circle.degree g := by
  have hc : Continuous fun x : unitInterval × Circle => coreWinding (H ((x.1 : ℝ), x.2)) :=
    continuousOn_coreWinding.comp_continuous (by fun_prop) fun x t => hcore x.1 x.1.2 x.2 t
  exact Circle.degree_eq_of_homotopic ⟨{
    toFun := fun x => coreWinding (H ((x.1 : ℝ), x.2))
    continuous_toFun := hc
    map_zero_left := fun z => (hf z).symm
    map_one_left := fun z => (hg z).symm }⟩

/-! ### The standard solid torus along the unit circle -/

/-- Over the unit circle the standard solid torus is given by the point of the circle itself:
`stdTube (arg z, w)` has height `-Im (z³) / 4 - Im w / 20` and lies over the point
`1 + (2 + Re w / 20) z` of the plane. -/
theorem stdTube_arg (z : Circle) (w : ℂ) :
    stdTube ((z : ℂ).arg, w) =
      (-(((z : ℂ) ^ 3).im / 4) - w.im / 20, 1 + ((2 + w.re / 20 : ℝ) : ℂ) * (z : ℂ)) := by
  have hz : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  have h1 : Complex.exp (((z : ℂ).arg : ℂ) * Complex.I) = z := by
    have := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rwa [hz, Complex.ofReal_one, one_mul] at this
  unfold stdTube
  simp only
  rw [h1, sin_three_mul_arg hz]

/-- The point `stdTube (arg z, w)` of the standard solid torus depends continuously on the
point `z` of the unit circle and on the disc coordinate `w`. -/
theorem continuous_stdTube_arg {X : Type*} [TopologicalSpace X] {a : X → Circle}
    {w : X → ℂ} (ha : Continuous a) (hw : Continuous w) :
    Continuous fun x => stdTube (((a x : Circle) : ℂ).arg, w x) := by
  have h : (fun x => stdTube (((a x : Circle) : ℂ).arg, w x)) = fun x =>
      (-((((a x : Circle) : ℂ) ^ 3).im / 4) - (w x).im / 20,
        1 + ((2 + (w x).re / 20 : ℝ) : ℂ) * ((a x : Circle) : ℂ)) :=
    funext fun x => stdTube_arg (a x) (w x)
  rw [h]
  fun_prop

end Clasper
