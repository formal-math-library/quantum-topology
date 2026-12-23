/-
Coordinates on a solid torus around the first core of the clasp which contain the second core.
-/
import Canon.Lemmas.Clasper.HopfClasp.Avoid
import Canon.Lemmas.Clasper.HopfClasp.Slide
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Coordinates around the first core of the clasp

`Clasper.claspXi` glues the thin tube around the first core, in the polar coordinates
`Clasper.claspPolar`, to the bridge `Clasper.claspBridge`.  It is defined on
`Clasper.claspDom`, the points `(s, v)` with `v ≠ 0` in the union `Clasper.claspRegion` of a
disc and of a thin rectangle.

* `Clasper.smoothPosAt_claspXi`: the coordinates are smooth with positive Jacobian determinant;
* `Clasper.claspXi_add_int`, `Clasper.claspXi_inj`: they are periodic in `s`, and injective up
  to the period;
* `Clasper.claspXi_four_add`: near the circle `v = 4` they are the standard tube around the
  second core;
* `Clasper.claspXi_mem`: their image lies in the neighbourhood of the clasper;
* `Clasper.claspSlide_mem_claspRegion`, `Clasper.mem_claspRegion_of_claspSlide`: the slide
  preserves the region.
-/

open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Clasper

/-! ### The thin tube around the first core in polar coordinates -/

/-- The standard tube depends on the angle through its cosine and sine. -/
theorem stdTube_congr {t t' : ℝ} (hc : Real.cos t = Real.cos t') (hs : Real.sin t = Real.sin t')
    (w : ℂ) : stdTube (t, w) = stdTube (t', w) := by
  obtain ⟨a1, a2, a3⟩ := stdTube_coords t w
  obtain ⟨b1, b2, b3⟩ := stdTube_coords t' w
  refine prod_complex_ext ?_ ?_ ?_
  · rw [a1, b1, Real.sin_three_mul, Real.sin_three_mul, hs]
  · rw [a2, b2, hc]
  · rw [a3, b3, hs]

/-- In polar coordinates the thin tube exchanges the angle and the argument:
`claspPolar (s, r e^{it}) = stdTube (t, r e^{-is})`. -/
theorem claspPolar_mul_exp {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    claspPolar (s, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) =
      stdTube (t, (r : ℂ) * Complex.exp (-((s : ℂ) * Complex.I))) := by
  set v : ℂ := (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) with hv
  have hn : ‖v‖ = r := by
    rw [hv, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  have hv0 : v ≠ 0 := by
    rw [← norm_pos_iff, hn]
    exact hr
  have hc : Real.cos (Complex.arg v) = Real.cos t := by
    rw [Complex.cos_arg hv0, hn, hv, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    field_simp
  have hs : Real.sin (Complex.arg v) = Real.sin t := by
    rw [Complex.sin_arg, hn, hv, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    field_simp
  show stdTube (Complex.arg v, (‖v‖ : ℂ) * Complex.exp (-((s : ℂ) * Complex.I))) = _
  rw [hn]
  exact stdTube_congr hc hs _

theorem claspPolar_add_int (s : ℝ) (v : ℂ) (n : ℤ) :
    claspPolar (s + n * (2 * Real.pi), v) = claspPolar (s, v) := by
  simp only [claspPolar, exp_neg_add_int_mul_two_pi]

theorem smoothPosAt_stdTube {p : ℝ × ℂ} (hp : -40 < p.2.re) : SmoothPosAt stdTube p := by
  refine ⟨contDiff_stdTube.contDiffAt, ?_⟩
  rw [det_fderiv_stdTube]
  have : 0 < 2 + p.2.re / 20 := by linarith
  positivity

section Smooth

attribute [local fun_prop] contDiff_complex_re contDiff_complex_im contDiff_complex_ofReal
  contDiff_complex_conj contDiff_complex_exp Real.contDiff_exp

/-- The exponential in the second coordinate. -/
theorem smoothPosAt_exp (p : ℝ × ℂ) :
    SmoothPosAt (fun q : ℝ × ℂ => (q.1, Complex.exp q.2)) p := by
  have hc : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (q.1, Complex.exp q.2)) p := by fun_prop
  refine ⟨hc, ?_⟩
  have h₀ : HasDerivAt (fun t : ℝ => ((t, Complex.exp p.2) : ℝ × ℂ)) (1, 0) p.1 :=
    HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 _)
  have h₁ : HasDerivAt (fun t : ℝ => ((p.1, Complex.exp ((t : ℂ) + (p.2.im : ℂ) * Complex.I)) :
      ℝ × ℂ)) (0, Complex.exp p.2) p.2.re := by
    have a := (((hasDerivAt_id p.2.re).ofReal_comp).add_const ((p.2.im : ℂ) * Complex.I)).cexp
    refine (HasDerivAt.prodMk (hasDerivAt_const p.2.re p.1) a).congr_deriv ?_
    simp [Complex.re_add_im]
  have h₂ : HasDerivAt (fun t : ℝ => ((p.1, Complex.exp ((p.2.re : ℂ) + (t : ℂ) * Complex.I)) :
      ℝ × ℂ)) (0, Complex.exp p.2 * Complex.I) p.2.im := by
    have a := ((((hasDerivAt_id p.2.im).ofReal_comp).mul_const Complex.I).const_add
      (p.2.re : ℂ)).cexp
    refine (HasDerivAt.prodMk (hasDerivAt_const p.2.im p.1) a).congr_deriv ?_
    simp [Complex.re_add_im]
  rw [det_fderiv_of_hasDerivAt (hc.differentiableAt (by simp)) h₀ h₁ h₂]
  have hpos : 0 < Complex.normSq (Complex.exp p.2) := Complex.normSq_pos.2 (Complex.exp_ne_zero _)
  rw [Complex.normSq_apply] at hpos
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im]
  nlinarith

/-- The coordinates of the thin tube around the first core in terms of the logarithm of the
polar coordinate. -/
theorem smoothPosAt_polarLog (p : ℝ × ℂ) :
    SmoothPosAt (fun q : ℝ × ℂ => (q.2.im,
      ((Real.exp q.2.re : ℝ) : ℂ) * Complex.exp (-((q.1 : ℂ) * Complex.I)))) p := by
  have hc : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (q.2.im,
      ((Real.exp q.2.re : ℝ) : ℂ) * Complex.exp (-((q.1 : ℂ) * Complex.I)))) p := by fun_prop
  refine ⟨hc, ?_⟩
  set W : ℂ := ((Real.exp p.2.re : ℝ) : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I)) with hW
  have h₀ : HasDerivAt (fun t : ℝ => ((p.2.im,
      ((Real.exp p.2.re : ℝ) : ℂ) * Complex.exp (-((t : ℂ) * Complex.I))) : ℝ × ℂ))
      (0, W * -Complex.I) p.1 := by
    have a := ((((hasDerivAt_id p.1).ofReal_comp).mul_const Complex.I).neg.cexp).const_mul
      ((Real.exp p.2.re : ℝ) : ℂ)
    refine (HasDerivAt.prodMk (hasDerivAt_const p.1 p.2.im) a).congr_deriv ?_
    simp [hW, mul_assoc]
  have h₁ : HasDerivAt (fun t : ℝ => ((((t : ℂ) + (p.2.im : ℂ) * Complex.I).im,
      ((Real.exp ((t : ℂ) + (p.2.im : ℂ) * Complex.I).re : ℝ) : ℂ) *
        Complex.exp (-((p.1 : ℂ) * Complex.I))) : ℝ × ℂ)) (0, W) p.2.re := by
    have e : (fun t : ℝ => ((((t : ℂ) + (p.2.im : ℂ) * Complex.I).im,
        ((Real.exp ((t : ℂ) + (p.2.im : ℂ) * Complex.I).re : ℝ) : ℂ) *
          Complex.exp (-((p.1 : ℂ) * Complex.I))) : ℝ × ℂ)) = fun t : ℝ =>
        (p.2.im, ((Real.exp t : ℝ) : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I))) := by
      funext t
      simp only [re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I]
    rw [e]
    have a := ((Real.hasDerivAt_exp p.2.re).ofReal_comp).mul_const
      (Complex.exp (-((p.1 : ℂ) * Complex.I)))
    exact HasDerivAt.prodMk (hasDerivAt_const p.2.re p.2.im) a
  have h₂ : HasDerivAt (fun t : ℝ => ((((p.2.re : ℂ) + (t : ℂ) * Complex.I).im,
      ((Real.exp ((p.2.re : ℂ) + (t : ℂ) * Complex.I).re : ℝ) : ℂ) *
        Complex.exp (-((p.1 : ℂ) * Complex.I))) : ℝ × ℂ)) (1, 0) p.2.im := by
    have e : (fun t : ℝ => ((((p.2.re : ℂ) + (t : ℂ) * Complex.I).im,
        ((Real.exp ((p.2.re : ℂ) + (t : ℂ) * Complex.I).re : ℝ) : ℂ) *
          Complex.exp (-((p.1 : ℂ) * Complex.I))) : ℝ × ℂ)) = fun t : ℝ =>
        (t, ((Real.exp p.2.re : ℝ) : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I))) := by
      funext t
      simp only [re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I]
    rw [e]
    exact HasDerivAt.prodMk (hasDerivAt_id p.2.im) (hasDerivAt_const p.2.im _)
  rw [det_fderiv_of_hasDerivAt (hc.differentiableAt (by simp)) h₀ h₁ h₂]
  have hW0 : W ≠ 0 := mul_ne_zero (by
    rw [Ne, Complex.ofReal_eq_zero]
    exact (Real.exp_pos _).ne') (Complex.exp_ne_zero _)
  have hpos : 0 < Complex.normSq W := Complex.normSq_pos.2 hW0
  rw [Complex.normSq_apply] at hpos
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.zero_re, Complex.zero_im]
  nlinarith

/-- The thin tube around the first core is smooth with positive Jacobian in the coordinates
`claspPolar`. -/
theorem smoothPosAt_claspPolar {p : ℝ × ℂ} (h0 : p.2 ≠ 0) (h1 : ‖p.2‖ < 40) :
    SmoothPosAt claspPolar p := by
  set p' : ℝ × ℂ := (p.1, Complex.log p.2) with hp'
  have hexp : (p'.1, Complex.exp p'.2) = p := by
    show (p.1, Complex.exp (Complex.log p.2)) = p
    rw [Complex.exp_log h0]
  have hre : Real.exp (Complex.log p.2).re = ‖p.2‖ := by
    rw [Complex.log_re, Real.exp_log (norm_pos_iff.2 h0)]
  have htube : SmoothPosAt stdTube ((fun q : ℝ × ℂ => (q.2.im,
      ((Real.exp q.2.re : ℝ) : ℂ) * Complex.exp (-((q.1 : ℂ) * Complex.I)))) p') := by
    refine smoothPosAt_stdTube ?_
    show -40 < (((Real.exp (Complex.log p.2).re : ℝ) : ℂ) *
      Complex.exp (-((p.1 : ℂ) * Complex.I))).re
    rw [hre, mul_exp_neg_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have := (abs_le.1 (Real.abs_cos_le_one p.1)).1
    nlinarith [norm_nonneg p.2]
  have hcomp := SmoothPosAt.comp htube (smoothPosAt_polarLog p')
  have key := SmoothPosAt.of_comp (φ := claspPolar) (smoothPosAt_exp p') hcomp
    (Filter.Eventually.of_forall fun z => ?_)
  · rwa [hexp] at key
  · show claspPolar (z.1, Complex.exp z.2) = stdTube (z.2.im,
      ((Real.exp z.2.re : ℝ) : ℂ) * Complex.exp (-((z.1 : ℂ) * Complex.I)))
    have : Complex.exp z.2 = ((Real.exp z.2.re : ℝ) : ℂ) *
        Complex.exp ((z.2.im : ℂ) * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    rw [this]
    exact claspPolar_mul_exp (Real.exp_pos _) _ _

/-- The symmetry that exchanges the two ends of the band is smooth with Jacobian `1`. -/
theorem smoothPosAt_stdFlip (p : ℝ × ℂ) : SmoothPosAt (stdFlip false) p := by
  have e : stdFlip false = fun q : ℝ × ℂ => (q.1, 26 / 5 - q.2) := by
    funext q
    simp [stdFlip]
  rw [e]
  have hc : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (q.1, 26 / 5 - q.2)) p := by fun_prop
  refine ⟨hc, ?_⟩
  have h₀ : HasDerivAt (fun t : ℝ => ((t, 26 / 5 - p.2) : ℝ × ℂ)) (1, 0) p.1 :=
    HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 _)
  have h₁ : HasDerivAt (fun t : ℝ => ((p.1, 26 / 5 - ((t : ℂ) + (p.2.im : ℂ) * Complex.I)) :
      ℝ × ℂ)) (0, -1) p.2.re := by
    have a := ((((hasDerivAt_id p.2.re).ofReal_comp).add_const
      ((p.2.im : ℂ) * Complex.I)).const_sub (26 / 5 : ℂ))
    refine (HasDerivAt.prodMk (hasDerivAt_const p.2.re p.1) a).congr_deriv ?_
    simp
  have h₂ : HasDerivAt (fun t : ℝ => ((p.1, 26 / 5 - ((p.2.re : ℂ) + (t : ℂ) * Complex.I)) :
      ℝ × ℂ)) (0, -Complex.I) p.2.im := by
    have a := (((((hasDerivAt_id p.2.im).ofReal_comp).mul_const Complex.I).const_add
      (p.2.re : ℂ)).const_sub (26 / 5 : ℂ))
    refine (HasDerivAt.prodMk (hasDerivAt_const p.2.im p.1) a).congr_deriv ?_
    simp
  rw [det_fderiv_of_hasDerivAt (hc.differentiableAt (by simp)) h₀ h₁ h₂]
  simp

/-- The map `(s, v) ↦ (-s, -5 conj v)` is smooth with Jacobian `25`. -/
theorem smoothPosAt_neg_conj (p : ℝ × ℂ) :
    SmoothPosAt (fun q : ℝ × ℂ => (-q.1, -5 * (starRingEnd ℂ) q.2)) p := by
  have hc : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (-q.1, -5 * (starRingEnd ℂ) q.2)) p := by fun_prop
  refine ⟨hc, ?_⟩
  have h₀ : HasDerivAt (fun t : ℝ => ((-t, -5 * (starRingEnd ℂ) p.2) : ℝ × ℂ)) (-1, 0) p.1 :=
    HasDerivAt.prodMk (hasDerivAt_id p.1).neg (hasDerivAt_const p.1 _)
  have h₁ : HasDerivAt (fun t : ℝ => ((-p.1,
      -5 * (starRingEnd ℂ) ((t : ℂ) + (p.2.im : ℂ) * Complex.I)) : ℝ × ℂ)) (0, -5) p.2.re := by
    have e : (fun t : ℝ => ((-p.1,
        -5 * (starRingEnd ℂ) ((t : ℂ) + (p.2.im : ℂ) * Complex.I)) : ℝ × ℂ)) = fun t : ℝ =>
        (-p.1, -5 * ((t : ℂ) - (p.2.im : ℂ) * Complex.I)) := by
      funext t
      simp [sub_eq_add_neg]
    rw [e]
    have a := ((((hasDerivAt_id p.2.re).ofReal_comp).sub_const
      ((p.2.im : ℂ) * Complex.I)).const_mul (-5 : ℂ))
    refine (HasDerivAt.prodMk (hasDerivAt_const p.2.re (-p.1)) a).congr_deriv ?_
    simp
  have h₂ : HasDerivAt (fun t : ℝ => ((-p.1,
      -5 * (starRingEnd ℂ) ((p.2.re : ℂ) + (t : ℂ) * Complex.I)) : ℝ × ℂ))
      (0, 5 * Complex.I) p.2.im := by
    have e : (fun t : ℝ => ((-p.1,
        -5 * (starRingEnd ℂ) ((p.2.re : ℂ) + (t : ℂ) * Complex.I)) : ℝ × ℂ)) = fun t : ℝ =>
        (-p.1, -5 * ((p.2.re : ℂ) - (t : ℂ) * Complex.I)) := by
      funext t
      simp [sub_eq_add_neg]
    rw [e]
    have a := (((((hasDerivAt_id p.2.im).ofReal_comp).mul_const Complex.I).const_sub
      (p.2.re : ℂ)).const_mul (-5 : ℂ))
    refine (HasDerivAt.prodMk (hasDerivAt_const p.2.im (-p.1)) a).congr_deriv ?_
    simp
  rw [det_fderiv_of_hasDerivAt (hc.differentiableAt (by simp)) h₀ h₁ h₂]
  simp

end Smooth

/-! ### Coordinates around the first core that contain the second core -/

/-- The plane region over which the coordinates `claspXi` are defined: the open disc of radius
`21/20` together with the open rectangle `(-19/20, 53/10) × (-1/20, 1/20)`. -/
def claspRegion : Set ℂ :=
  {v | ‖v‖ < 21 / 20 ∨ (-(19 / 20) < v.re ∧ v.re < 53 / 10 ∧ |v.im| < 1 / 20)}

/-- The domain of the coordinates `claspXi`: the points `(s, v)` with `v ≠ 0` in
`claspRegion`. -/
def claspDom : Set (ℝ × ℂ) := {p | p.2 ≠ 0 ∧ p.2 ∈ claspRegion}

/-- Coordinates `(s, v)` on a solid torus around the first core, punctured along it: the angle
`s` runs around the core, the thin tube around the core is the part `‖v‖ < 21/20`, in the
coordinates `claspPolar`, and the second core is the circle `v = 4`. -/
def claspXi (p : ℝ × ℂ) : ℝ × ℂ := if ‖p.2‖ < 21 / 20 then claspPolar p else claspBridge p

theorem one_le_claspMu {X : ℝ} (hX : 1 ≤ X) : 1 ≤ claspMu X := by
  have h0 := claspTheta_nonneg X
  have h1 := claspTheta_le_one X
  have e : claspMu X = (1 - claspTheta X) * X + claspTheta X * (5 / 2) := by
    unfold claspMu
    ring
  rw [e]
  nlinarith

theorem mem_claspSector_of_le_norm {p : ℝ × ℂ} (hp : p.2 ∈ claspRegion)
    (h : 21 / 20 ≤ ‖p.2‖) : p ∈ claspSector := by
  rcases hp with hp | ⟨h1, h2, h3⟩
  · exact absurd hp (not_lt.2 h)
  · have h3' := abs_lt.1 h3
    have hn : (21 / 20 : ℝ) ^ 2 ≤ p.2.re ^ 2 + p.2.im ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) h 2
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      linarith
    have hX : 1 ≤ p.2.re := by
      by_contra hc
      have hc := not_le.1 hc
      nlinarith
    have hμ := one_le_claspMu hX
    exact ⟨by linarith, by linarith, by linarith⟩

theorem claspXi_eq_bridge {p : ℝ × ℂ} (hp : p ∈ claspSector) : claspXi p = claspBridge p := by
  unfold claspXi
  split_ifs with h
  · exact (claspBridge_eq_polar hp (by linarith [Complex.re_le_norm p.2])).symm
  · rfl

theorem claspXi_eq_polar {p : ℝ × ℂ} (h : ‖p.2‖ < 21 / 20) : claspXi p = claspPolar p :=
  if_pos h

theorem isOpen_claspDom : IsOpen claspDom := by
  have h1 : Continuous fun p : ℝ × ℂ => p.2 := continuous_snd
  have h2 : Continuous fun p : ℝ × ℂ => ‖p.2‖ := continuous_snd.norm
  have h3 : Continuous fun p : ℝ × ℂ => p.2.re := Complex.continuous_re.comp continuous_snd
  have h4 : Continuous fun p : ℝ × ℂ => |p.2.im| := (Complex.continuous_im.comp continuous_snd).abs
  have ho : IsOpen {p : ℝ × ℂ | p.2 ≠ 0} := isOpen_ne_fun h1 continuous_const
  exact ho.inter ((isOpen_lt h2 continuous_const).union
    ((isOpen_lt continuous_const h3).inter ((isOpen_lt h3 continuous_const).inter
      (isOpen_lt h4 continuous_const))))

theorem smoothPosAt_claspXi {p : ℝ × ℂ} (hp : p ∈ claspDom) : SmoothPosAt claspXi p := by
  by_cases h : ‖p.2‖ < 21 / 20
  · refine (smoothPosAt_claspPolar hp.1 (by linarith)).congr ?_
    have ho : IsOpen {q : ℝ × ℂ | ‖q.2‖ < 21 / 20} := isOpen_lt continuous_snd.norm continuous_const
    filter_upwards [ho.mem_nhds h] with q hq
    exact (claspXi_eq_polar hq).symm
  · have hs := mem_claspSector_of_le_norm hp.2 (not_lt.1 h)
    refine (smoothPosAt_claspBridge hs).congr ?_
    filter_upwards [isOpen_claspSector.mem_nhds hs] with q hq
    exact (claspXi_eq_bridge hq).symm

theorem claspXi_add_int (s : ℝ) (v : ℂ) (n : ℤ) :
    claspXi (s + n * (2 * Real.pi), v) = claspXi (s, v) := by
  simp only [claspXi, claspPolar_add_int, claspBridge_add_int]

theorem norm_exp_neg_ofReal_mul_I (s : ℝ) : ‖Complex.exp (-((s : ℂ) * Complex.I))‖ = 1 := by
  have : -((s : ℂ) * Complex.I) = ((-s : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem norm_claspPolar_arg (p : ℝ × ℂ) :
    ‖(‖p.2‖ : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I))‖ = ‖p.2‖ := by
  rw [norm_mul, norm_exp_neg_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]

/-- The polar coordinates of the thin tube are injective up to the period of the angle. -/
theorem claspPolar_inj {p p' : ℝ × ℂ} (h0 : p.2 ≠ 0) (hn : ‖p.2‖ < 40) (hn' : ‖p'.2‖ < 40)
    (h : claspPolar p = claspPolar p') :
    p.2 = p'.2 ∧ ∃ n : ℤ, p'.1 = p.1 + n * (2 * Real.pi) := by
  have hw : ∀ q : ℝ × ℂ, ‖q.2‖ < 40 →
      -40 < ((‖q.2‖ : ℂ) * Complex.exp (-((q.1 : ℂ) * Complex.I))).re := fun q hq => by
    have := (abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_claspPolar_arg q).le)).1
    linarith
  obtain ⟨e1, m, hm⟩ := exists_int_of_stdTube_eq (hw p hn) (hw p' hn') h
  have hnorm : ‖p.2‖ = ‖p'.2‖ := by
    have := congrArg norm e1
    rwa [norm_claspPolar_arg, norm_claspPolar_arg] at this
  have hpos : 0 < ‖p.2‖ := norm_pos_iff.2 h0
  have hexp : Complex.exp (-((p.1 : ℂ) * Complex.I)) = Complex.exp (-((p'.1 : ℂ) * Complex.I)) := by
    rw [← hnorm] at e1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hpos.ne') e1
  obtain ⟨n, hn2⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  refine ⟨?_, n, ?_⟩
  · rw [← Complex.norm_mul_exp_arg_mul_I p.2, ← Complex.norm_mul_exp_arg_mul_I p'.2, hm,
      exp_add_int_mul_two_pi, hnorm]
  · have him := congrArg Complex.im hn2
    simp at him
    linarith

/-- A point of the thin tube outside the sector is not a point of the bridge. -/
theorem claspPolar_ne_claspBridge {p p' : ℝ × ℂ} (h0 : p.2 ≠ 0) (hn : ‖p.2‖ < 21 / 20)
    (hp : p ∉ claspSector) (hp' : p' ∈ claspSector) : claspPolar p ≠ claspBridge p' := by
  have hnorm := norm_claspPolar_arg p
  have hpos : 0 < ‖p.2‖ := norm_pos_iff.2 h0
  refine (claspBridge_ne_stdTube hp' ?_ ?_ ?_).symm
  · exact (Complex.abs_re_le_norm _).trans (by rw [hnorm]; exact hn.le)
  · exact (Complex.abs_im_le_norm _).trans (by rw [hnorm]; exact hn.le)
  · rintro ⟨hc, hs⟩
    rw [Complex.cos_arg h0] at hc hs
    rw [Complex.sin_arg, abs_div, abs_of_pos hpos, div_div, div_lt_div_iff₀ hpos (by positivity)]
      at hs
    have hX : 0 < p.2.re := by
      rcases lt_or_ge 0 p.2.re with h | h
      · exact h
      · exact absurd hc (not_lt.2 (div_nonpos_of_nonpos_of_nonneg h hpos.le))
    have hX2 : p.2.re ≤ 3 / 2 := by linarith [Complex.re_le_norm p.2]
    refine hp ⟨hX, by linarith, ?_⟩
    rw [claspMu_of_le hX2]
    have : |p.2.im| * (‖p.2‖ * 10) < p.2.re * ‖p.2‖ := hs
    nlinarith [abs_nonneg p.2.im]

theorem claspXi_inj_aux {p p' : ℝ × ℂ} (hp : p ∈ claspDom) (hp' : p' ∈ claspSector)
    (h : claspXi p = claspXi p') : p.2 = p'.2 ∧ ∃ n : ℤ, p'.1 = p.1 + n * (2 * Real.pi) := by
  rw [claspXi_eq_bridge hp'] at h
  by_cases hs : p ∈ claspSector
  · rw [claspXi_eq_bridge hs] at h
    exact claspBridge_inj hs hp' h
  · have hn : ‖p.2‖ < 21 / 20 := by
      by_contra hc
      exact hs (mem_claspSector_of_le_norm hp.2 (not_lt.1 hc))
    rw [claspXi_eq_polar hn] at h
    exact absurd h (claspPolar_ne_claspBridge hp.1 hn hs hp')

/-- The coordinates `claspXi` are injective up to the period of the angle. -/
theorem claspXi_inj {p p' : ℝ × ℂ} (hp : p ∈ claspDom) (hp' : p' ∈ claspDom)
    (h : claspXi p = claspXi p') : p.2 = p'.2 ∧ ∃ n : ℤ, p'.1 = p.1 + n * (2 * Real.pi) := by
  by_cases h1 : ‖p.2‖ < 21 / 20
  · by_cases h2 : ‖p'.2‖ < 21 / 20
    · rw [claspXi_eq_polar h1, claspXi_eq_polar h2] at h
      exact claspPolar_inj hp.1 (by linarith) (by linarith) h
    · exact claspXi_inj_aux hp (mem_claspSector_of_le_norm hp'.2 (not_lt.1 h2)) h
  · obtain ⟨e, n, hn⟩ := claspXi_inj_aux hp' (mem_claspSector_of_le_norm hp.2 (not_lt.1 h1))
      h.symm
    refine ⟨e.symm, -n, ?_⟩
    push_cast
    linarith

/-- The coordinates `claspXi` miss the first core. -/
theorem claspXi_ne_core {p : ℝ × ℂ} (hp : p ∈ claspDom) (t : ℝ) : claspXi p ≠ stdTube (t, 0) := by
  by_cases h1 : ‖p.2‖ < 21 / 20
  · rw [claspXi_eq_polar h1]
    intro h
    have hw : -40 < ((‖p.2‖ : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I))).re := by
      have := (abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_claspPolar_arg p).le)).1
      linarith
    obtain ⟨e1, -⟩ := exists_int_of_stdTube_eq hw (by norm_num) h
    have := congrArg norm e1
    rw [norm_claspPolar_arg, norm_zero] at this
    exact hp.1 (norm_eq_zero.1 this)
  · rw [claspXi_eq_bridge (mem_claspSector_of_le_norm hp.2 (not_lt.1 h1))]
    exact claspBridge_ne_core (mem_claspSector_of_le_norm hp.2 (not_lt.1 h1)) t

/-- Around the circle `v = 4` the coordinates `claspXi` are the standard tube around the second
core. -/
theorem claspXi_four_add (s : ℝ) {w : ℂ} (hw : ‖w‖ < 1 / 100) :
    claspXi (s, 4 + 5 * w) = stdFlip false (stdTube (Real.pi + s, w)) := by
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw.le)
  have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hw.le)
  have e1 : ((4 : ℂ) + 5 * w).re = 4 + 5 * w.re := by simp
  have e2 : ((4 : ℂ) + 5 * w).im = 5 * w.im := by simp
  have hs : ((s, (4 : ℂ) + 5 * w) : ℝ × ℂ) ∈ claspSector := by
    refine ⟨?_, ?_, ?_⟩
    · show 0 < ((4 : ℂ) + 5 * w).re
      rw [e1]; linarith
    · show ((4 : ℂ) + 5 * w).re < 11 / 2
      rw [e1]; linarith
    · show |((4 : ℂ) + 5 * w).im| < claspMu ((4 : ℂ) + 5 * w).re / 10
      rw [e1, e2, claspMu_of_ge (by linarith), abs_lt]
      constructor <;> linarith
  rw [claspXi_eq_bridge hs,
    claspBridge_eq_flip hs (by show 5 / 2 ≤ ((4 : ℂ) + 5 * w).re; rw [e1]; linarith)]
  have : ((4 : ℂ) + 5 * w - 4) / 5 = w := by ring
  show stdFlip false (stdTube (Real.pi + s, ((4 : ℂ) + 5 * w - 4) / 5)) = _
  rw [this]

/-- The coordinates `claspXi` take their values in the neighbourhood of the clasper. -/
theorem claspXi_mem {p : ℝ × ℂ} (hp : p ∈ claspDom) :
    claspXi p ∈ diskLeafDomain ∪ stdFlip false '' diskLeafDomain := by
  by_cases h1 : ‖p.2‖ < 21 / 20
  · rw [claspXi_eq_polar h1]
    left
    exact (stdTube_mem_leafDomain_of_norm_le_two _
      (by rw [norm_claspPolar_arg]; linarith)).1.1
  · right
    rw [claspXi_eq_bridge (mem_claspSector_of_le_norm hp.2 (not_lt.1 h1))]
    exact claspBridge_mem (mem_claspSector_of_le_norm hp.2 (not_lt.1 h1))

/-! ### The slide and the coordinates -/

theorem slideBox_subset_claspRegion : slideBox ⊆ claspRegion := fun v hv =>
  Or.inr ⟨by linarith [hv.1], by linarith [hv.2.1], lt_of_le_of_lt hv.2.2 (by norm_num)⟩

theorem claspSlide_mem_claspRegion {p : ℝ × ℂ} (h : p.2 ∈ claspRegion) :
    (claspSlide p).2 ∈ claspRegion := by
  by_cases hb : p.2 ∈ slideBox
  · exact slideBox_subset_claspRegion (claspSlide_mem_slideBox hb)
  · rwa [claspSlide_of_not_mem hb]

theorem mem_claspRegion_of_claspSlide {p : ℝ × ℂ} (h : (claspSlide p).2 ∈ claspRegion) :
    p.2 ∈ claspRegion := by
  by_cases hb : p.2 ∈ slideBox
  · exact slideBox_subset_claspRegion hb
  · rwa [claspSlide_of_not_mem hb] at h

theorem claspSlide_four (s : ℝ) : claspSlide (s, 4) = (s, 0) := by
  have := claspSlide_four_add s (z := 0) (by norm_num) (by norm_num)
  rwa [add_zero] at this

theorem claspSlide_snd_eq_zero_iff {p : ℝ × ℂ} : (claspSlide p).2 = 0 ↔ p.2 = 4 := by
  constructor
  · intro h
    have h1 : claspSlide p = claspSlide (p.1, 4) := by
      rw [claspSlide_four]
      exact Prod.ext rfl h
    have := claspSlide_injective h1
    rw [this]
  · intro h
    have : p = (p.1, 4) := Prod.ext rfl h
    rw [this, claspSlide_four]

end Clasper
