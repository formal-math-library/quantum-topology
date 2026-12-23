/-
The tube of the window of a slide, in the coordinates about the discs.
-/
import Canon.Bridge.Proofs.Kirby.SlideHandlebody.Window
import Canon.Bridge.Proofs.Kirby.SlideRadial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The tube of the window in the coordinates about the discs

The slab of the window is swept by a tube about the far edge of the annulus whose parallel at
radius `2` is the second curve of the band.  Its points `(τ, z)` with positive `z.re` have the
coordinates `(z.re • exp (2 π i τ), z.im / z.re)`, in which the band near its side `x = 1` lies in
the level `‖Z‖ = 2`.

## Main definitions

* `Kirby.SlideHandlebody.SlideWindow.tube`, `Kirby.SlideHandlebody.SlideWindow.cyl`.
* `Kirby.SlideHandlebody.bandHeight`: the coordinate `u` of a point `x` of the band.

## Main results

* `Kirby.SlideHandlebody.SlideWindow.isSmoothTubeMap_tube`.
* `Kirby.SlideHandlebody.SlideWindow.cyl_injective`, with `bijective_fderiv_cyl`.
* `Kirby.SlideHandlebody.SlideWindow.cyl_band`: the level `‖Z‖ = 2`.
-/

noncomputable section

open Set Function Filter Canon Canon.Skein.Slide Real
open scoped ContDiff Topology

namespace Kirby.SlideHandlebody

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The line pressed onto `(-η, η)`. -/
def slabHeight (η y : ℝ) : ℝ := η * (2 / π) * arctan y

/-- The coordinate `u` of the point of the band with coordinate `x`. -/
def bandHeight (η x : ℝ) : ℝ := tan (π * (x - 1) / (2 * η)) / 2

/-- The pressed line stays inside the interval. -/
theorem abs_slabHeight_lt {η : ℝ} (hη : 0 < η) (y : ℝ) : |slabHeight η y| < η := by
  have h0 := arctan_lt_pi_div_two y
  have h1 := neg_pi_div_two_lt_arctan y
  have hk : 0 < η * (2 / π) := by positivity
  have e : η * (2 / π) * (π / 2) = η := by field_simp
  rw [abs_lt, slabHeight]
  constructor <;> nlinarith [mul_lt_mul_of_pos_left h0 hk, mul_lt_mul_of_pos_left h1 hk]

/-- The slope of the pressed line. -/
theorem hasDerivAt_slabHeight (η y : ℝ) :
    HasDerivAt (slabHeight η) (η * (2 / π) * (1 / (1 + y ^ 2))) y :=
  (hasDerivAt_arctan y).const_mul _

/-- The pressed line is smooth. -/
theorem contDiff_slabHeight (η : ℝ) : ContDiff ℝ ∞ (slabHeight η) :=
  contDiff_const.mul contDiff_arctan

/-- The argument of the tangent stays in the principal interval. -/
theorem bandHeight_arg_mem {η x : ℝ} (hη : 0 < η) (h : |x - 1| < η) :
    π * (x - 1) / (2 * η) ∈ Ioo (-(π / 2)) (π / 2) := by
  obtain ⟨h0, h1⟩ := abs_lt.1 h
  have hp := pi_pos
  constructor <;> [rw [lt_div_iff₀ (by positivity)]; rw [div_lt_iff₀ (by positivity)]] <;>
    nlinarith [mul_lt_mul_of_pos_left h0 hp, mul_lt_mul_of_pos_left h1 hp]

/-- The coordinate `u` inverts the pressed line. -/
theorem slabHeight_bandHeight {η x : ℝ} (hη : 0 < η) (h : |x - 1| < η) :
    slabHeight η (2 * bandHeight η x) = x - 1 := by
  obtain ⟨h0, h1⟩ := bandHeight_arg_mem hη h
  rw [slabHeight, bandHeight, mul_div_cancel₀ _ two_ne_zero, arctan_tan h0 h1]
  field_simp

/-- The coordinate `u` is smooth near the side. -/
theorem contDiffAt_bandHeight {η x : ℝ} (hη : 0 < η) (h : |x - 1| < η) :
    ContDiffAt ℝ ∞ (bandHeight η) x :=
  ((contDiffAt_tan.2 (cos_pos_of_mem_Ioo (bandHeight_arg_mem hη h)).ne').comp x
    ((contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).div_const _)).div_const 2

/-- The coordinate `u` rises. -/
theorem exists_hasDerivAt_bandHeight {η x : ℝ} (hη : 0 < η) (h : |x - 1| < η) :
    ∃ d > 0, HasDerivAt (bandHeight η) d x := by
  have hc := cos_pos_of_mem_Ioo (bandHeight_arg_mem hη h)
  refine ⟨1 / cos (π * (x - 1) / (2 * η)) ^ 2 * (π / (2 * η)) / 2, by positivity, ?_⟩
  have hin : HasDerivAt (fun x => π * (x - 1) / (2 * η)) (π / (2 * η)) x := by
    simpa using (((hasDerivAt_id' x).sub_const 1).const_mul π).div_const (2 * η)
  exact ((hasDerivAt_tan hc.ne').comp x hin).div_const 2

/-- The coordinates about the discs of a point of the tube. -/
def tubeParam (p : ℝ × ℂ) : ℂ × ℝ :=
  (p.2.re • Complex.exp ((2 * π * p.1 : ℝ) * Complex.I), p.2.im / p.2.re)

/-- The tube parameters of given coordinates about the discs. -/
def cylParam (q : ℂ × ℝ) : ℝ × ℂ := (Complex.arg q.1 / (2 * π), ⟨‖q.1‖, ‖q.1‖ * q.2⟩)

/-- The coordinates of the parameters are the given ones. -/
theorem tubeParam_cylParam {q : ℂ × ℝ} (hq : q.1 ≠ 0) : tubeParam (cylParam q) = q := by
  refine Prod.ext ?_ ?_
  · simp only [tubeParam, cylParam, Complex.real_smul]
    rw [show 2 * π * (Complex.arg q.1 / (2 * π)) = Complex.arg q.1 by field_simp]
    exact Complex.norm_mul_exp_arg_mul_I q.1
  · simp only [tubeParam, cylParam]
    rw [mul_comm, mul_div_assoc, div_self (norm_ne_zero_iff.2 hq), mul_one]

/-- The parameters of the coordinates are the given ones, up to the period. -/
theorem cylParam_tubeParam {p : ℝ × ℂ} (hp : 0 < p.2.re) :
    ∃ k : ℤ, cylParam (tubeParam p) = (p.1 + k, p.2) := by
  set e : ℂ := Complex.exp ((2 * π * p.1 : ℝ) * Complex.I) with he
  have hn : ‖p.2.re • e‖ = p.2.re := by
    rw [norm_smul, he, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hp.le]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Complex.arg e = 2 * π * p.1 + k * (2 * π) := by
    have h := Complex.arg_mul_cos_add_sin_mul_I_coe_angle one_pos (2 * π * p.1 : Real.Angle)
    rw [Complex.ofReal_one, one_mul, Real.Angle.cos_coe, Real.Angle.sin_coe] at h
    rw [show e = Complex.cos ((2 * π * p.1 : ℝ)) + Complex.sin ((2 * π * p.1 : ℝ)) * Complex.I by
      rw [he, Complex.exp_mul_I], ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
    exact ⟨k, by linarith⟩
  refine ⟨k, Prod.ext ?_ ?_⟩
  · simp only [cylParam, tubeParam, ← he, Complex.real_smul,
      Complex.arg_real_mul _ hp, hk]
    field_simp
  · simp only [cylParam, tubeParam, ← he, hn]
    apply Complex.ext
    · rfl
    · field_simp [hp.ne']

/-- The coordinates are smooth. -/
theorem contDiffAt_tubeParam {p : ℝ × ℂ} (hp : p.2.re ≠ 0) : ContDiffAt ℝ ∞ tubeParam p := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  exact (hre.smul (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_fst)).mul contDiff_const))).contDiffAt.prodMk
      (him.contDiffAt.div hre.contDiffAt hp)

namespace SlideWindow

variable {S : Set (EuclideanSpace ℝ (Fin 3))} {D : SlideData S} (C : SlideWindow D)

/-- The tube of the window. -/
def tube (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  C.G (C.rho.toFun p.1, C.g (p.2.re / 2), slabHeight C.η p.2.im)

/-- The tube in the coordinates about the discs. -/
def cyl (q : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) := C.tube (cylParam q)

/-- The tube lies in the slab. -/
theorem tube_mem_slab (p : ℝ × ℂ) :
    C.g (p.2.re / 2) ∈ Icc (-C.η) (D.width + C.η) ∧ |slabHeight C.η p.2.im| < C.η :=
  ⟨C.g_mem _, abs_slabHeight_lt C.η_pos _⟩

/-- The slab repeats with the period. -/
theorem periodic_G_int (k : ℤ) (t : ℝ) (y : ℝ × ℝ) : C.G (t + k, y) = C.G (t, y) := by
  simpa using (show Periodic (fun t => C.G (t, y)) 1 from fun t => C.periodic_G t y).int_mul k t

/-- The differential of the tube. -/
theorem hasFDerivAt_tube (p : ℝ × ℂ) : HasFDerivAt C.tube
    ((fderiv ℝ C.G (C.rho.toFun p.1, C.g (p.2.re / 2), slabHeight C.η p.2.im)).comp
      (((deriv C.rho.toFun p.1) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (((deriv C.g (p.2.re / 2) * (1 / 2)) •
          Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
          ((C.η * (2 / π) * (1 / (1 + p.2.im ^ 2))) •
            Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))))) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => C.rho.toFun p.1)
      ((deriv C.rho.toFun p.1) • ContinuousLinearMap.fst ℝ ℝ ℂ) p :=
    (C.rho.differentiable p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℂ => C.g (p.2.re / 2))
      ((deriv C.g (p.2.re / 2) * (1 / 2)) •
        Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p := by
    exact (((C.smooth_g.differentiable (by simp) _).hasDerivAt.comp p.2.re
      ((hasDerivAt_id' p.2.re).div_const 2)).comp_hasFDerivAt p
        (Complex.reCLM.hasFDerivAt.comp p hasFDerivAt_snd) : _)
  have h3 : HasFDerivAt (fun p : ℝ × ℂ => slabHeight C.η p.2.im)
      ((C.η * (2 / π) * (1 / (1 + p.2.im ^ 2))) •
        Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    (hasDerivAt_slabHeight _ _).comp_hasFDerivAt p
      (Complex.imCLM.hasFDerivAt.comp p hasFDerivAt_snd)
  exact (C.smooth_G.differentiable (by simp) _).hasFDerivAt.comp p (h1.prodMk (h2.prodMk h3))

/-- **The tube of the window is a tube.** -/
theorem isSmoothTubeMap_tube : IsSmoothTubeMap C.tube := by
  have hin : ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      (C.rho.toFun p.1, C.g (p.2.re / 2), slabHeight C.η p.2.im) :=
    (C.rho.smooth.comp contDiff_fst).prodMk
      ((C.smooth_g.comp ((Complex.reCLM.contDiff.comp contDiff_snd).div_const 2)).prodMk
        ((contDiff_slabHeight _).comp (Complex.imCLM.contDiff.comp contDiff_snd)))
  refine ⟨C.smooth_G.comp hin, fun t z => ?_, fun p q e => ?_, fun p => ?_⟩
  · simp only [tube, C.rho.map_add_one]
    exact C.periodic_G _ _
  · obtain ⟨hp, hp'⟩ := C.tube_mem_slab p
    obtain ⟨hq, hq'⟩ := C.tube_mem_slab q
    obtain ⟨hg, hh, k, hk⟩ := C.injective_G _ _ hp _ hp'.le _ _ hq _ hq'.le e
    refine ⟨Complex.ext ?_ ?_, k, C.rho.strictMono.injective (by rw [C.rho.map_add_int, hk])⟩
    · linarith [(strictMono_of_deriv_pos C.deriv_g).injective hg]
    · refine arctan_injective (mul_left_cancel₀ ?_ hh)
      have := C.η_pos
      positivity
  · rw [(C.hasFDerivAt_tube p).fderiv]
    have hinj : Injective (fderiv ℝ C.G
        (C.rho.toFun p.1, C.g (p.2.re / 2), slabHeight C.η p.2.im)) :=
      C.regular_G _ _ (C.tube_mem_slab p).1 _ (C.tube_mem_slab p).2.le
    set L := (fderiv ℝ C.G (C.rho.toFun p.1, C.g (p.2.re / 2), slabHeight C.η p.2.im)).comp
      (((deriv C.rho.toFun p.1) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (((deriv C.g (p.2.re / 2) * (1 / 2)) •
          Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
          ((C.η * (2 / π) * (1 / (1 + p.2.im ^ 2))) •
            Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))))
    have hLi : Injective L := by
      refine (injective_iff_map_eq_zero L).2 fun ⟨a, z⟩ hz => ?_
      have h := hinj (hz.trans (map_zero _).symm)
      change (deriv C.rho.toFun p.1 * a, deriv C.g (p.2.re / 2) * (1 / 2) * z.re,
        C.η * (2 / π) * (1 / (1 + p.2.im ^ 2)) * z.im) = (0, 0, 0) at h
      simp only [Prod.mk.injEq, mul_eq_zero, (C.rho.deriv_pos p.1).ne', false_or,
        (C.deriv_g (p.2.re / 2)).ne', C.η_pos.ne', pi_ne_zero, one_div, OfNat.ofNat_ne_zero,
        inv_eq_zero, div_eq_zero_iff, (show 1 + p.2.im ^ 2 ≠ 0 by positivity), or_self] at h
      exact Prod.ext h.1 (Complex.ext h.2.1 h.2.2)
    exact ⟨hLi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hLi⟩

/-- The core of the tube is the far edge of the annulus. -/
theorem tube_core (t : ℝ) :
    C.tube (t, 0) = D.b (C.rho.toFun t) - D.width • D.vb (C.rho.toFun t) := by
  simp [tube, slabHeight, C.g_zero, C.annulus_G]

/-- The tube misses the spectators and the first curve. -/
theorem tube_notMem (p : ℝ × ℂ) : C.tube p ∉ S ∪ range D.a :=
  C.notMem_G _ _ (C.tube_mem_slab p).1 _ (C.tube_mem_slab p).2.le

/-- The tube meets of the band only a strip along the side. -/
theorem tube_ne_band {x y : ℝ} (hx0 : -1 ≤ x) (hx : x ≤ 1 - C.η) (hy : |y| ≤ 1)
    (hyx : |y| ≤ 3 / 4 ∨ x ≤ 0) (p : ℝ × ℂ) : C.tube p ≠ D.φ !₂[x, y, 0] :=
  C.band_G x y hx0 hx hy hyx _ _ (C.tube_mem_slab p).1 _ (C.tube_mem_slab p).2

/-- On `0 < z.re` the tube is read in the coordinates about the discs. -/
theorem cyl_tubeParam {p : ℝ × ℂ} (hp : 0 < p.2.re) : C.cyl (tubeParam p) = C.tube p := by
  obtain ⟨k, hk⟩ := cylParam_tubeParam hp
  simp only [cyl, hk, tube, C.rho.map_add_int]
  exact C.periodic_G_int k _ _

/-- **The coordinates are injective.** -/
theorem cyl_injective : InjOn C.cyl {q | q.1 ≠ 0} := fun q hq q' hq' e => by
  obtain ⟨hz, k, hk⟩ := C.isSmoothTubeMap_tube.eq_imp _ _ e
  rw [← tubeParam_cylParam hq, ← tubeParam_cylParam hq']
  simp only [tubeParam, hz, hk]
  refine Prod.ext ?_ rfl
  rw [show ((2 * π * ((cylParam q).1 + k) : ℝ) : ℂ) * Complex.I =
    ((2 * π * (cylParam q).1 : ℝ) : ℂ) * Complex.I + k * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The coordinates are smooth off `Z = 0`. -/
theorem contDiffAt_cyl {q : ℂ × ℝ} (hq : q.1 ≠ 0) : ContDiffAt ℝ ∞ C.cyl q := by
  set c : ℂ := q.1⁻¹
  have hc : c ≠ 0 := inv_ne_zero hq
  have harg : ContDiffAt ℝ ∞ (fun x : ℂ × ℝ => (Complex.log (c * x.1)).im) q := by
    exact Complex.imCLM.contDiff.contDiffAt.comp q
      (((Complex.contDiffAt_log (show c * q.1 ∈ Complex.slitPlane by
        simp [c, hq, Complex.one_mem_slitPlane])).restrict_scalars ℝ).comp q
        (contDiffAt_const.mul contDiffAt_fst))
  have hnorm : ContDiffAt ℝ ∞ (fun x : ℂ × ℝ => ‖x.1‖) q :=
    (contDiffAt_norm ℝ hq).comp q contDiffAt_fst
  have hloc : ContDiffAt ℝ ∞ (fun x : ℂ × ℝ =>
      C.tube ((Complex.log (c * x.1)).im / (2 * π) + Complex.arg q.1 / (2 * π),
        Complex.equivRealProdCLM.symm (‖x.1‖, ‖x.1‖ * x.2))) q :=
    C.isSmoothTubeMap_tube.smooth.contDiffAt.comp q
      (((harg.div_const _).add contDiffAt_const).prodMk
        (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp q
          (hnorm.prodMk (hnorm.mul contDiffAt_snd))))
  refine hloc.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually_ne hq] with x hx
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Complex.arg_mul_coe_angle hc hx)
  have hci : ∃ m : ℤ, Complex.arg c = -Complex.arg q.1 + m * (2 * π) := by
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Complex.arg_inv_coe_angle q.1)
    exact ⟨m, by linarith⟩
  obtain ⟨m, hm⟩ := hci
  have e : (Complex.log (c * x.1)).im / (2 * π) + Complex.arg q.1 / (2 * π) =
      Complex.arg x.1 / (2 * π) + ((k + m : ℤ) : ℝ) := by
    rw [Complex.log_im]
    push_cast
    field_simp
    linarith
  simp only [cyl, cylParam, e, tube, C.rho.map_add_int, C.periodic_G_int]
  rfl

/-- **The coordinates are regular off `Z = 0`.** -/
theorem bijective_fderiv_cyl {q : ℂ × ℝ} (hq : q.1 ≠ 0) : Bijective (fderiv ℝ C.cyl q) := by
  set p := cylParam q
  have hp : 0 < p.2.re := norm_pos_iff.2 hq
  have hev : C.cyl ∘ tubeParam =ᶠ[𝓝 p] C.tube := by
    filter_upwards [(Complex.continuous_re.comp continuous_snd).continuousAt.eventually
      (eventually_gt_nhds (show (0 : ℝ) < (Complex.re ∘ Prod.snd) p from hp))] with x hx
    exact C.cyl_tubeParam hx
  have hq' : tubeParam p = q := tubeParam_cylParam hq
  have h := hev.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p (by rw [hq']; exact (C.contDiffAt_cyl hq).differentiableAt (by simp))
    ((contDiffAt_tubeParam hp.ne').differentiableAt (by simp)), hq'] at h
  have hs : Surjective (fderiv ℝ C.cyl q) :=
    Surjective.of_comp (g := fderiv ℝ tubeParam p) (by
      have := (C.isSmoothTubeMap_tube.deriv_bijective p).2
      rw [← h] at this
      exact this)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ C.cyl q).toLinearMap) (by simp [Complex.finrank_real_complex])).2 hs, hs⟩

/-- **The level `‖Z‖ = 2` is the band near its side.** -/
theorem cyl_band (T : ℝ) {x : ℝ} (hx : |x - 1| < C.η) :
    C.cyl ((2 : ℝ) • Complex.exp ((2 * π * C.rho.symm.toFun T : ℝ) * Complex.I), bandHeight C.η x) =
      C.G (T, D.width, x - 1) := by
  have h := C.cyl_tubeParam (p := (C.rho.symm.toFun T, ⟨2, 2 * bandHeight C.η x⟩))
    (by norm_num)
  simp only [tubeParam] at h
  rw [show (2 * bandHeight C.η x) / 2 = bandHeight C.η x by ring] at h
  simp only [tube, div_self (two_ne_zero (α := ℝ)), C.g_one,
    slabHeight_bandHeight C.η_pos hx] at h
  rw [show C.rho.toFun (C.rho.symm.toFun T) = T from C.rho.toFun_symm T] at h
  exact h

end SlideWindow

end Kirby.SlideHandlebody

end
