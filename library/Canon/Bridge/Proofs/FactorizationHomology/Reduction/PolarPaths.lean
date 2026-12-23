/-
The planes of the collar and of the loops round a puncture, moved into sectors.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PolarCover
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PolarTurns
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RadialPush
import Canon.FactorizationHomology.MarkedPointModule
import Canon.FactorizationHomology.PunctureLoop

/-!
# The collar and the loops round a puncture in sectors

Seen in the plane without its origin, the collar of the puncture is a twisted sector west of it and
the disc attached at the end `x = +∞` a twisted sector east of it, both upright. A moving disc of
the loops round the centre and round the puncture is homotopic to the disc it starts from carried
once round.

* `FactorizationHomology.Bridge.westPath`, `eastPath`: the isotopies to the upright east sector and
  its half turn.
* `FactorizationHomology.Bridge.southShift`: from west to east through the south.
* `FactorizationHomology.Bridge.centreLoopDisc_homotopic`, `nearLoopDisc_homotopic`: the loops.
-/

universe u

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff ComplexConjugate Real

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface IncreasingMap Mfld2Op

theorem planeComplexMap_planeProd (a b : IncreasingMap) (z : ℂ) :
    planeComplexMap (planeProd.{u} a b) z = ⟨a z.re, b z.im⟩ := by
  rw [planeProd, planeComplexMap_planeHom]
  apply planeCoords.injective
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [PlaneMap.prod, planeCoords]

theorem planeComplexMap_punctureMap (z : ℂ) :
    planeComplexMap punctureMap.{u} z = ⟨-Real.exp (-(z.re + z.im ^ 2)),
      Real.exp (-(z.re + z.im ^ 2)) * Real.arctan z.im⟩ := by
  refine (congrArg planeCoords.symm (toPlane_toContinuousMap_punctureMap _)).trans ?_
  apply planeCoords.injective
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [planeCoords, -Complex.ofReal_exp]

theorem eq_of_puncturedComplex_eq {f g : Surface.plane.{u} false ⟶ puncturedPlane}
    (h : planeComplexMap (f ≫ puncturedIncl) = planeComplexMap (g ≫ puncturedIncl)) : f = g :=
  hom_eq_of_comp_eq puncturedIncl (planeComplexMap_injective h)

theorem planeRot_pi : planeRot.{u} π = planeRot (-π) := by
  conv_rhs => rw [← Category.comp_id (planeRot.{u} (-π)), ← planeRot_two_pi, planeRot_comp,
    show -π + 2 * π = π by ring]

/-! ### The west collar -/

/-- The data of the collar of the puncture. -/
def westData : SectorData where
  radial := IncreasingMap.id
  twist t := -t ^ 2 + Real.log (√(1 + Real.arctan t ^ 2))
  contDiff_twist := (contDiff_id.pow 2).neg.add
    (((contDiff_const.add (Real.contDiff_arctan.pow 2)).sqrt fun t => by positivity).log
      fun t => by positivity)
  angle := (IncreasingMap.arctan.comp IncreasingMap.arctan).comp (translate π)
  narrow x y := by
    have h : ∀ t, Real.arctan (Real.arctan t) ∈ Ioo (-(π / 2)) (π / 2) := fun t =>
      Real.arctan_mem_Ioo _
    have := (h x).2
    have := (h y).1
    change Real.arctan (Real.arctan x) + π - (Real.arctan (Real.arctan y) + π) < 2 * π
    linarith [Real.pi_pos]

theorem punctureCollar_eq : punctureCollar.{u} = planeRot π ≫ westData.hom := by
  refine eq_of_puncturedComplex_eq (funext fun z => ?_)
  rw [punctureCollar_incl, Category.assoc, SectorData.hom_incl,
    planeComplexMap_comp, planeComplexMap_complexPlaneHom, planeComplexMap_planeRot,
    Function.comp_apply, Complex.exp_pi_mul_I, neg_one_mul, planeComplexMap_punctureMap]
  have hs : (0 : ℝ) < √(1 + Real.arctan z.im ^ 2) := by positivity
  have ha : westData.angle (-z).im = -Real.arctan (Real.arctan z.im) + π := by
    change Real.arctan (Real.arctan (-z).im) + π = _
    simp
  have hl : westData.radial (-z).re + westData.twist (-z).im =
      -(z.re + z.im ^ 2) + Real.log (√(1 + Real.arctan z.im ^ 2)) := by
    simp [westData]
    ring
  rw [SectorData.map, SectorData.polar, ha, hl]
  refine Complex.ext ?_ ?_
  · simp [Complex.exp_re, Real.exp_add, Real.exp_log hs, Real.cos_arctan, -Complex.ofReal_pow]
    field_simp
  · simp [Complex.exp_im, Real.exp_add, Real.exp_log hs, Real.sin_arctan, -Complex.ofReal_pow]
    field_simp

/-- The upright sector east of the origin. -/
def eastRound : SectorData :=
  sectorData (-(π / 2)) (π / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- The upright plane east of the origin. -/
def eastDisc : Surface.plane.{u} false ⟶ puncturedPlane :=
  eastRound.hom

/-- The isotopy from the collar to the upright east sector carried half round. -/
def westPath : Path punctureCollar.{u} (turned eastDisc π) :=
  ((SectorData.straight westData (eastRound.shift π)).map (f := fun g => planeRot π ≫ g)
      ((Surface.continuous_comp false _ _ _).comp
        (continuous_const.prodMk continuous_id))).cast punctureCollar_eq
    (by rw [turned, eastDisc, SectorData.hom_rotatePunctured, planeRot_pi])

/-- The disc attached along the collar of the puncture. -/
def westAttach : Surface.plane.{u} false ⟶ puncturedPlane :=
  planeProd beyond IncreasingMap.id ≫ punctureCollar

/-- The attached disc spread over the whole collar. -/
def westAttachPath : Path westAttach.{u} punctureCollar where
  toFun t := planeProd (IncreasingMap.mix t beyond IncreasingMap.id) IncreasingMap.id ≫
    punctureCollar
  continuous_toFun := (Surface.continuous_comp false _ _ _).comp
    ((continuous_planeProd _ _ (continuous_mix _ _) continuous_snd).prodMk continuous_const)
  source' := by rw [mix_zero]; rfl
  target' := by rw [mix_one, planeProd_id, Category.id_comp]

/-! ### The east end -/

theorem two_lt_mix_beyond (s : I) (x : ℝ) :
    2 < IncreasingMap.mix s beyond (boxAround 4) x := by
  have h := lt_mix (t := s) (a := beyond) (b := boxAround 4) (x := x) (A := (2 : ℝ)) (B := (2 : ℝ))
    (two_lt_beyond x) (show (2 : ℝ) < bounded x + 4 by
      linarith [(abs_lt.1 (abs_bounded_lt x)).1])
  linarith

theorem planeProd_ne_zero {a b : IncreasingMap} (h : ∀ x, a x ≠ 0)
    (x : Surface.plane.{u} false) :
    Hom.toContinuousMap (planeProd a b) x ≠ ModelDisk.ofPlane 0 := fun e => by
  have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
    (((toPlane_forget_map_planeProd a b x).symm.trans (congrArg ModelDisk.toPlane e)).trans
      (ModelDisk.toPlane_ofPlane 0))
  simp [PlaneMap.prod] at h'
  exact h _ h'

/-- The disc of the loop round the centre at an extent of shrinking, before it moves. -/
def centreShrink (s : I) : Surface.plane.{u} false ⟶ puncturedPlane :=
  liftPunctured (planeProd (IncreasingMap.mix s beyond (boxAround 4))
    (IncreasingMap.mix s IncreasingMap.id bounded))
    (planeProd_ne_zero fun x => ((zero_lt_two).trans (two_lt_mix_beyond s x)).ne')

theorem continuous_centreShrink : Continuous centreShrink.{u} :=
  continuous_liftPunctured _
    (continuous_planeProd _ _ (continuous_mix _ _) (continuous_mix _ _)) _

/-- The disc attached at the end `x = +∞`. -/
def attachSector : Surface.plane.{u} false ⟶ puncturedPlane :=
  centreShrink 0

theorem attachSector_incl :
    attachSector.{u} ≫ puncturedIncl = planeProd beyond IncreasingMap.id := by
  rw [attachSector, centreShrink, liftPunctured_incl, mix_zero, mix_zero]

/-- The east end drawn as a sector. -/
def eastData : SectorData where
  radial := IncreasingMap.id
  twist t := Real.log (√(1 + t ^ 2))
  contDiff_twist := ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => by positivity).log
    fun t => by positivity
  angle := IncreasingMap.arctan
  narrow x y := by
    change Real.arctan x - Real.arctan y < 2 * π
    linarith [Real.arctan_lt_pi_div_two x, Real.neg_pi_div_two_lt_arctan y, Real.pi_pos]

/-- A map of the right half plane between the attached disc and the east sector. -/
def eastMap (s : I) (z : ℂ) : ℂ :=
  ((IncreasingMap.mix s beyond IncreasingMap.exp z.re : ℝ) : ℂ) +
    ((((1 - (s : ℝ)) + s * Real.exp z.re) * z.im : ℝ) : ℂ) * Complex.I

theorem eastMap_factor_pos (s : I) (x : ℝ) : 0 < (1 - (s : ℝ)) + s * Real.exp x := by
  rcases s.2.1.eq_or_lt with h | h
  · rw [← h]; norm_num
  · nlinarith [s.2.2, Real.exp_pos x]

theorem isPlaneEmbedding_eastMap (s : I) : IsPlaneEmbedding (eastMap s) where
  contDiff := (Complex.ofRealCLM.contDiff.comp
      ((IncreasingMap.mix s beyond IncreasingMap.exp).contDiff.comp Complex.reCLM.contDiff)).add
    ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.add (contDiff_const.mul
        (Real.contDiff_exp.comp Complex.reCLM.contDiff))).mul Complex.imCLM.contDiff)).mul
      contDiff_const)
  injective z w h := by
    obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
    simp [eastMap, -IncreasingMap.mix_apply, -Complex.ofReal_exp] at h1 h2
    have hre : z.re = w.re := (IncreasingMap.mix s beyond IncreasingMap.exp).injective h1
    rw [hre] at h2
    exact Complex.ext hre (mul_left_cancel₀ (eastMap_factor_pos s _).ne' h2)
  det_pos z := by
    let a := IncreasingMap.mix s beyond IncreasingMap.exp
    have hr := Complex.reCLM.hasFDerivAt (x := z)
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp z ((a.hasDerivAt z.re).comp_hasFDerivAt z hr)
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp z
      ((((((Real.hasDerivAt_exp z.re).const_mul (s : ℝ)).const_add
        (1 - (s : ℝ))).comp_hasFDerivAt z hr)).mul (Complex.imCLM.hasFDerivAt (x := z)))
    have h := h1.add (h2.mul_const Complex.I)
    rw [show fderiv ℝ (eastMap s) z = _ from h.fderiv, ← LinearMap.det_toMatrix Complex.basisOneI,
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, a]
    exact mul_pos (a.deriv_pos _) (eastMap_factor_pos s _)

theorem eastMap_zero (z : ℂ) :
    eastMap 0 z = planeComplexMap (attachSector.{u} ≫ puncturedIncl) z := by
  rw [attachSector_incl, planeComplexMap_planeProd]
  exact Complex.ext (by simp [eastMap]) (by simp [eastMap])

theorem eastMap_one (z : ℂ) : eastMap 1 z = eastData.map z := by
  have hs : (0 : ℝ) < √(1 + z.im ^ 2) := by positivity
  refine Complex.ext ?_ ?_ <;>
    simp [eastMap, SectorData.map, SectorData.polar, eastData, IncreasingMap.arctan,
      Complex.exp_re, Complex.exp_im, Real.exp_add, Real.exp_log hs, Real.cos_arctan,
      Real.sin_arctan] <;> field_simp

/-- The isotopy from the attached disc to the twisted east sector. -/
def eastShear : Path attachSector.{u} eastData.hom where
  toFun s := liftPunctured (complexPlaneHom (eastMap s) (isPlaneEmbedding_eastMap s)) fun x h => by
    have e := (congrArg ModelDisk.toPlane h).trans (ModelDisk.toPlane_ofPlane 0)
    have e0 : (eastMap s (planeCoords.symm (ModelDisk.toPlane x))).re = 0 := by
      have := congrArg (fun v => (planeCoords.symm v).re) e
      simp only [map_zero, Complex.zero_re] at this
      refine Eq.trans ?_ this
      refine congrArg Complex.re (planeCoords.symm_apply_apply _).symm
    simp [eastMap, -mix_apply] at e0
    have := lt_mix (t := s) (a := beyond) (b := IncreasingMap.exp)
      (x := (planeCoords.symm (ModelDisk.toPlane x)).re) (A := (0 : ℝ)) (B := (0 : ℝ))
      (zero_lt_two.trans (two_lt_beyond _)) (IncreasingMap.exp_pos _)
    linarith
  continuous_toFun := by
    refine continuous_liftPunctured _ (continuous_complexPlaneHom _ _ ?_) _
    have h := (continuous_mix beyond IncreasingMap.exp).comp
      (continuous_fst.prodMk (Complex.continuous_re.comp continuous_snd) :
        Continuous fun q : I × ℂ => (q.1, q.2.re))
    simp only [Function.comp_def] at h
    exact (Complex.continuous_ofReal.comp h).add ((Complex.continuous_ofReal.comp
      (by fun_prop)).mul continuous_const)
  source' := eq_of_puncturedComplex_eq (funext fun z => by
    rw [liftPunctured_incl, planeComplexMap_complexPlaneHom, eastMap_zero])
  target' := eq_of_puncturedComplex_eq (funext fun z => by
    rw [liftPunctured_incl, planeComplexMap_complexPlaneHom, SectorData.hom_incl,
      planeComplexMap_complexPlaneHom, eastMap_one])

/-- The isotopy from the attached disc to the upright east sector. -/
def eastPath : Path attachSector.{u} eastDisc :=
  eastShear.trans (SectorData.straight eastData eastRound)

/-- From west to east through the south. -/
def southShift : Path westAttach.{u} attachSector :=
  (westAttachPath.trans westPath).trans
    (((turnPath eastDisc π (2 * π)).cast rfl (turned_two_pi eastDisc).symm).trans eastPath.symm)

/-! ### The loop round the centre -/

/-- The disc of the loop round the centre at a time. -/
def centreDisc (t : ℝ) : Surface.plane.{u} false ⟶ puncturedPlane :=
  liftPunctured (planeProd ((IncreasingMap.mix (LoopTime.shrink t) beyond (boxAround 4)).comp
      (translate (4 * Real.cos (LoopTime.angle t) - 4)))
    ((IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded).comp
      (translate (-(4 * Real.sin (LoopTime.angle t)))))) (fun x h => by
    let a₀ := IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.squeeze bounded
    let b₀ := IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded
    have e := ((toPlane_forget_map_planeProd _ _ x).symm.trans
      (congrArg ModelDisk.toPlane h)).trans (ModelDisk.toPlane_ofPlane 0)
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e
    simp [PlaneMap.prod, -IncreasingMap.comp_apply] at e0 e1
    have ha : a₀ 0 = 0 := by simp [a₀, squeeze_of_nonpos, bounded_zero]
    have hb : b₀ 0 = 0 := by simp [b₀, bounded_zero]
    rcases separated_loop t with H | H
    · exact H 0 (ModelDisk.toPlane x 0) (ha.trans e0.symm)
    · exact H 0 (ModelDisk.toPlane x 1) (hb.trans e1.symm))

theorem centreDisc_incl (t : ℝ) :
    centreDisc.{u} t ≫ puncturedIncl =
      planeProd ((IncreasingMap.mix (LoopTime.shrink t) beyond (boxAround 4)).comp
          (translate (4 * Real.cos (LoopTime.angle t) - 4)))
        ((IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded).comp
          (translate (-(4 * Real.sin (LoopTime.angle t))))) :=
  liftPunctured_incl _ _

/-- The moving component of the loop round the centre is this disc. -/
theorem rectComponent_one_eq (t : ℝ) :
    (rectComponent (IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.squeeze bounded)
        (IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded)
        ((IncreasingMap.mix (LoopTime.shrink t) beyond (boxAround 4)).comp
          (translate (4 * Real.cos (LoopTime.angle t) - 4)))
        ((IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded).comp
          (translate (-(4 * Real.sin (LoopTime.angle t))))) (1 : Fin 2) :
      Surface.plane.{u} false ⟶ Surface.plane.{u} false) = centreDisc t ≫ puncturedIncl :=
  (centreDisc_incl t).symm

/-- The carried disc in the loop round the centre, between its translations. -/
def centreMix (p : I × I) (z : ℂ) : ℂ :=
  (1 - ((p.1 : ℝ) : ℂ)) * planeComplexMap (centreDisc.{0} p.2 ≫ puncturedIncl) z +
    (p.1 : ℝ) * planeComplexMap
      (turned (centreShrink.{0} (LoopTime.shrink p.2)) (-LoopTime.angle p.2) ≫ puncturedIncl) z

theorem planeComplexMap_centreShrink (s : I) (z : ℂ) :
    planeComplexMap (centreShrink.{u} s ≫ puncturedIncl) z =
      ⟨IncreasingMap.mix s beyond (boxAround 4) z.re,
        IncreasingMap.mix s IncreasingMap.id bounded z.im⟩ := by
  rw [centreShrink, liftPunctured_incl, planeComplexMap_planeProd]

theorem planeComplexMap_centreDisc (t : ℝ) (z : ℂ) :
    planeComplexMap (centreDisc.{u} t ≫ puncturedIncl) z =
      ⟨IncreasingMap.mix (LoopTime.shrink t) beyond (boxAround 4) z.re +
          (4 * Real.cos (LoopTime.angle t) - 4),
        IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded z.im +
          -(4 * Real.sin (LoopTime.angle t))⟩ := by
  rw [centreDisc_incl, planeComplexMap_planeProd]
  rfl

/-- The product of two bounded maps. -/
def boundedBox (z : ℂ) : ℂ :=
  (bounded z.re : ℂ) + (bounded z.im : ℂ) * Complex.I

theorem norm_boundedBox_lt (z : ℂ) : ‖boundedBox z‖ < 2 := by
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  linarith [abs_bounded_lt z.re, abs_bounded_lt z.im]

theorem contDiff_boundedBox : ContDiff ℝ ∞ boundedBox :=
  (Complex.ofRealCLM.contDiff.comp (bounded.contDiff.comp Complex.reCLM.contDiff)).add
    ((Complex.ofRealCLM.contDiff.comp (bounded.contDiff.comp Complex.imCLM.contDiff)).mul
      contDiff_const)

theorem hasFDerivAt_boundedBox (z : ℂ) :
    HasFDerivAt boundedBox (realLinear (((deriv bounded z.re + deriv bounded z.im) / 2 : ℝ) : ℂ)
      (((deriv bounded z.re - deriv bounded z.im) / 2 : ℝ) : ℂ)) z := by
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp z
    ((bounded.hasDerivAt z.re).comp_hasFDerivAt z (Complex.reCLM.hasFDerivAt (x := z)))
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp z
    ((bounded.hasDerivAt z.im).comp_hasFDerivAt z (Complex.imCLM.hasFDerivAt (x := z)))
  refine (h1.add (h2.mul_const Complex.I)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  refine Complex.ext ?_ ?_ <;> simp <;> ring

/-- A mixture of the box and the carried box. -/
def boxMix (s : ℝ) (w : ℂ) (z : ℂ) : ℂ :=
  (1 - (s : ℂ)) * boundedBox z + (s : ℂ) * (conj w * boundedBox (w * z))

theorem isPlaneEmbedding_boxMix {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ = 1) (c : ℂ) :
    IsPlaneEmbedding fun z => c + boxMix s w z := by
  refine (IsPlaneEmbedding.of_fderiv_eq_realLinear (g := boxMix s w)
    ((contDiff_const.mul contDiff_boundedBox).add (contDiff_const.mul (contDiff_const.mul
      (contDiff_boundedBox.comp (contDiff_const.mul contDiff_id))))) fun z => ?_).const_add c
  let p : ℂ → ℝ := fun z => (deriv bounded z.re + deriv bounded z.im) / 2
  let q : ℂ → ℝ := fun z => (deriv bounded z.re - deriv bounded z.im) / 2
  have hpq : ∀ z, |q z| < p z := fun z => by
    have := bounded.deriv_pos z.re
    have := bounded.deriv_pos z.im
    exact abs_lt.2 ⟨by simp [p, q]; linarith, by simp [p, q]; linarith⟩
  refine ⟨(1 - s) * p z + s * p (w * z),
    ((1 - s) * q z : ℝ) + ((s * q (w * z) : ℝ) : ℂ) * conj w ^ 2, ?_, ?_⟩
  · refine lt_of_le_of_lt (norm_add_le _ _) ?_
    simp only [norm_mul, norm_pow, RCLike.norm_conj, hw, one_pow, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    rw [abs_of_nonneg hs.1, abs_of_nonneg (sub_nonneg.2 hs.2)]
    rcases hs.1.eq_or_lt with h | h
    · subst h; simpa using hpq z
    · nlinarith [hpq z, hpq (w * z), hs.2]
  · have h1 := (hasFDerivAt_boundedBox z).const_mul (1 - (s : ℂ))
    have h2 := (((hasFDerivAt_boundedBox (w * z)).comp z
      ((hasFDerivAt_id z).const_mul w)).const_mul (conj w)).const_mul (s : ℂ)
    rw [show fderiv ℝ (boxMix s w) z = _ from (h1.add h2).fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    simp [p, q, map_mul, -Complex.mul_re, -Complex.mul_im]
    linear_combination (s : ℂ) * (((deriv bounded (w * z).re : ℝ) + (deriv bounded (w * z).im : ℝ) : ℂ) / 2)
      * v * ((Complex.conj_mul' w).trans (by simp [hw]) : conj w * w = (1 : ℂ))

theorem norm_boxMix_lt {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ = 1) (z : ℂ) :
    ‖boxMix s w z‖ < 4 := by
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  have e : ‖(1 - (s : ℂ))‖ = 1 - s := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 hs.2)]
  rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, hw, e, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hs.1]
  nlinarith [norm_boundedBox_lt z, norm_boundedBox_lt (w * z), norm_nonneg (boundedBox z),
    norm_nonneg (boundedBox (w * z)), hs.1, hs.2]

theorem centreMix_cases (p : I × I) :
    (∃ w : ℂ, ‖w‖ = 1 ∧ centreMix p = fun z => 4 * conj w + boxMix p.1 w z) ∨
      centreMix p = planeComplexMap (centreShrink.{0} (LoopTime.shrink p.2) ≫ puncturedIncl) := by
  rcases LoopTime.shrink_eq_one_or (p.2 : ℝ) with h | ⟨hc, hs⟩
  · refine Or.inl ⟨Complex.exp (LoopTime.angle p.2 * Complex.I),
      Complex.norm_exp_ofReal_mul_I _, funext fun z => ?_⟩
    have he : conj (Complex.exp (LoopTime.angle p.2 * Complex.I)) =
        Complex.exp ((-LoopTime.angle p.2 : ℝ) * Complex.I) := by
      rw [← Complex.exp_conj]
      congr 1
      simp
    have hbox : ∀ z : ℂ, (⟨bounded z.re + 4, bounded z.im⟩ : ℂ) = 4 + boundedBox z := fun z =>
      Complex.ext (by simp [boundedBox]; ring) (by simp [boundedBox])
    rw [centreMix, planeComplexMap_centreDisc, planeComplexMap_turned,
      planeComplexMap_centreShrink, h]
    simp only [mix_one, comp_apply, translate_apply, hbox, he, boxMix]
    rw [show -((((-LoopTime.angle p.2 : ℝ)) : ℂ) * Complex.I) =
      (LoopTime.angle p.2 : ℂ) * Complex.I by push_cast; ring]
    have e : (⟨bounded z.re + 4 + (4 * Real.cos (LoopTime.angle p.2) - 4),
        bounded z.im + -(4 * Real.sin (LoopTime.angle p.2))⟩ : ℂ) =
        4 * Complex.exp ((-LoopTime.angle p.2 : ℝ) * Complex.I) + boundedBox z :=
      Complex.ext (by simp [boundedBox, Complex.exp_re]; ring)
        (by simp [boundedBox, Complex.exp_im]; ring)
    rw [e]
    ring
  · refine Or.inr (funext fun z => ?_)
    have h1 : Complex.exp (LoopTime.angle p.2 * Complex.I) = 1 :=
      Complex.ext (by simp [Complex.exp_re, hc]) (by simp [Complex.exp_im, hs])
    have h2 : Complex.exp ((-LoopTime.angle p.2 : ℝ) * Complex.I) = 1 :=
      Complex.ext (by simp [Complex.exp_re, hc]) (by simp [Complex.exp_im, hs])
    rw [centreMix, planeComplexMap_centreDisc, planeComplexMap_turned,
      planeComplexMap_centreShrink, hc, hs, h2,
      show -((((-LoopTime.angle p.2 : ℝ)) : ℂ) * Complex.I) =
        (LoopTime.angle p.2 : ℂ) * Complex.I by push_cast; ring, h1]
    refine Complex.ext ?_ ?_ <;> simp [planeComplexMap_centreShrink, -mix_apply] <;> ring

theorem isPlaneEmbedding_centreMix (p : I × I) : IsPlaneEmbedding (centreMix p) := by
  rcases centreMix_cases p with ⟨w, hw, h⟩ | h <;> rw [h]
  · exact isPlaneEmbedding_boxMix ⟨p.1.2.1, p.1.2.2⟩ hw _
  · exact isPlaneEmbedding_planeComplexMap _

theorem centreMix_ne_zero (p : I × I) (z : ℂ) : centreMix p z ≠ 0 := by
  rcases centreMix_cases p with ⟨w, hw, h⟩ | h <;> rw [h]
  · intro e
    have := norm_boxMix_lt ⟨p.1.2.1, p.1.2.2⟩ hw z
    rw [← norm_neg, ← eq_neg_of_add_eq_zero_left e] at this
    simp [hw] at this
  · intro e
    rw [planeComplexMap_centreShrink] at e
    exact ((zero_lt_two).trans (two_lt_mix_beyond _ _)).ne' (congrArg Complex.re e)

/-- The disc of the loop round the centre, as a loop. -/
def centreLoopDisc : Path attachSector.{u} attachSector where
  toFun t := centreDisc t
  continuous_toFun := by
    have hs : Continuous fun t : I => LoopTime.shrink (t : ℝ) :=
      LoopTime.continuous_shrink.comp continuous_subtype_val
    have ha : Continuous fun q : I × ℝ => LoopTime.angle (q.1 : ℝ) :=
      LoopTime.continuous_angle.comp (continuous_subtype_val.comp continuous_fst)
    have hm : ∀ a b : IncreasingMap,
        Continuous fun q : I × ℝ => IncreasingMap.mix (LoopTime.shrink (q.1 : ℝ)) a b q.2 :=
      fun a b => (continuous_mix a b).comp ((hs.comp continuous_fst).prodMk continuous_snd)
    refine continuous_liftPunctured (fun t : I => _) (continuous_planeProd _ _ ?_ ?_)
      (fun t : I => _)
    · exact (hm _ _).add (((Real.continuous_cos.comp ha).const_mul 4).sub continuous_const)
    · exact (hm _ _).add ((Real.continuous_sin.comp ha).const_mul 4).neg
  source' := eq_of_puncturedComplex_eq (funext fun z => by
    rw [planeComplexMap_centreDisc, attachSector, planeComplexMap_centreShrink]
    simp [LoopTime.shrink_of_le, LoopTime.angle_of_le])
  target' := eq_of_puncturedComplex_eq (funext fun z => by
    rw [planeComplexMap_centreDisc, attachSector, planeComplexMap_centreShrink]
    simp [LoopTime.shrink_of_ge, LoopTime.angle_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1)])

/-- The carried disc of the loop round the centre. -/
def centreTurned : Path attachSector.{u} attachSector where
  toFun t := turned (centreShrink (LoopTime.shrink t)) (-LoopTime.angle t)
  continuous_toFun := continuous_turned
    (continuous_centreShrink.comp (LoopTime.continuous_shrink.comp continuous_subtype_val))
    (LoopTime.continuous_angle.comp continuous_subtype_val).neg
  source' := by simp [LoopTime.shrink_of_le, LoopTime.angle_of_le, turned_zero, attachSector]
  target' := by
    simp [LoopTime.shrink_of_ge, LoopTime.angle_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1),
      turned_neg_two_pi, attachSector]

theorem centreLoopDisc_homotopic_turned : centreLoopDisc.{u}.Homotopic centreTurned := by
  have hcd : ∀ (t : I) (z : ℂ), planeComplexMap (centreDisc.{u} t ≫ puncturedIncl) z =
      planeComplexMap (centreDisc.{0} t ≫ puncturedIncl) z := fun t z => by
    rw [planeComplexMap_centreDisc, planeComplexMap_centreDisc]
  have hct : ∀ (t : I) (z : ℂ), planeComplexMap (centreTurned.{u} t ≫ puncturedIncl) z =
      planeComplexMap (turned (centreShrink.{0} (LoopTime.shrink t)) (-LoopTime.angle t) ≫
        puncturedIncl) z := fun t z => by
    show planeComplexMap (turned _ _ ≫ _) z = _
    rw [planeComplexMap_turned, planeComplexMap_turned, planeComplexMap_centreShrink,
      planeComplexMap_centreShrink]
  refine ⟨{
    toFun := fun p => liftPunctured (complexPlaneHom (centreMix p) (isPlaneEmbedding_centreMix p))
      fun x h => centreMix_ne_zero p (planeCoords.symm (ModelDisk.toPlane x)) ?_
    continuous_toFun := continuous_liftPunctured _ (continuous_complexPlaneHom _ _ ?_) _
    map_zero_left := fun t => eq_of_puncturedComplex_eq (funext fun z => ?_)
    map_one_left := fun t => eq_of_puncturedComplex_eq (funext fun z => ?_)
    prop' := ?_ }⟩
  · refine planeCoords.injective (Eq.trans ?_ (map_zero _).symm)
    exact (congrArg ModelDisk.toPlane h).trans (ModelDisk.toPlane_ofPlane 0)
  · have e : (fun q : (I × I) × ℂ => centreMix q.1 q.2) = fun q : (I × I) × ℂ =>
        (1 - ((q.1.1 : ℝ) : ℂ)) * ((((IncreasingMap.mix (LoopTime.shrink (q.1.2 : ℝ)) beyond
            (boxAround 4)) q.2.re + (4 * Real.cos (LoopTime.angle (q.1.2 : ℝ)) - 4) : ℝ) : ℂ) +
          (((IncreasingMap.mix (LoopTime.shrink (q.1.2 : ℝ)) IncreasingMap.id bounded) q.2.im +
            -(4 * Real.sin (LoopTime.angle (q.1.2 : ℝ))) : ℝ) : ℂ) * Complex.I) +
        ((q.1.1 : ℝ) : ℂ) * (Complex.exp ((-LoopTime.angle (q.1.2 : ℝ) : ℝ) * Complex.I) *
          ((((IncreasingMap.mix (LoopTime.shrink (q.1.2 : ℝ)) beyond (boxAround 4))
            (Complex.exp (-((-LoopTime.angle (q.1.2 : ℝ) : ℝ) * Complex.I)) * q.2).re : ℝ) : ℂ) +
          (((IncreasingMap.mix (LoopTime.shrink (q.1.2 : ℝ)) IncreasingMap.id bounded)
            (Complex.exp (-((-LoopTime.angle (q.1.2 : ℝ) : ℝ) * Complex.I)) * q.2).im : ℝ) : ℂ) *
              Complex.I)) := by
      funext q
      rw [centreMix, planeComplexMap_centreDisc, planeComplexMap_turned,
        planeComplexMap_centreShrink]
      simp only [← Complex.mk_eq_add_mul_I]
    rw [e]
    have hs := LoopTime.continuous_shrink
    have ha := LoopTime.continuous_angle
    have hb := beyond.contDiff.continuous
    have hc := bounded.contDiff.continuous
    have hd := (boxAround 4).contDiff.continuous
    simp only [IncreasingMap.mix_apply, IncreasingMap.id_apply]
    fun_prop
  · show planeComplexMap _ z = planeComplexMap (centreDisc t ≫ _) z
    rw [liftPunctured_incl, planeComplexMap_complexPlaneHom, hcd]
    simp [centreMix]
  · show planeComplexMap _ z = planeComplexMap (centreTurned t ≫ _) z
    rw [liftPunctured_incl, planeComplexMap_complexPlaneHom, hct]
    simp [centreMix]
  · rintro s t ht
    refine eq_of_puncturedComplex_eq (funext fun z => ?_)
    show planeComplexMap (_ ≫ _) z = planeComplexMap (centreDisc t ≫ _) z
    simp only [ContinuousMap.coe_mk, liftPunctured_incl, planeComplexMap_complexPlaneHom, hcd]
    obtain ⟨hsh, hc, hsn⟩ : LoopTime.shrink (t : ℝ) = 0 ∧ Real.cos (LoopTime.angle t) = 1 ∧
        Real.sin (LoopTime.angle t) = 0 := by
      rcases ht with rfl | rfl
      · simp [LoopTime.shrink_of_le, LoopTime.angle_of_le]
      · simp [LoopTime.shrink_of_ge, LoopTime.angle_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1)]
    have h1 : Complex.exp (LoopTime.angle t * Complex.I) = 1 :=
      Complex.ext (by simp [Complex.exp_re, hc]) (by simp [Complex.exp_im, hsn])
    have h2 : Complex.exp ((-LoopTime.angle t : ℝ) * Complex.I) = 1 :=
      Complex.ext (by simp [Complex.exp_re, hc]) (by simp [Complex.exp_im, hsn])
    rw [centreMix, planeComplexMap_centreDisc, planeComplexMap_turned,
      planeComplexMap_centreShrink, hc, hsn, hsh, h2,
      show -((((-LoopTime.angle t : ℝ)) : ℂ) * Complex.I) =
        (LoopTime.angle t : ℂ) * Complex.I by push_cast; ring, h1]
    refine Complex.ext ?_ ?_ <;> simp [-mix_apply] <;> ring

/-- Shrinking less and turning evenly. -/
theorem homotopic_turn {g : I → (Surface.plane.{u} false ⟶ puncturedPlane)} (hg : Continuous g)
    (shr : C(I, I)) (hshr₀ : shr 0 = 0) (hshr₁ : shr 1 = 0) (θ : C(I, ℝ)) {b : ℝ} (hθ₀ : θ 0 = 0)
    (hθ₁ : θ 1 = b) (hb : turned (g 0) b = g 0) (γ : Path (g 0) (g 0))
    (hγ : ∀ t, γ t = turned (g (shr t)) (θ t)) :
    γ.Homotopic ((turnPath (g 0) 0 b).cast (turned_zero _).symm hb.symm) := by
  refine ⟨{
    toFun := fun p => turned (g (unitInterval.symm p.1 * shr p.2))
      ((1 - (p.1 : ℝ)) * θ p.2 + p.1 * ((p.2 : ℝ) * b))
    continuous_toFun := continuous_turned (hg.comp (Continuous.subtype_mk (by fun_prop) _))
      (by fun_prop)
    map_zero_left := fun t => by simp [hγ]
    map_one_left := fun t => by simp [turnPath_apply]
    prop' := ?_ }⟩
  rintro s t (rfl | rfl)
  · simp [hγ, hshr₀, hθ₀]
  · simp [hγ, hshr₁, hθ₁, show (1 - (s : ℝ)) * b + s * b = b by ring]

/-- **The loop round the centre carries the attached disc once round clockwise.** -/
theorem centreLoopDisc_homotopic :
    centreLoopDisc.{u}.Homotopic (turnLoopBack attachSector) :=
  centreLoopDisc_homotopic_turned.trans
    (homotopic_turn continuous_centreShrink
      ⟨fun t => LoopTime.shrink t, LoopTime.continuous_shrink.comp continuous_subtype_val⟩
      (LoopTime.shrink_of_le le_rfl) (LoopTime.shrink_of_ge le_rfl)
      ⟨fun t => -LoopTime.angle t, (LoopTime.continuous_angle.comp continuous_subtype_val).neg⟩
      (by simp [LoopTime.angle_of_le])
      (by simp [LoopTime.angle_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1)])
      (turned_neg_two_pi _) centreTurned fun _ => rfl)

/-! ### The loop round the puncture -/

/-- The nearer disc of the loop round the puncture at an extent of shrinking, before it moves. -/
def nearShrink (s : I) : Surface.plane.{u} false ⟶ puncturedPlane :=
  planeProd (IncreasingMap.mix s beyond nearMap) (IncreasingMap.mix s IncreasingMap.id bounded) ≫
    punctureCollar

/-- The farther disc of the loop round the puncture at an extent of shrinking. -/
def farShrink (s : I) : Surface.plane.{u} false ⟶ puncturedPlane :=
  planeProd farMap (IncreasingMap.mix s IncreasingMap.id bounded) ≫ punctureCollar

theorem continuous_nearShrink : Continuous nearShrink.{u} :=
  (Surface.continuous_comp false _ _ _).comp
    ((continuous_planeProd _ _ (continuous_mix _ _) (continuous_mix _ _)).prodMk continuous_const)

theorem continuous_farShrink : Continuous farShrink.{u} :=
  (Surface.continuous_comp false _ _ _).comp ((continuous_planeProd _ _
    (farMap.contDiff.continuous.comp continuous_snd) (continuous_mix _ _)).prodMk continuous_const)

theorem nearShrink_zero : nearShrink.{u} 0 = westAttach := by
  rw [nearShrink, mix_zero, mix_zero]
  rfl

/-- The nearer disc of the loop round the puncture, as a loop. -/
def nearLoopDisc : Path westAttach.{u} westAttach where
  toFun t := turned (nearShrink (LoopTime.shrink t)) (LoopTime.angle t)
  continuous_toFun := continuous_turned
    (continuous_nearShrink.comp (LoopTime.continuous_shrink.comp continuous_subtype_val))
    (LoopTime.continuous_angle.comp continuous_subtype_val)
  source' := by simp [LoopTime.shrink_of_le, LoopTime.angle_of_le, turned_zero, nearShrink_zero]
  target' := by
    simp [LoopTime.shrink_of_ge, LoopTime.angle_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1),
      turned_two_pi, nearShrink_zero]

/-- The farther disc of the loop round the puncture, as a loop. -/
def farLoopDisc : Path (farShrink.{u} 0) (farShrink 0) where
  toFun t := farShrink (LoopTime.shrink t)
  continuous_toFun :=
    continuous_farShrink.comp (LoopTime.continuous_shrink.comp continuous_subtype_val)
  source' := by simp [LoopTime.shrink_of_le]
  target' := by simp [LoopTime.shrink_of_ge]

theorem farLoopDisc_incl (t : I) :
    farLoopDisc.{u} t ≫ puncturedIncl =
      planeProd farMap (IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded) ≫
        punctureMap := by
  show farShrink _ ≫ _ = _
  rw [farShrink, Category.assoc, punctureCollar_incl]

theorem nearLoopDisc_incl (t : I) :
    nearLoopDisc.{u} t ≫ puncturedIncl = planeRot (-LoopTime.angle t) ≫
      planeProd (IncreasingMap.mix (LoopTime.shrink t) beyond nearMap)
        (IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded) ≫
      punctureMap ≫ planeRot (LoopTime.angle t) := by
  show turned _ _ ≫ _ = _
  rw [turned_incl, nearShrink, Category.assoc (planeProd _ _), punctureCollar_incl,
    Category.assoc]

/-- The components of the loop of two discs near a point are these two loops, in the chart. -/
theorem nearComponent_eq {S : Surface.{u} false} (e : Surface.plane.{u} false ⟶ S) (t : I) :
    (nearComponent e farMap (IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded)
        (IncreasingMap.mix (LoopTime.shrink t) beyond nearMap) (LoopTime.angle t) 0 :
      Surface.plane.{u} false ⟶ S) = farLoopDisc t ≫ puncturedIncl ≫ e ∧
    (nearComponent e farMap (IncreasingMap.mix (LoopTime.shrink t) IncreasingMap.id bounded)
        (IncreasingMap.mix (LoopTime.shrink t) beyond nearMap) (LoopTime.angle t) 1 :
      Surface.plane.{u} false ⟶ S) = nearLoopDisc t ≫ puncturedIncl ≫ e := by
  have h0 := congrArg (· ≫ e) (farLoopDisc_incl t)
  have h1 := congrArg (· ≫ e) (nearLoopDisc_incl t)
  simp only [Category.assoc] at h0 h1
  exact ⟨h0.symm, h1.symm⟩

/-- **The loop round the puncture carries the attached disc once round anticlockwise.** -/
theorem nearLoopDisc_homotopic : nearLoopDisc.{u}.Homotopic (turnLoop westAttach) := by
  have h := homotopic_turn (g := nearShrink.{u}) continuous_nearShrink
      ⟨fun t => LoopTime.shrink t, LoopTime.continuous_shrink.comp continuous_subtype_val⟩
      (LoopTime.shrink_of_le le_rfl) (LoopTime.shrink_of_ge le_rfl)
      ⟨fun t => LoopTime.angle t, LoopTime.continuous_angle.comp continuous_subtype_val⟩
      (by simp [LoopTime.angle_of_le])
      (LoopTime.angle_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1))
      (turned_two_pi _) (nearLoopDisc.cast nearShrink_zero nearShrink_zero) fun _ => rfl
  obtain ⟨H⟩ := h
  exact ⟨{
    toFun := H
    map_zero_left := fun t => H.apply_zero t
    map_one_left := fun t => (H.apply_one t).trans (by simp [turnLoop, turnPath_apply,
      nearShrink_zero])
    prop' := fun s t ht => H.prop' s t ht }⟩

end FactorizationHomology.Bridge

end
