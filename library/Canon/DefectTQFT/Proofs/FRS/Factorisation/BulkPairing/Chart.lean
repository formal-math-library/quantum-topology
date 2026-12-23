/-
The screen of the sketch of the two-point sphere as a chart of the three-sphere.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.ShellReading
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.Shapes
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# The screen of the two-point sphere in the three-sphere

The drawing of the two-point sphere, read in the sphere times the line and carried along the radii
of the shell, is a positive injective map of space to space; its screen is a chart of the
three-sphere.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.unscreen`: from the screen to the coordinates of the drawing.
* `DefectTQFT.FRS.SphereSketch.drawingSpace`: the drawing in space.
* `DefectTQFT.FRS.SphereSketch.screenChart`: the chart.

## Main results

* `DefectTQFT.FRS.SphereSketch.drawingSpace_eq`: along the radii.
* `DefectTQFT.FRS.SphereSketch.isSpaceChart_screenChart`: it is a chart.
-/

open Set Function Real RibbonGraphB
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open DGGPR.StateSpace.SphereGluing (near injective_near isLocalDiffeomorph_near preservesAt_near)
open LatticeConjectures.Skein (IsSpaceChart)
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

/-- The levels run from `-6` to `19 / 10` over the unit interval. -/
def climb : ℝ ≃o ℝ where
  toFun h := -6 + 79 / 10 * h
  invFun Z := (Z + 6) * (10 / 79)
  left_inv h := by ring
  right_inv Z := by ring
  map_rel_iff' := by
    intro a b
    simp only [Equiv.coe_fn_mk]
    constructor <;> intro h <;> linarith

theorem climb_apply (h : ℝ) : climb h = -6 + 79 / 10 * h :=
  rfl

theorem contDiff_climb : ContDiff ℝ ∞ climb :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

/-- From the screen to the coordinates of the drawing. -/
def unscreen (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (lift (13 * p.2.1 - 10) (climb p.2.2) + 40 * (p.1 - 1 / 2), 13 * p.2.1 - 10, climb p.2.2)

/-- A point drawn on the screen comes back to itself. -/
theorem unscreen_screen (η X h : ℝ) :
    unscreen (drawDepth η X (climb h), screen X, h) = (η, X, climb h) := by
  have e : 13 * screen X - 10 = X := by simp only [screen]; ring
  simp only [unscreen, e, drawDepth]
  exact Prod.ext (by ring) rfl

theorem unscreen_injective : Injective unscreen := by
  intro p p' h
  simp only [unscreen, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain e2 : p.2.1 = p'.2.1 := by linarith
  obtain e3 : p.2.2 = p'.2.2 := climb.injective h3
  rw [e2, e3] at h1
  exact Prod.ext (by linarith) (Prod.ext e2 e3)

theorem contDiff_unscreen : ContDiff ℝ ∞ unscreen := by
  have hX : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 13 * p.2.1 - 10 := by fun_prop
  have hZ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => climb p.2.2 := contDiff_climb.comp (by fun_prop)
  exact ((contDiff_lift.comp (hX.prodMk hZ)).add (by fun_prop)).prodMk (hX.prodMk hZ)

theorem det3_fderiv_unscreen (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ unscreen p (1, 0, 0)) (fderiv ℝ unscreen p (0, 1, 0))
      (fderiv ℝ unscreen p (0, 0, 1)) := by
  have hd := (contDiff_unscreen.differentiable (by simp)) p
  have hX : HasFDerivAt (fun p : ℝ × ℝ × ℝ => 13 * p.2.1 - 10)
      ((13 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    (hasFDerivAt_snd.fst.const_mul _).sub_const _
  have hZ : HasFDerivAt (fun p : ℝ × ℝ × ℝ => climb p.2.2)
      ((79 / 10 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      p :=
    (hasFDerivAt_snd.snd.const_mul _).const_add _
  have hl := ((contDiff_lift.differentiable (by simp)) _).hasFDerivAt.comp p (hX.prodMk hZ)
  have h := (hl.add ((hasFDerivAt_fst.sub_const (1 / 2)).const_mul 40)).prodMk (hX.prodMk hZ)
  erw [h.fderiv]
  simp [det3, Prod.mk_zero_zero]

/-- A point of the unit sphere over the plane, times its height in radii, about the centre of the
shell. -/
def drawingSpace (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let w := planeTilt (p.2.1 - shear p.1, p.2.2)
  (middleRadius, 0, 0) + (heightRadius p.1 / (1 + w.1 ^ 2 + w.2 ^ 2)) • planeSpace w

/-- **The drawing is carried along the radii of the shell.** -/
theorem drawingSpace_eq (p : ℝ × ℝ × ℝ) :
    drawingSpace p =
      Knot.coords3 (cylinderSpace (planePt (planeTilt (p.2.1 - shear p.1, p.2.2)), p.1)) := by
  set w := planeTilt (p.2.1 - shear p.1, p.2.2)
  have h1 : ofE3 (sphereVec (planePt w)) = (1 + w.1 ^ 2 + w.2 ^ 2)⁻¹ • planeSpace w :=
    spherePos_planePt w
  show (middleRadius, (0 : ℝ), (0 : ℝ)) + (heightRadius p.1 / (1 + w.1 ^ 2 + w.2 ^ 2)) •
    planeSpace w = Knot.coords3 (shellCentre + heightRadius p.1 • sphereVec (planePt w))
  rw [div_eq_mul_inv, mul_smul, ← h1, map_add, map_smul,
    show Knot.coords3 shellCentre = (middleRadius, (0 : ℝ), (0 : ℝ)) by
      simp [shellCentre, Knot.coords3]]
  rfl

theorem drawingSpace_injective : Injective drawingSpace := by
  intro p p' h
  rw [drawingSpace_eq, drawingSpace_eq] at h
  have h' := congrArg spaceCylinder (Knot.coords3_injective h)
  simp only [spaceCylinder_cylinderSpace, Prod.mk.injEq] at h'
  obtain ⟨h1, h2⟩ := h'
  obtain ⟨h3, h4⟩ := Prod.mk.inj (planeTilt_injective (planePt_injective h1))
  rw [h2] at h3
  exact Prod.ext h2 (Prod.ext (sub_left_injective h3) h4)

theorem contDiff_drawingSpace : ContDiff ℝ ∞ drawingSpace := by
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => planeTilt (p.2.1 - shear p.1, p.2.2) :=
    planeTilt.contDiff.comp ((contDiff_snd.fst.sub (contDiff_shear.comp contDiff_fst)).prodMk
      contDiff_snd.snd)
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => heightRadius p.1 := by
    unfold heightRadius
    fun_prop
  refine contDiff_const.add ((hr.div ?_ fun p => ?_).smul (contDiff_planeSpace.comp hw))
  · exact (contDiff_const.add (hw.fst.pow 2)).add (hw.snd.pow 2)
  · positivity

theorem hasDerivAt_radial {η a b : ℝ → ℝ} {η' a' b' t : ℝ} (hη : HasDerivAt η η' t)
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun t => (heightRadius (η t) / (1 + a t ^ 2 + b t ^ 2)) • planeSpace (a t, b t))
      ((heightRadius (η t) / (1 + a t ^ 2 + b t ^ 2)) •
          (-2 * (a t * a' + b t * b'), 2 * a', 2 * b') +
        (heightRadius (η t) / (1 + a t ^ 2 + b t ^ 2) *
          (η' / 8 - 2 * (a t * a' + b t * b') / (1 + a t ^ 2 + b t ^ 2))) •
          planeSpace (a t, b t)) t := by
  have hn : 1 + a t ^ 2 + b t ^ 2 ≠ 0 := by positivity
  have hr : HasDerivAt (fun t => heightRadius (η t)) (heightRadius (η t) * (η' / 8)) t :=
    ((hη.add_const 1).div_const 8).exp
  have hN : HasDerivAt (fun t => 1 + a t ^ 2 + b t ^ 2) (2 * a t * a' + 2 * b t * b') t :=
    ((((ha.pow 2).const_add 1).add (hb.pow 2)).congr_deriv (by simp))
  have hd := hr.fun_div hN hn
  have hP : HasDerivAt (fun t => planeSpace (a t, b t))
      (-2 * (a t * a' + b t * b'), 2 * a', 2 * b') t := by
    refine ((((ha.pow 2).const_sub 1).sub (hb.pow 2)).congr_deriv ?_).prodMk
      ((ha.const_mul 2).prodMk (hb.const_mul 2))
    ring
  refine (hd.smul hP).congr_deriv ?_
  congr 2
  field_simp

theorem det3_fderiv_drawingSpace (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ drawingSpace p (1, 0, 0)) (fderiv ℝ drawingSpace p (0, 1, 0))
      (fderiv ℝ drawingSpace p (0, 0, 1)) := by
  have hd := (contDiff_drawingSpace.differentiable (by simp)) p
  rw [← hd.lineDeriv_eq_fderiv, ← hd.lineDeriv_eq_fderiv, ← hd.lineDeriv_eq_fderiv]
  obtain ⟨η, X, Z⟩ := p
  set a := X - shear η
  set b := Z - tilt * a with hb
  have key : ∀ v : ℝ × ℝ × ℝ, lineDeriv ℝ drawingSpace (η, X, Z) v =
      (heightRadius η / (1 + a ^ 2 + b ^ 2)) •
          (-2 * (a * (v.2.1 - deriv shear η * v.1) + b * (v.2.2 - tilt * (v.2.1 - deriv shear η * v.1))),
            2 * (v.2.1 - deriv shear η * v.1), 2 * (v.2.2 - tilt * (v.2.1 - deriv shear η * v.1))) +
        (heightRadius η / (1 + a ^ 2 + b ^ 2) * (v.1 / 8 -
          2 * (a * (v.2.1 - deriv shear η * v.1) + b * (v.2.2 - tilt * (v.2.1 - deriv shear η * v.1))) /
            (1 + a ^ 2 + b ^ 2))) • planeSpace (a, b) := by
    rintro ⟨u, v, w⟩
    have h1 : HasDerivAt (fun t : ℝ => η + t * u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add η
    have h2 : HasDerivAt (fun t : ℝ => X + t * v - shear (η + t * u))
        (v - deriv shear η * u) 0 := by
      have hv : HasDerivAt (fun t : ℝ => X + t * v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add X
      exact hv.sub ((contDiff_shear.differentiable (by simp) η).hasDerivAt.comp_of_eq 0 h1 (by simp))
    have h3 : HasDerivAt (fun t : ℝ => Z + t * w - tilt * (X + t * v - shear (η + t * u)))
        (w - tilt * (v - deriv shear η * u)) 0 := by
      have hw : HasDerivAt (fun t : ℝ => Z + t * w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add Z
      exact hw.sub (h2.const_mul tilt)
    have h := ((hasDerivAt_radial h1 h2 h3).const_add (middleRadius, (0 : ℝ), (0 : ℝ))).deriv
    simp only [zero_mul, add_zero] at h
    simp only [lineDeriv]
    rw [← h]
    congr 1
  simp only [key]
  have hn : (0 : ℝ) < 1 + a ^ 2 + b ^ 2 := by positivity
  have hρ : 0 < heightRadius η / (1 + a ^ 2 + b ^ 2) := div_pos (exp_pos _) hn
  generalize heightRadius η / (1 + a ^ 2 + b ^ 2) = ρ at hρ
  generalize deriv shear η = s
  refine lt_of_lt_of_eq (show (0 : ℝ) < ρ ^ 3 * (1 + a ^ 2 + b ^ 2) / 2 by positivity) ?_
  simp only [det3, planeSpace, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  field_simp
  ring

/-- **The screen in the three-sphere.** -/
def screenChart : ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier :=
  near ∘ drawingSpace ∘ unscreen

theorem isSpaceChart_screenChart :
    IsSpaceChart (BordismB.sphere 2).orientation screenChart univ where
  isOpen := isOpen_univ
  contMDiffOn :=
    (isLocalDiffeomorph_near.contMDiff.comp
      (contDiff_drawingSpace.comp contDiff_unscreen).contMDiff).contMDiffOn
  injOn := (injective_near.comp (drawingSpace_injective.comp unscreen_injective)).injOn
  preservesAt p _ := by
    refine (preservesAt_near _).comp ((preservesAt_space_of_det3_pos
        (det3_fderiv_drawingSpace _)).comp (preservesAt_space_of_det3_pos (det3_fderiv_unscreen p))
      ((contDiff_drawingSpace.differentiable (by simp)) _).mdifferentiableAt
      ((contDiff_unscreen.differentiable (by simp)) p).mdifferentiableAt)
      (isLocalDiffeomorph_near.contMDiff.mdifferentiableAt (by simp))
      (((contDiff_drawingSpace.comp contDiff_unscreen).differentiable (by simp)) p).mdifferentiableAt

end DefectTQFT.FRS.SphereSketch

end
