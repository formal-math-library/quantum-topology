/-
Discs of the punctured plane that keep the lines of the collar of the origin.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedQuadDiscs
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CollarDepthLines

/-!
# Discs along the lines of the collar

A disc of the punctured plane keeps the lines of the collar of the origin when it takes the point
`(x, y)` to the ray of the collar line `y`; it is then given by its depth `A (x, y)`, which
increases in `x`.  Such depths form a convex set.  With the depth of a pushed punctured surface
below both they give discs apart from the surface and from each other, continuously; bounded by
`2` they leave room for the marked plane.

* `FactorizationHomology.Bridge.westPoint`: the point of a depth on the ray of a line.
* `FactorizationHomology.Bridge.OnWest`, `westDisc`: the discs along the lines.
* `FactorizationHomology.Bridge.westOrdered`, `westFamily`: the parameters and their families.
* `FactorizationHomology.Bridge.westLayers`, `westQuad`: bounded parameters and their morphisms.
-/

universe u

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap

/-! ### The rays of the lines -/

/-- The direction of the collar line at a height. -/
def westDir (y : ℝ) : ℂ :=
  ⟨-1, Real.arctan y⟩

theorem westDir_ne_zero (y : ℝ) : westDir y ≠ 0 := fun h => by
  simpa [westDir] using congrArg Complex.re h

/-- The depth of the point `x = 0` of a collar line. -/
def westShift (y : ℝ) : ℝ :=
  y ^ 2 - Real.log ‖westDir y‖

theorem contDiff_westShift : ContDiff ℝ ∞ westShift := by
  have hv : ContDiff ℝ ∞ westDir := by
    have e : westDir = fun y => ((-1 : ℝ) : ℂ) + (Real.arctan y : ℂ) * Complex.I :=
      funext fun y => Complex.ext (by simp [westDir]) (by simp [westDir])
    rw [e]
    exact contDiff_const.add ((Complex.ofRealCLM.contDiff.comp Real.contDiff_arctan).mul
      contDiff_const)
  exact (contDiff_id.pow 2).sub ((hv.norm ℝ westDir_ne_zero).log
    fun y => norm_ne_zero_iff.2 (westDir_ne_zero y))

/-- The point at a depth on the ray of a collar line. -/
def westPoint (a y : ℝ) : ℂ :=
  Real.exp (-(a + Real.log ‖westDir y‖)) • westDir y

theorem westPoint_ne_zero (a y : ℝ) : westPoint a y ≠ 0 :=
  smul_ne_zero (Real.exp_ne_zero _) (westDir_ne_zero y)

theorem log_norm_westPoint (a y : ℝ) : Real.log ‖westPoint a y‖ = -a := by
  rw [westPoint, norm_smul, Real.norm_eq_abs, Real.abs_exp,
    Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.2 (westDir_ne_zero y)), Real.log_exp]
  ring

theorem westPoint_inj {a b y y' : ℝ} (h : westPoint a y = westPoint b y') : a = b ∧ y = y' := by
  have hd : a = b := neg_inj.1 ((log_norm_westPoint a y).symm.trans
    ((congrArg (fun v : ℂ => Real.log ‖v‖) h).trans (log_norm_westPoint b y')))
  refine ⟨hd, Real.arctan_injective ?_⟩
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [westPoint, westDir, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im] at hre him
  refine mul_left_cancel₀ (Real.exp_ne_zero (-(a + Real.log ‖westDir y‖))) ?_
  simp only [westDir]
  linear_combination him + Real.arctan y' * hre

theorem smul_westPoint {k : ℝ} (hk : 0 < k) (a y : ℝ) :
    k • westPoint a y = westPoint (a - Real.log k) y := by
  rw [westPoint, westPoint, smul_smul,
    show -(a - Real.log k + Real.log ‖westDir y‖) =
      Real.log k + -(a + Real.log ‖westDir y‖) by ring,
    Real.exp_add, Real.exp_log hk]

theorem RadialDepth.map_westPoint (d : RadialDepth) (a y : ℝ) :
    d.map (westPoint a y) = westPoint (d.depth (westPoint a y)) y := by
  rw [RadialDepth.map, RadialDepth.factor, smul_westPoint (Real.exp_pos _), Real.log_exp,
    log_norm_westPoint]
  congr 1
  ring

theorem radialScale_westPoint (r : IncreasingMap) (a y : ℝ) :
    radialScale r (westPoint a y) = westPoint (r a) y := by
  rw [radialScale, log_norm_westPoint, neg_neg, smul_westPoint (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

theorem RadialDepth.exists_westPoint_of_map (d : RadialDepth) {z : ℂ} {a y : ℝ}
    (h : d.map z = westPoint a y) : ∃ b, z = westPoint b y :=
  ⟨a - Real.log (d.factor z)⁻¹, by
    rw [← smul_westPoint (inv_pos.2 (d.factor_pos z)), ← h, RadialDepth.map,
      inv_smul_smul₀ (d.factor_pos z).ne']⟩

theorem ofRadial_westPoint (β : IncreasingMap) (hβ : β.FixesNonpos) (a y : ℝ) :
    (RadialDepth.ofRadial β hβ).depth (westPoint a y) = β a :=
  congrArg β (by rw [log_norm_westPoint, neg_neg])

/-- The point of the plane with a given coordinate. -/
def westArg (z : ℂ) : Surface.plane.{u} false :=
  ModelDisk.ofPlane (planeCoords z)

theorem toPlane_westArg (z : ℂ) : ModelDisk.toPlane (westArg.{u} z) = planeCoords z :=
  ModelDisk.toPlane_ofPlane _

theorem westArg_coord (p : Surface.plane.{u} false) :
    westArg (planeCoords.symm (ModelDisk.toPlane p)) = p :=
  (congrArg ModelDisk.ofPlane (planeCoords.apply_symm_apply _)).trans (ModelDisk.ofPlane_toPlane _)

theorem puncturedCoord_collar_at (z : ℂ) :
    puncturedCoord (Hom.toContinuousMap punctureCollar (westArg.{u} z)) =
      westPoint (z.re + westShift z.im) z.im := by
  rw [puncturedCoord_punctureCollar, toPlane_westArg]
  have e0 : planeCoords z 0 = z.re := by simp [planeCoords]
  have e1 : planeCoords z 1 = z.im := by simp [planeCoords]
  rw [e0, e1, westPoint, westShift]
  congr 2
  ring

theorem collarDepth_westPoint (β : IncreasingMap) (hβ : β.FixesNonpos) (a y : ℝ) :
    (collarDepth.{u} β hβ).depth (westPoint a y) = β (a - westShift y) + westShift y := by
  have h := puncturedCoord_collar_at.{u} ⟨a - westShift y, y⟩
  simp only [sub_add_cancel] at h
  rw [← h, collarDepth_punctureCollar, toPlane_westArg]
  simp [planeCoords, westShift, westDir]
  ring

theorem collarDepth_comp (β β' : IncreasingMap) (hβ : β.FixesNonpos) (hβ' : β'.FixesNonpos)
    {z : ℂ} (hz : z ≠ 0) :
    ((collarDepth.{u} β hβ).comp (collarDepth.{u} β' hβ')).depth z =
      (collarDepth.{u} (β.comp β') (hβ.comp hβ')).depth z := by
  have h : ((collarDepth.{u} β hβ).comp (collarDepth.{u} β' hβ')).hom.{u} =
      (collarDepth.{u} (β.comp β') (hβ.comp hβ')).hom := by
    rw [RadialDepth.hom_comp, hom_collarDepth, hom_collarDepth, hom_collarDepth, collarPush,
      collarPush, collarPush, Surface.push_comp]
  have e := congrArg (fun f => Real.log ‖puncturedCoord (Hom.toContinuousMap f
    (puncturedPoint.{u} z hz))‖) h
  simp only [RadialDepth.puncturedCoord_hom, puncturedCoord_puncturedPoint,
    RadialDepth.norm_map _ hz, Real.log_exp, neg_inj] at e
  exact e

/-! ### Depths of discs along the lines -/

/-- A smooth depth on the lines which increases along each of them. -/
def IsWestHeight (A : ℂ → ℝ) : Prop :=
  ContDiff ℝ ∞ A ∧ ∀ z, 0 < fderiv ℝ A z 1

theorem isWestHeight_line (N : IncreasingMap) :
    IsWestHeight fun z => N z.re + westShift z.im := by
  refine ⟨(N.contDiff.comp Complex.reCLM.contDiff).add
    (contDiff_westShift.comp Complex.imCLM.contDiff), fun z => ?_⟩
  have h : HasFDerivAt (fun z : ℂ => N z.re + westShift z.im)
      (deriv N z.re • Complex.reCLM + deriv westShift z.im • Complex.imCLM) z :=
    ((N.hasDerivAt z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt).add
      (((contDiff_westShift.differentiable (by simp)) z.im).hasDerivAt.comp_hasFDerivAt z
        Complex.imCLM.hasFDerivAt)
  rw [h.fderiv]
  simpa using N.deriv_pos z.re

theorem IsWestHeight.postcomp {A : ℂ → ℝ} (hA : IsWestHeight A) (r : IncreasingMap) :
    IsWestHeight fun z => r (A z) := by
  refine ⟨r.contDiff.comp hA.1, fun z => ?_⟩
  have h : HasFDerivAt (fun w => r (A w)) (deriv r (A z) • fderiv ℝ A z) z :=
    (r.hasDerivAt (A z)).comp_hasFDerivAt z (hA.1.differentiable (by simp) z).hasFDerivAt
  rw [h.fderiv]
  simpa using mul_pos (r.deriv_pos (A z)) (hA.2 z)

theorem IsWestHeight.combo {A B : ℂ → ℝ} (hA : IsWestHeight A) (hB : IsWestHeight B) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : IsWestHeight fun z => a * A z + b * B z := by
  refine ⟨(contDiff_const.mul hA.1).add (contDiff_const.mul hB.1), fun z => ?_⟩
  rw [(((hA.1.differentiable (by simp) z).hasFDerivAt.const_mul a).fun_add
    ((hB.1.differentiable (by simp) z).hasFDerivAt.const_mul b)).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with e | e
  · obtain rfl : b = 1 := by linarith
    simpa [← e] using hB.2 z
  · exact add_pos_of_pos_of_nonneg (mul_pos e (hA.2 z)) (mul_nonneg hb (hB.2 z).le)

theorem IsWestHeight.mix {A B : ℂ → ℝ} (hA : IsWestHeight A) (hB : IsWestHeight B) (t : I) :
    IsWestHeight fun z => (1 - (t : ℝ)) * A z + (t : ℝ) * B z :=
  hA.combo hB (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)

theorem IsWestHeight.postcomp_line {A : ℂ → ℝ} (hA : IsWestHeight A) (r : IncreasingMap) :
    IsWestHeight fun z => r (A z - westShift z.im) + westShift z.im := by
  have hc : ContDiff ℝ ∞ fun z : ℂ => westShift z.im :=
    contDiff_westShift.comp Complex.imCLM.contDiff
  refine ⟨(r.contDiff.comp (hA.1.sub hc)).add hc, fun z => ?_⟩
  have hw := ((contDiff_westShift.differentiable (by simp)) z.im).hasDerivAt.comp_hasFDerivAt z
    Complex.imCLM.hasFDerivAt
  have h := ((r.hasDerivAt (A z - westShift z.im)).comp_hasFDerivAt z
    ((hA.1.differentiable (by simp) z).hasFDerivAt.fun_sub hw)).fun_add hw
  rw [show fderiv ℝ (fun z => r (A z - westShift z.im) + westShift z.im) z = _ from h.fderiv]
  simpa using mul_pos (r.deriv_pos (A z - westShift z.im)) (hA.2 z)

theorem IsWestHeight.strictMono {A : ℂ → ℝ} (hA : IsWestHeight A) (y : ℝ) :
    StrictMono fun x : ℝ => A ⟨x, y⟩ := by
  have h : ∀ x : ℝ, HasDerivAt (fun t : ℝ => A (⟨t, y⟩ : ℂ)) (fderiv ℝ A ⟨x, y⟩ 1) x := fun x => by
    have hl : HasDerivAt (fun t : ℝ => (⟨t, y⟩ : ℂ)) 1 x := by
      have e : (fun t : ℝ => (⟨t, y⟩ : ℂ)) = fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I :=
        funext fun t => (Complex.mk_eq_add_mul_I t y)
      rw [e]
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
    exact (hA.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x hl
  exact strictMono_of_deriv_pos fun x => (h x).deriv.symm ▸ hA.2 _

/-- The map of the plane that gives the collar point of a depth. -/
def westShear (A : ℂ → ℝ) (z : ℂ) : ℂ :=
  ((A z - westShift z.im : ℝ) : ℂ) + (z.im : ℂ) * Complex.I

theorem isPlaneEmbedding_westShear {A : ℂ → ℝ} (hA : IsWestHeight A) :
    IsPlaneEmbedding (westShear A) where
  contDiff := (Complex.ofRealCLM.contDiff.comp
    (hA.1.sub (contDiff_westShift.comp Complex.imCLM.contDiff))).add
      ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const)
  injective z w h := by
    obtain ⟨x, y⟩ := z
    obtain ⟨x', y'⟩ := w
    have him : y = y' := by simpa [westShear] using congrArg Complex.im h
    subst him
    have hre : A ⟨x, y⟩ = A ⟨x', y⟩ := by simpa [westShear] using congrArg Complex.re h
    rw [(hA.strictMono y).injective hre]
  det_pos z := by
    have hw := ((contDiff_westShift.differentiable (by simp)) z.im).hasDerivAt.comp_hasFDerivAt z
      Complex.imCLM.hasFDerivAt
    have hF := Complex.ofRealCLM.hasFDerivAt.comp z
      ((hA.1.differentiable (by simp) z).hasFDerivAt.sub hw)
    have h := hF.fun_add
      ((Complex.ofRealCLM.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt).mul_const Complex.I)
    rw [show fderiv ℝ (westShear A) z = _ from h.fderiv,
      ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simpa [LinearMap.toMatrix_apply] using hA.2 z

/-- A disc keeps the lines and has a given depth on them. -/
def OnWest (g : Surface.plane.{u} false ⟶ puncturedPlane) (A : ℂ → ℝ) : Prop :=
  ∀ z : ℂ, puncturedCoord (Hom.toContinuousMap g (westArg z)) =
    westPoint (A z) z.im

/-- The disc along the lines with a given depth. -/
def westDisc (A : ℂ → ℝ) (hA : IsWestHeight A) : Surface.plane.{u} false ⟶ puncturedPlane :=
  complexPlaneHom (westShear A) (isPlaneEmbedding_westShear hA) ≫ punctureCollar

theorem onWest_westDisc {A : ℂ → ℝ} (hA : IsWestHeight A) : OnWest (westDisc.{u} A hA) A := by
  intro z
  have e : Hom.toContinuousMap (complexPlaneHom.{u} (westShear A) (isPlaneEmbedding_westShear hA))
      (westArg z) = westArg (westShear A z) := by
    have h := congrArg planeCoords
      (congrFun (planeComplexMap_complexPlaneHom.{u} _ (isPlaneEmbedding_westShear hA)) z)
    rw [planeComplexMap, LinearIsometryEquiv.apply_symm_apply] at h
    exact (ModelDisk.ofPlane_toPlane _).symm.trans (congrArg ModelDisk.ofPlane h)
  rw [westDisc, Hom.toContinuousMap_comp, ContinuousMap.comp_apply, e, puncturedCoord_collar_at]
  simp [westShear]

theorem OnWest.apply {g : Surface.plane.{u} false ⟶ puncturedPlane} {A : ℂ → ℝ} (h : OnWest g A)
    (p : Surface.plane.{u} false) :
    puncturedCoord (Hom.toContinuousMap g p) =
      westPoint (A (planeCoords.symm (ModelDisk.toPlane p)))
        (planeCoords.symm (ModelDisk.toPlane p)).im :=
  (congrArg (fun q => puncturedCoord (Hom.toContinuousMap g q)) (westArg_coord p).symm).trans (h _)

theorem OnWest.eq {g g' : Surface.plane.{u} false ⟶ puncturedPlane} {A : ℂ → ℝ}
    (h : OnWest g A) (h' : OnWest g' A) : g = g' :=
  punctured_hom_ext fun p => (h.apply p).trans (h'.apply p).symm

theorem OnWest.congr {g : Surface.plane.{u} false ⟶ puncturedPlane} {A B : ℂ → ℝ}
    (h : OnWest g A) (hAB : ∀ z, A z = B z) : OnWest g B := fun z => hAB z ▸ h z

theorem onWest_collar (N : IncreasingMap) :
    OnWest (planeProd.{u} N IncreasingMap.id ≫ punctureCollar)
      (fun z => N z.re + westShift z.im) := by
  intro z
  have e : Hom.toContinuousMap (planeProd.{u} N IncreasingMap.id)
      (westArg z) = westArg ⟨N z.re, z.im⟩ := by
    refine (ModelDisk.ofPlane_toPlane _).symm.trans (congrArg ModelDisk.ofPlane
      ((toPlane_forget_map_planeProd N IncreasingMap.id _).trans ?_))
    rw [toPlane_westArg]
    ext i
    fin_cases i <;> simp [PlaneMap.prod, planeCoords]
  rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply, e, puncturedCoord_collar_at]

theorem onWest_westAttach : OnWest westAttach.{u} (fun z => beyond z.re + westShift z.im) :=
  onWest_collar beyond

theorem onWest_attach (N : IncreasingMap) :
    OnWest (planeProd.{u} N IncreasingMap.id ≫ westAttach)
      (fun z => beyond (N z.re) + westShift z.im) := by
  have e : planeProd.{u} N IncreasingMap.id ≫ westAttach =
      planeProd (N.comp beyond) IncreasingMap.id ≫ punctureCollar :=
    (Category.assoc _ _ _).symm
  rw [e]
  exact onWest_collar (N.comp beyond)

theorem OnWest.radial {g : Surface.plane.{u} false ⟶ puncturedPlane} {A : ℂ → ℝ}
    (h : OnWest g A) (r : IncreasingMap) :
    OnWest (g ≫ radialPunctured r) (fun z => r (A z)) := fun z => by
  rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply, puncturedCoord_radialPunctured, h z,
    radialScale_westPoint]

theorem OnWest.depthHom {g : Surface.plane.{u} false ⟶ puncturedPlane} {A : ℂ → ℝ}
    (h : OnWest g A) (d : RadialDepth) :
    OnWest (g ≫ d.hom) (fun z => d.depth (westPoint (A z) z.im)) := fun z => by
  rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply, RadialDepth.puncturedCoord_hom, h z,
    RadialDepth.map_westPoint]

/-! ### The parameters -/

/-- A depth of a pushed punctured surface and the depths of two discs along the lines, in
order. -/
def westOrdered : Set (C(({0}ᶜ : Set ℂ), ℝ) × (C(ℂ, ℝ) × C(ℂ, ℝ))) :=
  {p | ∃ D : RadialDepth, (∀ z : ({0}ᶜ : Set ℂ), D.depth z = p.1 z) ∧
    (IsWestHeight p.2.1 ∧ IsWestHeight p.2.2) ∧
      (∀ a z, D.depth (westPoint a z.im) < p.2.1 z) ∧
        ∀ z z', z.im = z'.im → p.2.1 z < p.2.2 z'}

/-- The parameters less than `2`. -/
def westLayers : Set (C(({0}ᶜ : Set ℂ), ℝ) × (C(ℂ, ℝ) × C(ℂ, ℝ))) :=
  {p | p ∈ westOrdered ∧ (∀ z, p.1 z < 2) ∧ ∀ z, p.2.2 z < 2}

theorem add_lt_add_combo {a b x x' y y' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h : x < y) (h' : x' < y') : a * x + b * x' < a * y + b * y' := by
  rcases ha.eq_or_lt with e | e
  · obtain rfl : b = 1 := by linarith
    simpa [← e] using h'
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h e)
      (mul_le_mul_of_nonneg_left h'.le hb)

theorem convex_westOrdered : Convex ℝ westOrdered := by
  rintro p ⟨D, hD, hh, hDA, hAB⟩ q ⟨D', hD', hh', hDA', hAB'⟩ a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  refine ⟨RadialDepth.mix ⟨b, hb, by linarith⟩ D D', fun z => ?_,
    ⟨hh.1.combo hh'.1 ha hb hab, hh.2.combo hh'.2 ha hb hab⟩, fun x z => ?_, fun z z' e => ?_⟩
  · rw [RadialDepth.mix_depth, hD z, hD' z]
    rfl
  · exact add_lt_add_combo ha hb hab (hDA x z) (hDA' x z)
  · exact add_lt_add_combo ha hb hab (hAB z z' e) (hAB' z z' e)

theorem convex_westLayers : Convex ℝ westLayers := by
  rintro p ⟨hp, hp2, hB⟩ q ⟨hq, hq2, hB'⟩ a b ha hb hab
  refine ⟨convex_westOrdered hp hq ha hb hab, fun z => ?_, fun z => ?_⟩
  · exact (add_lt_add_combo ha hb hab (hp2 z) (hq2 z)).trans_eq (by rw [← add_mul, hab, one_mul])
  · exact (add_lt_add_combo ha hb hab (hB z) (hB' z)).trans_eq (by rw [← add_mul, hab, one_mul])

/-- The depth of the pushed punctured surface. -/
def westDepth (p : westOrdered) : RadialDepth :=
  p.2.choose

theorem westDepth_depth (p : westOrdered) {z : ℂ} (hz : z ≠ 0) :
    (westDepth p).depth z = p.1.1 ⟨z, hz⟩ :=
  p.2.choose_spec.1 ⟨z, hz⟩

theorem isWestHeight_first (p : westOrdered) : IsWestHeight p.1.2.1 :=
  p.2.choose_spec.2.1.1

theorem isWestHeight_second (p : westOrdered) : IsWestHeight p.1.2.2 :=
  p.2.choose_spec.2.1.2

theorem continuousOn_westDepth :
    ContinuousOn (fun q : westOrdered × ℂ => (westDepth q.1).depth q.2) (univ ×ˢ {0}ᶜ) := by
  have : LocallyCompactSpace ({0}ᶜ : Set ℂ) := isOpen_compl_singleton.locallyCompactSpace
  rw [continuousOn_iff_continuous_domRestrict]
  have hv : Continuous fun q : ↥((univ : Set westOrdered) ×ˢ ({0}ᶜ : Set ℂ)) =>
      (q.1.1.1.1, (⟨q.1.2, q.2.2⟩ : ({0}ᶜ : Set ℂ))) :=
    ((continuous_fst.comp continuous_subtype_val).comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  exact ((continuous_eval (F := C(({0}ᶜ : Set ℂ), ℝ))).comp hv).congr fun q =>
    (westDepth_depth q.1.1 q.2.2).symm

theorem continuous_westDisc {T : Type*} [TopologicalSpace T] (F : T → C(ℂ, ℝ))
    (hFc : Continuous F) (hF : ∀ t, IsWestHeight (F t)) :
    Continuous fun t => westDisc.{u} (F t) (hF t) := by
  refine (Surface.continuous_comp false _ _ _).comp
    ((continuous_complexPlaneHom (fun t => westShear (F t))
      (fun t => isPlaneEmbedding_westShear (hF t)) ?_).prodMk continuous_const)
  exact (Complex.continuous_ofReal.comp ((continuous_eval.comp
    ((hFc.comp continuous_fst).prodMk continuous_snd)).sub
      (contDiff_westShift.continuous.comp (Complex.continuous_im.comp continuous_snd)))).add
    ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp continuous_snd)).mul
      continuous_const)

/-- A family of parameters given by a family of depths. -/
def westFamily (D : I → RadialDepth)
    (hD : ContinuousOn (fun q : I × ℂ => (D q.1).depth q.2) (univ ×ˢ {0}ᶜ))
    (A B : I → ℂ → ℝ) (hAc : Continuous fun q : I × ℂ => A q.1 q.2)
    (hBc : Continuous fun q : I × ℂ => B q.1 q.2)
    (hA : ∀ t, IsWestHeight (A t)) (hB : ∀ t, IsWestHeight (B t))
    (hDA : ∀ t a z, (D t).depth (westPoint a z.im) < A t z)
    (hAB : ∀ t z z', z.im = z'.im → A t z < B t z') : C(I, westOrdered) where
  toFun t := ⟨(⟨fun z => (D t).depth z, continuous_iff_continuousAt.2 fun z =>
      ((D t).contDiffAt z.1 z.2).continuousAt.comp continuous_subtype_val.continuousAt⟩,
      (⟨A t, (hA t).1.continuous⟩, ⟨B t, (hB t).1.continuous⟩)),
    D t, fun _ => rfl, ⟨hA t, hB t⟩, hDA t, hAB t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) _
    · exact ContinuousMap.continuous_of_continuous_uncurry _ (hD.comp_continuous
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
          fun q => ⟨mem_univ _, q.2.2⟩)
    · exact ContinuousMap.continuous_of_continuous_uncurry _ hAc
    · exact ContinuousMap.continuous_of_continuous_uncurry _ hBc

theorem westOrdered_ext {p q : westOrdered} (hd : ∀ z, p.1.1 z = q.1.1 z)
    (ha : ∀ z, p.1.2.1 z = q.1.2.1 z) (hb : ∀ z, p.1.2.2 z = q.1.2.2 z) : p = q :=
  Subtype.ext (Prod.ext (ContinuousMap.ext hd)
    (Prod.ext (ContinuousMap.ext ha) (ContinuousMap.ext hb)))

theorem OnWest.outSeparated {g : Surface.plane.{u} false ⟶ puncturedPlane} {A : ℂ → ℝ}
    (hg : OnWest g A) {d : RadialDepth} (h : ∀ a z, d.depth (westPoint a z.im) < A z) :
    OutSeparated d g := by
  intro z hz x e
  rw [hg.apply x] at e
  obtain ⟨b, rfl⟩ := d.exists_westPoint_of_map e
  exact (h b _).ne (westPoint_inj ((d.map_westPoint _ _).symm.trans e)).1

theorem OnWest.discsApart {ga gb : Surface.plane.{u} false ⟶ puncturedPlane} {A B : ℂ → ℝ}
    (ha : OnWest ga A) (hb : OnWest gb B) (h : ∀ z z', z.im = z'.im → A z < B z') :
    DiscsApart ga gb := fun x y e => by
  have he := (ha.apply x).symm.trans ((congrArg puncturedCoord e).trans (hb.apply y))
  exact (h _ _ (westPoint_inj he).2).ne (westPoint_inj he).1

theorem outSeparated_west (p : westOrdered) {d : RadialDepth}
    {ga gb : Surface.plane.{u} false ⟶ puncturedPlane}
    (hd : ∀ z (hz : z ≠ 0), d.depth z = p.1.1 ⟨z, hz⟩) (ha : OnWest ga p.1.2.1)
    (hb : OnWest gb p.1.2.2) : OutSeparated d ga ∧ OutSeparated d gb ∧ DiscsApart ga gb := by
  obtain ⟨D, hD, -, hDA, hAB⟩ := p.2
  have hlt : ∀ a z, d.depth (westPoint a z.im) < p.1.2.1 z := fun a z => by
    rw [hd _ (westPoint_ne_zero _ _), ← hD ⟨_, westPoint_ne_zero _ _⟩]
    exact hDA a z
  exact ⟨ha.outSeparated hlt, hb.outSeparated fun a z => (hlt a z).trans (hAB z z rfl),
    ha.discsApart hb hAB⟩

theorem quadSeparated_west (p : westLayers) {d : RadialDepth}
    {ga gb : Surface.plane.{u} false ⟶ puncturedPlane}
    (hd : ∀ z (hz : z ≠ 0), d.depth z = p.1.1 ⟨z, hz⟩) (ha : OnWest ga p.1.2.1)
    (hb : OnWest gb p.1.2.2) :
    QuadSeparated d ga gb (planeRadial innerRadial extendsToOrigin_innerRadial) := by
  obtain ⟨hp, hD2, hB⟩ := p.2
  obtain ⟨h₁, h₂, h₃⟩ := outSeparated_west ⟨p.1, hp⟩ hd ha hb
  obtain ⟨D, -, -, -, hAB⟩ := hp
  have hA : ∀ z, p.1.2.1 z < 2 := fun z => (hAB z z rfl).trans (hB z)
  have hinner : ∀ v : ℂ, ∀ a y : ℝ, a < 2 → radialScale innerRadial v ≠ westPoint a y := by
    intro v a y ha h
    rcases eq_or_ne v 0 with rfl | hv
    · exact westPoint_ne_zero a y (h.symm.trans (radialScale_zero _))
    · have e := (depth_radialScale innerRadial hv).symm.trans
        (congrArg (fun x : ℂ => -Real.log ‖x‖) h)
      rw [log_norm_westPoint, neg_neg] at e
      linarith [three_lt_innerRadial (-Real.log ‖v‖)]
  refine ⟨h₁, h₂, h₃, ?_, ?_, fun z hz v e => ?_⟩
  · intro v x e
    rw [planeComplexMap_planeRadial, ha.apply x] at e
    exact hinner v _ _ (hA _) e
  · intro v x e
    rw [planeComplexMap_planeRadial, hb.apply x] at e
    exact hinner v _ _ (hB _) e
  · rw [planeComplexMap_planeRadial] at e
    rcases eq_or_ne v 0 with rfl | hv
    · exact d.map_ne_zero hz (e.trans (radialScale_zero _))
    · have h := (congrArg (fun x : ℂ => -Real.log ‖x‖) e).trans (depth_radialScale innerRadial hv)
      rw [d.norm_map hz, Real.log_exp, neg_neg, hd z hz] at h
      linarith [hD2 ⟨z, hz⟩, three_lt_innerRadial (-Real.log ‖v‖)]

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-- The punctured surface, two discs along the lines and the marked plane. -/
def westQuad (p : westLayers) :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedOne (ofChart e) :=
  muQuad hr (westDepth ⟨p.1, p.2.1⟩) (westDisc p.1.2.1 (isWestHeight_first ⟨p.1, p.2.1⟩))
    (westDisc p.1.2.2 (isWestHeight_second ⟨p.1, p.2.1⟩))
    (planeRadial innerRadial extendsToOrigin_innerRadial)
    (toContinuousMap_planeRadial_zero _)
    (quadSeparated_west p (fun _ hz => westDepth_depth ⟨p.1, p.2.1⟩ hz) (onWest_westDisc _)
      (onWest_westDisc _))

theorem muQuad_eq_westQuad (p : westLayers) {d : RadialDepth}
    {ga gb : Surface.plane.{u} false ⟶ puncturedPlane}
    (hd : ∀ z (hz : z ≠ 0), d.depth z = p.1.1 ⟨z, hz⟩) (ha : OnWest ga p.1.2.1)
    (hb : OnWest gb p.1.2.2) (hf0 h) :
    muQuad hr d ga gb (planeRadial innerRadial extendsToOrigin_innerRadial) hf0 h =
      westQuad hr p :=
  muQuad_congr hr (fun z hz => (hd z hz).trans (westDepth_depth ⟨p.1, p.2.1⟩ hz).symm)
    (ha.eq (onWest_westDisc _)) (hb.eq (onWest_westDisc _)) rfl _ _ _ _

theorem continuous_westQuad : Continuous (westQuad hr) := by
  refine continuous_muQuad hr _ ?_ _ _
    (continuous_westDisc (fun p : westLayers => p.1.2.1)
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)) _)
    (continuous_westDisc (fun p : westLayers => p.1.2.2)
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)) _)
    _ continuous_const _ _
  exact continuousOn_westDepth.comp (((continuous_subtype_val.subtype_mk _).comp
    continuous_fst).prodMk continuous_snd).continuousOn fun _ hq => ⟨mem_univ _, hq.2⟩

end FactorizationHomology.Bridge

end
