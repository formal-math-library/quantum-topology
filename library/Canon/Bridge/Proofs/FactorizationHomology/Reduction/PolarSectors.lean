/-
Planes embedded in polar coordinates in the plane without its origin.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.PlaneHoms
import Canon.Lemmas.FactorizationHomology.PunctureLift

/-!
# Sectors of the plane without its origin

An increasing radial map, a twist and an increasing angle whose values differ by less than a whole
turn give an embedding of the plane in the plane without its origin: the exponential of
`(radial x + twist y, angle y)`. These data form a convex set, so the embeddings given by two of
them are joined by a straight isotopy, to which every isotopy through such data is homotopic.

* `FactorizationHomology.Bridge.puncturedPlane`, `puncturedCoord`, `direction`: the plane without
  its origin, its coordinate and the direction of a point.
* `FactorizationHomology.Bridge.SectorData`, `SectorData.hom`: the data and their embeddings.
* `FactorizationHomology.Bridge.SectorData.straight`: the straight
  isotopy.
* `FactorizationHomology.Bridge.rotatePunctured`: the rotations.
-/

universe u

open CategoryTheory Set Topology
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open IncreasingMap FactorizationHomology.Surface

/-- A morphism of the plane given by a map of `ℂ`. -/
def complexPlaneHom (g : ℂ → ℂ) (hg : IsPlaneEmbedding g) :
    Surface.plane.{u} false ⟶ Surface.plane.{u} false :=
  planeHom (planeCoords ∘ g ∘ planeCoords.symm)
    (planeCoords.contDiff.comp (hg.contDiff.comp planeCoords.symm.contDiff))
    (planeCoords.injective.comp (hg.injective.comp planeCoords.symm.injective)) fun p => by
      rw [det_fderiv_conj p hg.differentiable]
      exact hg.det_pos _

theorem planeComplexMap_complexPlaneHom (g : ℂ → ℂ) (hg : IsPlaneEmbedding g) :
    planeComplexMap (complexPlaneHom.{u} g hg) = g := by
  rw [complexPlaneHom, planeComplexMap_planeHom]
  funext z
  simp

theorem continuous_complexPlaneHom {T : Type*} [TopologicalSpace T] (g : T → ℂ → ℂ)
    (hg : ∀ t, IsPlaneEmbedding (g t)) (hc : Continuous fun q : T × ℂ => g q.1 q.2) :
    Continuous fun t => complexPlaneHom.{u} (g t) (hg t) :=
  continuous_planeHom _ _ _ _ (planeCoords.continuous.comp
    (hc.comp (continuous_fst.prodMk (planeCoords.symm.continuous.comp continuous_snd))))

/-! ### The plane without its origin -/

/-- The plane without its origin. -/
def puncturedPlane : Surface.{u} false :=
  (Surface.plane.{u} false).restrict
    ⟨{x | ModelDisk.toPlane x ≠ 0}, isOpen_ne.preimage ModelDisk.continuous_toPlane⟩

/-- The inclusion in the plane. -/
def puncturedIncl : puncturedPlane.{u} ⟶ Surface.plane.{u} false :=
  (Surface.plane.{u} false).ofRestrict _

/-- The coordinate of a point of the plane without its origin. -/
def puncturedCoord (x : puncturedPlane.{u}) : ℂ :=
  planeCoords.symm (ModelDisk.toPlane (Hom.toContinuousMap puncturedIncl x))

theorem continuous_puncturedCoord : Continuous puncturedCoord.{u} :=
  planeCoords.symm.continuous.comp
    (ModelDisk.continuous_toPlane.comp (Hom.toContinuousMap puncturedIncl).continuous)

theorem toPlane_puncturedIncl_ne_zero (x : puncturedPlane.{u}) :
    ModelDisk.toPlane (Hom.toContinuousMap puncturedIncl x) ≠ 0 :=
  x.2

theorem puncturedCoord_ne_zero (x : puncturedPlane.{u}) : puncturedCoord x ≠ 0 := fun h =>
  toPlane_puncturedIncl_ne_zero x (planeCoords.symm.map_eq_zero_iff.1 h)

theorem puncturedCoord_injective : Function.Injective puncturedCoord.{u} := fun _ _ h =>
  Hom.injective puncturedIncl ((ModelDisk.ofPlane_toPlane _).symm.trans
    ((congrArg ModelDisk.ofPlane (planeCoords.symm.injective h)).trans (ModelDisk.ofPlane_toPlane _)))

theorem range_puncturedIncl :
    range (Hom.toContinuousMap puncturedIncl.{u}) = {ModelDisk.ofPlane 0}ᶜ := by
  ext x
  refine ⟨?_, fun h => ⟨⟨x, fun h0 => h ?_⟩, rfl⟩⟩
  · rintro ⟨y, rfl⟩ h
    exact toPlane_puncturedIncl_ne_zero y
      ((congrArg ModelDisk.toPlane h).trans (ModelDisk.toPlane_ofPlane 0))
  · exact (ModelDisk.ofPlane_toPlane x).symm.trans (congrArg ModelDisk.ofPlane h0)

/-- The direction of a point: the argument of its coordinate. -/
def direction : C(puncturedPlane.{u}, Real.Angle) where
  toFun x := (puncturedCoord x).arg
  continuous_toFun := continuous_iff_continuousAt.2 fun x =>
    (Complex.continuousAt_arg_coe_angle (puncturedCoord_ne_zero x)).comp
      continuous_puncturedCoord.continuousAt

/-- The lift to the plane without its origin of an embedding which misses the origin. -/
def liftPunctured {D : Surface.{u} false} (f : D ⟶ Surface.plane.{u} false)
    (hf : ∀ x, Hom.toContinuousMap f x ≠ ModelDisk.ofPlane 0) : D ⟶ puncturedPlane :=
  (exists_comp_eq_of_range_subset puncturedIncl f (by
    rw [range_puncturedIncl]
    rintro _ ⟨x, rfl⟩
    exact hf x)).choose

@[simp]
theorem liftPunctured_incl {D : Surface.{u} false} (f : D ⟶ Surface.plane.{u} false)
    (hf : ∀ x, Hom.toContinuousMap f x ≠ ModelDisk.ofPlane 0) :
    liftPunctured f hf ≫ puncturedIncl = f :=
  (exists_comp_eq_of_range_subset puncturedIncl f (by
    rw [range_puncturedIncl]
    rintro _ ⟨x, rfl⟩
    exact hf x)).choose_spec

theorem continuous_liftPunctured {T : Type*} [TopologicalSpace T] {D : Surface.{u} false}
    (f : T → (D ⟶ Surface.plane.{u} false)) (hc : Continuous f)
    (hf : ∀ t x, Hom.toContinuousMap (f t) x ≠ ModelDisk.ofPlane 0) :
    Continuous fun t => liftPunctured (f t) (hf t) := by
  obtain ⟨g, hg, h⟩ := exists_continuous_lift puncturedIncl f hc fun t => by
    rw [range_puncturedIncl]
    rintro _ ⟨x, rfl⟩
    exact hf t x
  convert hg using 1
  funext t
  exact hom_eq_of_comp_eq puncturedIncl ((liftPunctured_incl _ _).trans (h t).symm)

theorem puncturedCoord_comp (f : Surface.plane.{u} false ⟶ puncturedPlane)
    (x : Surface.plane.{u} false) :
    puncturedCoord (Hom.toContinuousMap f x) =
      planeComplexMap (f ≫ puncturedIncl) (planeCoords.symm (ModelDisk.toPlane x)) := by
  rw [planeComplexMap, LinearIsometryEquiv.apply_symm_apply, Hom.toContinuousMap_comp]
  exact congrArg (fun y : Surface.plane.{u} false => puncturedCoord (Hom.toContinuousMap f y))
    (ModelDisk.ofPlane_toPlane x).symm

/-! ### The data of sectors -/

/-- A radial map, a twist and an angle of values less than a whole turn apart. -/
@[ext]
structure SectorData where
  /-- The logarithm of the distance to the origin, as a function of the first coordinate. -/
  radial : IncreasingMap
  /-- Its change with the second coordinate. -/
  twist : ℝ → ℝ
  contDiff_twist : ContDiff ℝ ∞ twist
  /-- The angle, as a function of the second coordinate. -/
  angle : IncreasingMap
  narrow : ∀ x y, angle x - angle y < 2 * Real.pi

namespace SectorData

variable (d : SectorData)

/-- The logarithm of the map of the data. -/
def polar (z : ℂ) : ℂ :=
  ((d.radial z.re + d.twist z.im : ℝ) : ℂ) + (d.angle z.im : ℂ) * Complex.I

/-- The map of the data. -/
def map (z : ℂ) : ℂ :=
  Complex.exp (d.polar z)

theorem map_ne_zero (z : ℂ) : d.map z ≠ 0 :=
  Complex.exp_ne_zero _

theorem arg_map (z : ℂ) : ((d.map z).arg : Real.Angle) = d.angle z.im := by
  rw [map, Complex.arg_exp, Real.Angle.coe_toIocMod]
  simp [polar]

theorem hasFDerivAt_polar (z : ℂ) :
    HasFDerivAt d.polar
      (Complex.ofRealCLM.comp (deriv d.radial z.re • Complex.reCLM +
          deriv d.twist z.im • Complex.imCLM) +
        Complex.I • Complex.ofRealCLM.comp (deriv d.angle z.im • Complex.imCLM)) z := by
  have hr := Complex.reCLM.hasFDerivAt (x := z)
  have hi := Complex.imCLM.hasFDerivAt (x := z)
  have h1 := (((d.radial.hasDerivAt z.re).comp_hasFDerivAt z hr).add
    (((d.contDiff_twist.differentiable (by simp) z.im).hasDerivAt).comp_hasFDerivAt z hi))
  have h2 := (d.angle.hasDerivAt z.im).comp_hasFDerivAt z hi
  exact (Complex.ofRealCLM.hasFDerivAt.comp z h1).add
    ((Complex.ofRealCLM.hasFDerivAt.comp z h2).mul_const Complex.I)

theorem det_fderiv_polar (z : ℂ) :
    LinearMap.det (fderiv ℝ d.polar z : ℂ →ₗ[ℝ] ℂ) =
      deriv d.radial z.re * deriv d.angle z.im := by
  rw [(d.hasFDerivAt_polar z).fderiv, ← LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

theorem isPlaneEmbedding_map : IsPlaneEmbedding d.map where
  contDiff := by
    refine Complex.contDiff_exp.comp ?_
    exact (Complex.ofRealCLM.contDiff.comp
        ((d.radial.contDiff.comp Complex.reCLM.contDiff).add
          (d.contDiff_twist.comp Complex.imCLM.contDiff))).add
      ((Complex.ofRealCLM.contDiff.comp
        (d.angle.contDiff.comp Complex.imCLM.contDiff)).mul contDiff_const)
  injective z w h := by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    obtain ⟨h1, h2⟩ := Complex.ext_iff.1 hk
    simp [polar] at h1 h2
    have hk0 : (k : ℝ) = 0 := by
      have h3 := d.narrow z.im w.im
      have h4 := d.narrow w.im z.im
      have hpi := Real.pi_pos
      have : |(k : ℝ)| < 1 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    rw [hk0] at h2
    have hi : z.im = w.im := d.angle.injective (by linarith)
    rw [hi] at h1
    exact Complex.ext (d.radial.injective (by linarith)) hi
  det_pos z := by
    have hexp : fderiv ℝ Complex.exp (d.polar z) = realLinear (Complex.exp (d.polar z)) 0 := by
      rw [(Complex.hasDerivAt_exp _).complexToReal_fderiv.fderiv]
      exact ContinuousLinearMap.ext fun v => by simp
    have hd : Differentiable ℝ Complex.exp :=
      (Complex.contDiff_exp (𝕜 := ℝ) (n := 1)).differentiable (by simp)
    show 0 < LinearMap.det (fderiv ℝ (Complex.exp ∘ d.polar) z : ℂ →ₗ[ℝ] ℂ)
    rw [fderiv_comp z (hd _) (d.hasFDerivAt_polar z).differentiableAt, hexp]
    show 0 < LinearMap.det ((realLinear (Complex.exp (d.polar z)) 0 : ℂ →ₗ[ℝ] ℂ).comp
      (fderiv ℝ d.polar z : ℂ →ₗ[ℝ] ℂ))
    rw [LinearMap.det_comp, det_realLinear, det_fderiv_polar]
    exact mul_pos (by simp [Complex.normSq_pos, Complex.exp_ne_zero])
      (mul_pos (d.radial.deriv_pos _) (d.angle.deriv_pos _))

theorem complexPlaneHom_ne (x : Surface.plane.{u} false) :
    Hom.toContinuousMap (complexPlaneHom.{u} d.map d.isPlaneEmbedding_map) x ≠
      ModelDisk.ofPlane 0 := fun h => by
  refine d.map_ne_zero (planeCoords.symm (ModelDisk.toPlane x)) ?_
  rw [← planeComplexMap_complexPlaneHom.{u} d.map d.isPlaneEmbedding_map, planeComplexMap,
    LinearIsometryEquiv.apply_symm_apply]
  refine (congrArg planeCoords.symm ?_).trans (map_zero _)
  refine (congrArg (fun y : Surface.plane.{u} false => ModelDisk.toPlane (Hom.toContinuousMap
    (complexPlaneHom.{u} d.map d.isPlaneEmbedding_map) y)) (ModelDisk.ofPlane_toPlane x)).trans ?_
  exact (congrArg ModelDisk.toPlane h).trans (ModelDisk.toPlane_ofPlane 0)

/-- The embedding of the plane in the plane without its origin. -/
def hom : Surface.plane.{u} false ⟶ puncturedPlane :=
  liftPunctured (complexPlaneHom d.map d.isPlaneEmbedding_map) d.complexPlaneHom_ne

theorem hom_incl : d.hom.{u} ≫ puncturedIncl = complexPlaneHom d.map d.isPlaneEmbedding_map :=
  liftPunctured_incl _ _

theorem puncturedCoord_hom (x : Surface.plane.{u} false) :
    puncturedCoord (Hom.toContinuousMap d.hom x) =
      d.map (planeCoords.symm (ModelDisk.toPlane x)) := by
  rw [puncturedCoord_comp, hom_incl, planeComplexMap_complexPlaneHom]

theorem direction_hom (x : Surface.plane.{u} false) :
    direction (Hom.toContinuousMap d.hom x) =
      d.angle (planeCoords.symm (ModelDisk.toPlane x)).im := by
  show ((puncturedCoord _).arg : Real.Angle) = _
  rw [puncturedCoord_hom, arg_map]

/-- A point is in the image of data with surjective radial map exactly when its direction is that
of a value of the angle. -/
theorem mem_range_hom_iff (h : Function.Surjective d.radial) {x : puncturedPlane.{u}} :
    x ∈ range (Hom.toContinuousMap d.hom) ↔ direction x ∈ range fun t => (d.angle t : Real.Angle) := by
  refine ⟨?_, fun ⟨t, ht⟩ => ?_⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, (d.direction_hom y).symm⟩
  obtain ⟨s, hs⟩ := h (Real.log ‖puncturedCoord x‖ - d.twist t)
  refine ⟨ModelDisk.ofPlane (planeCoords ⟨s, t⟩), puncturedCoord_injective ?_⟩
  refine (d.puncturedCoord_hom _).trans ?_
  rw [ModelDisk.toPlane_ofPlane, LinearIsometryEquiv.symm_apply_apply,
    ← Complex.exp_log (puncturedCoord_ne_zero x), map]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (ht : (d.angle t : Real.Angle) = (puncturedCoord x).arg)
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, Complex.ext ?_ ?_⟩
  · simp [polar, Complex.log_re]
    linarith
  · simp [polar, Complex.log_im]
    linarith

/-- A family of data with continuous values gives a continuous family of embeddings. -/
theorem continuous_hom {T : Type*} [TopologicalSpace T] (d : T → SectorData)
    (hr : Continuous fun q : T × ℝ => (d q.1).radial q.2)
    (ht : Continuous fun q : T × ℝ => (d q.1).twist q.2)
    (ha : Continuous fun q : T × ℝ => (d q.1).angle q.2) :
    Continuous fun t => (d t).hom.{u} := by
  refine continuous_liftPunctured _ (continuous_complexPlaneHom _ _ ?_) _
  have h : ∀ g : ℂ → ℝ, Continuous g → Continuous fun q : T × ℂ => (q.1, g q.2) := fun g hg =>
    continuous_fst.prodMk (hg.comp continuous_snd)
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    ((hr.comp (h _ Complex.continuous_re)).add (ht.comp (h _ Complex.continuous_im)))).add
      ((Complex.continuous_ofReal.comp (ha.comp (h _ Complex.continuous_im))).mul continuous_const))

/-- The data on the segment between two. -/
def mix (t : I) (d d' : SectorData) : SectorData where
  radial := IncreasingMap.mix t d.radial d'.radial
  twist y := (1 - (t : ℝ)) * d.twist y + (t : ℝ) * d'.twist y
  contDiff_twist := (contDiff_const.mul d.contDiff_twist).add
    (contDiff_const.mul d'.contDiff_twist)
  angle := IncreasingMap.mix t d.angle d'.angle
  narrow x y := by
    have h1 := d.narrow x y
    have h2 := d'.narrow x y
    have h0 := t.2.1
    have h1' := t.2.2
    simp only [IncreasingMap.mix_apply]
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      simpa using h1
    · nlinarith

theorem mix_zero (d d' : SectorData) : mix 0 d d' = d :=
  SectorData.ext (IncreasingMap.mix_zero _ _) (funext fun _ => by simp [mix])
    (IncreasingMap.mix_zero _ _)

theorem mix_one (d d' : SectorData) : mix 1 d d' = d' :=
  SectorData.ext (IncreasingMap.mix_one _ _) (funext fun _ => by simp [mix])
    (IncreasingMap.mix_one _ _)

/-- The straight isotopy between the embeddings of two data. -/
def straight (d d' : SectorData) : Path d.hom.{u} d'.hom where
  toFun t := (mix t d d').hom
  continuous_toFun := by
    have h := d.contDiff_twist.continuous
    have h' := d'.contDiff_twist.continuous
    refine continuous_hom (fun t => mix t d d') (IncreasingMap.continuous_mix _ _) ?_
      (IncreasingMap.continuous_mix _ _)
    simp only [mix]
    fun_prop
  source' := by rw [mix_zero]
  target' := by rw [mix_one]

/-- The data with the angle moved by `θ`. -/
def shift (θ : ℝ) (d : SectorData) : SectorData where
  radial := d.radial
  twist := d.twist
  contDiff_twist := d.contDiff_twist
  angle := d.angle.comp (translate θ)
  narrow x y := by simpa using d.narrow x y

theorem map_shift (θ : ℝ) (d : SectorData) (z : ℂ) :
    (d.shift θ).map z = Complex.exp (θ * Complex.I) * d.map z := by
  simp only [map, ← Complex.exp_add]
  congr 1
  simp [polar, shift]
  ring

end SectorData

/-! ### Rotations -/

theorem planeComplexMap_planeRot (θ : ℝ) :
    planeComplexMap (planeRot.{u} θ) = fun z => Complex.exp (θ * Complex.I) * z := by
  rw [planeRot, planeComplexMap_planeHom]
  funext z
  refine planeCoords.injective ?_
  simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [PlaneMap.rot, planeCoords, Complex.exp_mul_I, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re]
  ring

/-- The rotation of the plane without its origin by an angle. -/
def rotatePunctured (θ : ℝ) : puncturedPlane.{u} ⟶ puncturedPlane :=
  liftPunctured (puncturedIncl ≫ planeRot θ) fun x h => by
    rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply] at h
    have h0 : Hom.toContinuousMap (planeRot.{u} θ) (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0 := by
      refine (ModelDisk.ofPlane_toPlane _).symm.trans (congrArg ModelDisk.ofPlane ?_)
      show PlaneMap.rot θ (ModelDisk.toPlane (ModelDisk.ofPlane.{u} 0)) = 0
      rw [ModelDisk.toPlane_ofPlane]
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [PlaneMap.rot]
    exact range_puncturedIncl.subset ⟨x, rfl⟩ (Hom.injective _ (h.trans h0.symm))

theorem rotatePunctured_incl (θ : ℝ) :
    rotatePunctured.{u} θ ≫ puncturedIncl = puncturedIncl ≫ planeRot θ :=
  liftPunctured_incl _ _

theorem puncturedCoord_rotatePunctured (θ : ℝ) (x : puncturedPlane.{u}) :
    puncturedCoord (Hom.toContinuousMap (rotatePunctured θ) x) =
      Complex.exp (θ * Complex.I) * puncturedCoord x := by
  have h : Hom.toContinuousMap puncturedIncl (Hom.toContinuousMap (rotatePunctured θ) x) =
      Hom.toContinuousMap (planeRot θ) (Hom.toContinuousMap puncturedIncl x) := by
    rw [← ContinuousMap.comp_apply, ← Hom.toContinuousMap_comp, rotatePunctured_incl,
      Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
  have e := congrFun (planeComplexMap_planeRot.{u} θ) (puncturedCoord x)
  rw [← e]
  simp only [puncturedCoord, planeComplexMap, LinearIsometryEquiv.apply_symm_apply, h]
  exact congrArg (fun y : Surface.plane.{u} false => planeCoords.symm (ModelDisk.toPlane
    (Hom.toContinuousMap (planeRot θ) y))) (ModelDisk.ofPlane_toPlane _).symm

theorem continuous_rotatePunctured : Continuous rotatePunctured.{u} :=
  continuous_liftPunctured _ ((Surface.continuous_comp false _ _ _).comp
    (continuous_const.prodMk continuous_planeRot)) _

theorem direction_rotatePunctured (θ : ℝ) (x : puncturedPlane.{u}) :
    direction (Hom.toContinuousMap (rotatePunctured θ) x) = θ + direction x := by
  show ((puncturedCoord _).arg : Real.Angle) = θ + ((puncturedCoord x).arg : Real.Angle)
  rw [puncturedCoord_rotatePunctured, Complex.arg_mul_coe_angle (Complex.exp_ne_zero _)
    (puncturedCoord_ne_zero x), Complex.arg_exp, Real.Angle.coe_toIocMod]
  simp

theorem SectorData.hom_rotatePunctured (d : SectorData) (θ : ℝ) :
    d.hom.{u} ≫ rotatePunctured θ = (d.shift θ).hom :=
  Subtype.ext (ContinuousMap.ext fun x => puncturedCoord_injective (by
    show puncturedCoord (Hom.toContinuousMap (rotatePunctured θ) (Hom.toContinuousMap d.hom x)) =
      puncturedCoord (Hom.toContinuousMap (d.shift θ).hom x)
    rw [puncturedCoord_rotatePunctured, SectorData.puncturedCoord_hom,
      SectorData.puncturedCoord_hom, SectorData.map_shift]))

theorem rotatePunctured_zero : rotatePunctured.{u} 0 = 𝟙 _ :=
  hom_eq_of_comp_eq puncturedIncl (by
    rw [rotatePunctured_incl, planeRot_zero, Category.comp_id, Category.id_comp])

theorem rotatePunctured_two_pi : rotatePunctured.{u} (2 * Real.pi) = 𝟙 _ :=
  hom_eq_of_comp_eq puncturedIncl (by
    rw [rotatePunctured_incl, planeRot_two_pi, Category.comp_id, Category.id_comp])

end FactorizationHomology.Bridge

end
