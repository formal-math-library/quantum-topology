/-
The Euler class of the bundle of the defining representation of `U(2)`.
-/
import Canon.AlgebraicTopology.EquivariantEulerClass
import Canon.Lemmas.BorelConstruction.PlaneAtlas
import Canon.Lemmas.OpenCochains.ComplexOrientationTwo
import Canon.Lemmas.OpenCochains.Gysin
import Canon.Topology.VectorBundle.TautologicalQuotient

/-!
# The bundle of the defining representation of `U(2)`

The Borel construction of `X × ℂ^2` has the Thom class of the plane atlas, and the Euler class of
the bundle is its pull-back along the zero section.

## Main definitions

* `BorelChart.planeCoord`, `BorelChart.planeEuler`.

## Main results

* `BorelChart.map_planeEuler`: naturality in `X`.
* `BorelChart.isEulerClass_unitaryRep_iff`.
-/

open Bundle MilnorJoin MulAction Set Topology OpenCochains AlgebraicTopology

namespace BorelChart

/-- The unitary group acts continuously on vectors. -/
theorem continuousSMul_unitary_vec {n : ℕ} :
    ContinuousSMul (Matrix.unitaryGroup (Fin n) ℂ) (Fin n → ℂ) :=
  ⟨GVectorBundle.continuous_unitaryRep n⟩

/-- The standard coordinates of the plane. -/
noncomputable def planeCoord : ℂ × ℂ ≃ₜ (Fin 2 → ℂ) := Homeomorph.finTwoArrow.symm

/-- The two coordinates invert the standard ones. -/
theorem twoCoord_planeCoord (z : ℂ × ℂ) : twoCoord (planeCoord z) = z := rfl

/-- The standard coordinates invert the two coordinates. -/
theorem planeCoord_twoCoord (v : Fin 2 → ℂ) : planeCoord (twoCoord v) = v :=
  Homeomorph.finTwoArrow.symm_apply_apply v

/-- The standard coordinates of the plane are linear. -/
noncomputable def planeCoordLinear : (ℂ × ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  (LinearEquiv.finTwoArrow ℂ ℂ).symm

/-- The linear coordinates are the standard ones. -/
theorem planeCoordLinear_apply (z : ℂ × ℂ) : planeCoordLinear z = planeCoord z := rfl

/-- A linear automorphism of `ℂ^2` in the standard coordinates. -/
noncomputable def planeMap (f : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  LinearMap.toContinuousLinearMap
    ((planeCoordLinear.symm.toLinearMap.comp f).comp planeCoordLinear.toLinearMap)

/-- The value of a map in coordinates. -/
theorem planeCoord_planeMap (f : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (z : ℂ × ℂ) :
    planeCoord (planeMap f z) = f (planeCoord z) :=
  planeCoordLinear.apply_symm_apply _

/-- An injective map is injective in coordinates. -/
theorem injective_planeMap {f : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)} (hf : Function.Injective f) :
    Function.Injective (planeMap f) := fun a b h =>
  planeCoord.injective (hf (by rw [← planeCoord_planeMap, ← planeCoord_planeMap, h]))

/-- The unitary group acts linearly on the plane. -/
theorem isLinearPlane_planeCoord :
    IsLinearPlane (G := Matrix.unitaryGroup (Fin 2) ℂ) planeCoord := fun g =>
  ⟨planeMap (GVectorBundle.unitaryRep 2 g),
    injective_planeMap fun _ _ h => (smul_left_cancel_iff g).1 h,
    fun z => (planeCoord_planeMap (GVectorBundle.unitaryRep 2 g) z).symm⟩

attribute [local instance] continuousSMul_unitary_vec

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction (Matrix.unitaryGroup (Fin 2) ℂ) X] [MulAction (Matrix.unitaryGroup (Fin 2) ℂ) Y]
  [ContinuousSMul (Matrix.unitaryGroup (Fin 2) ℂ) X]
  [ContinuousSMul (Matrix.unitaryGroup (Fin 2) ℂ) Y]

variable (X) in
/-- The Thom class of the plane bundle of the defining representation over `X`. -/
noncomputable def planeThom :
    relativeCohomology ℤ (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (X × (Fin 2 → ℂ))) ℤ
      (offPlaneZero (X := X) planeCoord) 4 :=
  (planeAtlas X isLinearPlane_planeCoord).thomClass ℤ

variable (X) in
/-- The Euler class of the defining representation over `X`. -/
noncomputable def planeEuler :
    singularCohomologyB ℤ (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) X) ℤ 4 :=
  eulerClass (planeZero X isLinearPlane_planeCoord) (planeThom X).out

/-- Every representative has this Euler class. -/
theorem eulerClass_planeZero (η : relativeCocycles ℤ
    (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (X × (Fin 2 → ℂ))) ℤ
      (offPlaneZero (X := X) planeCoord) 4)
    (hη : (Submodule.Quotient.mk η : relativeCohomology ℤ _ ℤ _ 4) = planeThom X) :
    eulerClass (planeZero X isLinearPlane_planeCoord) η = planeEuler X := by
  rw [planeEuler, eulerClass, eulerClass]
  refine congrArg _ (singularCohomologyB.mk_eq_mk_iff.2 ?_)
  obtain ⟨y, -, hy⟩ := mem_relativeCoboundaries_succ_iff.1
    ((relativeCohomology.mk_eq_mk_iff η (planeThom X).out).1
      (hη.trans (Quotient.out_eq _).symm))
  exact mem_singularCoboundaries_succ_iff.2 ⟨y, hy⟩

/-- The Euler class is natural in the space. -/
theorem map_planeEuler (f : C(Y, X))
    (hf : ∀ (g : Matrix.unitaryGroup (Fin 2) ℂ) y, f (g • y) = g • f y) :
    singularCohomologyB.map ℤ ℤ 4 (mapSpace f hf) (planeEuler X) = planeEuler Y := by
  let F : C(borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (Y × (Fin 2 → ℂ)),
      borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (X × (Fin 2 → ℂ))) :=
    mapSpace (f.prodMap (ContinuousMap.id (Fin 2 → ℂ))) fun g p => Prod.ext (hf g p.1) rfl
  have hD : MapsTo F (offPlaneZero (X := Y) planeCoord) (offPlaneZero (X := X) planeCoord) := by
    rintro _ ⟨⟨e, p⟩, hp, rfl⟩
    exact ⟨(e, (f p.1, p.2)), ⟨trivial, hp.2⟩, rfl⟩
  have hu : relativeCohomology.map ℤ ℤ 4 F hD (planeThom X) = planeThom Y := by
    refine (planeAtlas Y isLinearPlane_planeCoord).eq_thomClass fun i y => ?_
    have e : F.comp ((planeAtlas Y isLinearPlane_planeCoord).fibre i y) =
        pairPlane planeCoord (normalRep i ⟨_, y.2⟩) (f (fibreCoord i y)) := ContinuousMap.ext
      fun z => rfl
    have hm : MapsTo (pairPlane planeCoord (normalRep i ⟨_, y.2⟩) (f (fibreCoord i y))) offQuad
        (offPlaneZero (X := X) planeCoord) := fun z hz =>
      ⟨(_, (_, planeCoord z)),
        ⟨trivial, fun h => mem_offQuad_iff.1 hz (planeCoord.injective h)⟩, rfl⟩
    have hm' : MapsTo (F.comp ((planeAtlas Y isLinearPlane_planeCoord).fibre i y)) offQuad
        (offPlaneZero (X := X) planeCoord) := fun _ hz =>
      hD ((planeAtlas Y isLinearPlane_planeCoord).mapsTo_fibre i y hz)
    rw [relativeCohomology.map_map ℤ ℤ 4 _ _ _ _ _ hm',
      relativeCohomology.map_congr ℤ ℤ 4 hm' hm e]
    exact map_pairPlane_thomClass isLinearPlane_planeCoord _ _ hm
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (planeThom X)
  have hz : F.comp (planeZero Y isLinearPlane_planeCoord) =
      (planeZero X isLinearPlane_planeCoord).comp (mapSpace f hf) := by
    ext b
    obtain ⟨e, y, rfl⟩ := exists_mk b
    rfl
  rw [← eulerClass_planeZero η hη, ← eulerClass_planeZero (relativeCocycleMap ℤ ℤ 4 F hD η)
    (by rw [← relativeCohomology.map_mk, hη, hu]), eulerClass, eulerClass,
    singularCohomologyB.map_map, ← hz, ← singularCohomologyB.map_map]
  rfl

variable (X) in
/-- The total space as a product. -/
noncomputable def totalHomeomorph :
    TotalSpace ℂ (GVectorBundle.ofRepresentation X (GVectorBundle.unitaryRep 2)
      (GVectorBundle.continuous_unitaryRep 2)).Fiber ≃ₜ X × (Fin 2 → ℂ) where
  toFun z := (z.proj, z.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom (f := GVectorBundle.totalSpaceProd X (Fin 2 → ℂ))
  continuous_invFun :=
    (continuous_induced_rng (f := GVectorBundle.totalSpaceProd X (Fin 2 → ℂ))).2 continuous_id

/-- The product form is equivariant. -/
theorem totalHomeomorph_smul (g : Matrix.unitaryGroup (Fin 2) ℂ)
    (z : TotalSpace ℂ (GVectorBundle.ofRepresentation X (GVectorBundle.unitaryRep 2)
      (GVectorBundle.continuous_unitaryRep 2)).Fiber) :
    totalHomeomorph X (g • z) = g • totalHomeomorph X z := rfl

/-- The inverse is equivariant. -/
theorem totalHomeomorph_symm_smul (g : Matrix.unitaryGroup (Fin 2) ℂ) (p : X × (Fin 2 → ℂ)) :
    (totalHomeomorph X).symm (g • p) = g • (totalHomeomorph X).symm p := rfl

/-- **The Euler class of the defining representation.** -/
theorem isEulerClass_unitaryRep_iff
    (c : singularCohomologyB ℤ (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) X) ℤ 4) :
    (GVectorBundle.ofRepresentation X (GVectorBundle.unitaryRep 2)
      (GVectorBundle.continuous_unitaryRep 2)).IsEulerClass 2 c ↔ c = planeEuler X := by
  set E := GVectorBundle.ofRepresentation X (GVectorBundle.unitaryRep 2)
    (GVectorBundle.continuous_unitaryRep 2)
  let H : C(borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (TotalSpace ℂ E.Fiber),
      borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (X × (Fin 2 → ℂ))) :=
    mapSpace (totalHomeomorph X : C(TotalSpace ℂ E.Fiber, X × (Fin 2 → ℂ))) totalHomeomorph_smul
  let K : C(borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (X × (Fin 2 → ℂ)),
      borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (TotalSpace ℂ E.Fiber)) :=
    mapSpace ((totalHomeomorph X).symm : C(X × (Fin 2 → ℂ), TotalSpace ℂ E.Fiber))
      totalHomeomorph_symm_smul
  have h0 : planeCoord 0 = (0 : Fin 2 → ℂ) := by
    rw [← planeCoordLinear_apply, map_zero]
  have hH : MapsTo H E.borelNonzero (offPlaneZero (X := X) planeCoord) := by
    rintro _ ⟨⟨a, z⟩, hz, rfl⟩
    exact ⟨(a, totalHomeomorph X z), ⟨trivial, fun h => hz.2 (h.trans h0)⟩, rfl⟩
  have hK : MapsTo K (offPlaneZero (X := X) planeCoord) E.borelNonzero := by
    rintro _ ⟨⟨a, p⟩, hp, rfl⟩
    exact ⟨(a, (totalHomeomorph X).symm p),
      ⟨trivial, fun h => hp.2 (Eq.trans h h0.symm)⟩, rfl⟩
  have hKH : K.comp H = ContinuousMap.id _ := ContinuousMap.ext fun w => by
    obtain ⟨a, z, rfl⟩ := exists_mk w
    rfl
  set u := relativeCohomology.map ℤ ℤ 4 H hH (planeThom X) with hu
  have hthom : E.IsThomClass 2 u := fun p x φ => by
    have hφ : Function.Injective (planeMap φ.toLinearMap) := injective_planeMap φ.injective
    have e : H.comp (E.fibreFrame p x φ) = ((pairPlane planeCoord p x).comp
        (planeMap φ.toLinearMap : C(ℂ × ℂ, ℂ × ℂ))).comp twoCoord := ContinuousMap.ext fun v => by
      refine congrArg (fun w => BorelConstruction.mk p (x, w)) ?_
      change φ v = planeCoord (planeMap φ.toLinearMap (twoCoord v))
      exact ((planeCoord_planeMap φ.toLinearMap _).trans
        (congrArg φ.toLinearMap (planeCoord_twoCoord v))).symm
    have hP : MapsTo (pairPlane planeCoord p x) offQuad (offPlaneZero (X := X) planeCoord) :=
      fun z hz => ⟨(p, (x, planeCoord z)),
        ⟨trivial, fun h => mem_offQuad_iff.1 hz (planeCoord.injective h)⟩, rfl⟩
    have hL := mapsTo_linear_offQuad hφ
    have hm : MapsTo (((pairPlane planeCoord p x).comp
        (planeMap φ.toLinearMap : C(ℂ × ℂ, ℂ × ℂ))).comp twoCoord) ({0}ᶜ : Set (Fin 2 → ℂ))
        (offPlaneZero (X := X) planeCoord) := fun _ hv => hP (hL (mapsTo_twoCoord hv))
    have hm' : MapsTo (H.comp (E.fibreFrame p x φ)) ({0}ᶜ : Set (Fin 2 → ℂ))
        (offPlaneZero (X := X) planeCoord) := fun _ hv => hH (E.mapsTo_fibreFrame p x φ hv)
    have hPL : MapsTo ((pairPlane planeCoord p x).comp
        (planeMap φ.toLinearMap : C(ℂ × ℂ, ℂ × ℂ))) offQuad
        (offPlaneZero (X := X) planeCoord) := fun _ hv => hP (hL hv)
    refine (relativeCohomology.map_map ℤ ℤ 4 H _ hH _ _ hm').trans ?_
    rw [relativeCohomology.map_congr ℤ ℤ 4 hm' hm e,
      ← relativeCohomology.map_map ℤ ℤ 4 _ _ hPL mapsTo_twoCoord,
      ← relativeCohomology.map_map ℤ ℤ 4 _ _ hP hL, planeThom,
      map_pairPlane_thomClass isLinearPlane_planeCoord p x hP]
    exact (congrArg (relativeCohomology.map ℤ ℤ 4 twoCoord mapsTo_twoCoord)
      (map_linear_quadClass ℤ hφ hL)).trans complexGenerator_two.symm
  have huniq : ∀ v, E.IsThomClass 2 v → v = u := fun v hv => by
    have hv' : relativeCohomology.map ℤ ℤ 4 K hK v = planeThom X := by
      refine (planeAtlas X isLinearPlane_planeCoord).eq_thomClass fun i y => ?_
      let φ : (Fin 2 → ℂ) ≃ₗ[ℂ] E.Fiber (fibreCoord i y) := LinearEquiv.refl ℂ (Fin 2 → ℂ)
      let s : C(ℂ × ℂ, Fin 2 → ℂ) := planeCoord
      have hs : MapsTo s offQuad ({0}ᶜ : Set (Fin 2 → ℂ)) := fun z hz h =>
        mem_offQuad_iff.1 hz (planeCoord.injective (Eq.trans h h0.symm))
      have e : K.comp ((planeAtlas X isLinearPlane_planeCoord).fibre i y) =
          (E.fibreFrame (normalRep i ⟨_, y.2⟩) (fibreCoord i y) φ).comp s :=
        ContinuousMap.ext fun z => rfl
      have hm : MapsTo ((E.fibreFrame (normalRep i ⟨_, y.2⟩) (fibreCoord i y) φ).comp s)
          offQuad E.borelNonzero := fun _ hz => E.mapsTo_fibreFrame _ _ φ (hs hz)
      have hm' : MapsTo (K.comp ((planeAtlas X isLinearPlane_planeCoord).fibre i y)) offQuad
          E.borelNonzero := fun _ hz =>
        hK ((planeAtlas X isLinearPlane_planeCoord).mapsTo_fibre i y hz)
      rw [relativeCohomology.map_map ℤ ℤ 4 _ _ _ _ _ hm',
        relativeCohomology.map_congr ℤ ℤ 4 hm' hm e,
        ← relativeCohomology.map_map ℤ ℤ 4 _ _ (E.mapsTo_fibreFrame _ _ φ) hs]
      refine (congrArg _ ((hv _ _ φ).trans complexGenerator_two)).trans ?_
      exact relativeCohomology.map_map_of_comp_eq_id ℤ ℤ 4 twoCoord s mapsTo_twoCoord hs
        (ContinuousMap.ext twoCoord_planeCoord) _
    rw [hu, ← hv', relativeCohomology.map_map_of_comp_eq_id ℤ ℤ 4 K H hK hH hKH]
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (planeThom X)
  have hproj : (planeProj (Matrix.unitaryGroup (Fin 2) ℂ) X (Fin 2 → ℂ)).comp H =
      mapSpace E.projMap E.projMap_smul := ContinuousMap.ext fun w => by
    obtain ⟨a, z, rfl⟩ := exists_mk w
    rfl
  have hf : relativeCohomology.forget ℤ (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ)
      (TotalSpace ℂ E.Fiber)) ℤ E.borelNonzero 4 u =
        singularCohomologyB.map ℤ ℤ 4 H (absoluteClass η) := by
    rw [hu, ← hη, relativeCohomology.map_mk]
    rfl
  have hz : (H.comp (K.comp (planeZero X isLinearPlane_planeCoord))) =
      planeZero X isLinearPlane_planeCoord := ContinuousMap.ext fun w => by
    obtain ⟨a, z, rfl⟩ := exists_mk w
    rfl
  constructor
  · rintro ⟨-, v, hv, -, hc⟩
    rw [huniq v hv] at hc
    have hc' := congrArg (singularCohomologyB.map ℤ ℤ 4
      (K.comp (planeZero X isLinearPlane_planeCoord))) (hc.trans hf)
    rw [singularCohomologyB.map_map, singularCohomologyB.map_map, hz] at hc'
    have hid : (mapSpace E.projMap E.projMap_smul).comp
        (K.comp (planeZero X isLinearPlane_planeCoord)) = ContinuousMap.id _ := by
      rw [← hproj, ContinuousMap.comp_assoc, hz, comp_planeZero]
    rw [hid, singularCohomologyB.map_id] at hc'
    exact hc'.trans (eulerClass_planeZero η hη)
  · rintro rfl
    refine ⟨fun _ => Module.finrank_fin_fun ℂ, u, hthom, huniq, ?_⟩
    refine Eq.trans ?_ hf.symm
    rw [← hproj, ← singularCohomologyB.map_map, ← eulerClass_planeZero η hη, eulerClass]
    exact congrArg _ (map_map_section (planeZero_comp_homotopic isLinearPlane_planeCoord) _)

end BorelChart
