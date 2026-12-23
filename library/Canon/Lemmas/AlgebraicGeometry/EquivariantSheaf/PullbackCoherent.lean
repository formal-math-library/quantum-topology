/-
Derived pullbacks keep bounded coherent cohomology.
-/
import Canon.Lemmas.Algebra.Homology.ResolutionTensor.BaseChange
import Canon.Lemmas.Algebra.Homology.ResolutionTensor.Finite
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BarExact
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BarOpenHomology
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BoundedCoherentDevissage
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherenceCriterion
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Localizing

/-!
# Derived pullbacks keep bounded coherent cohomology

Over an open `U` of the source the derived pullback of a coherent sheaf is the derived extension of
scalars of a finite module, which is finite and lives in the degrees `[-d, 0]` if the rings of the
target have projective dimension at most `d`; on a smaller open it is the localisation, as the
sections of the sheaf localise and extension of scalars is independent of the flat resolution.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.isBoundedCoherent_derivedPullback`
-/

open CategoryTheory CategoryTheory.Linear.RightModule Limits MonoidalCategory

noncomputable section

/-- A localised module is the extension of scalars to the localised ring. -/
theorem ModuleCat.isIso_homEquiv_symm_of_isLocalizedModule {R R' : Type} [CommRing R] [CommRing R']
    (f : R →+* R') (g : R) (hg : letI := f.toAlgebra; IsLocalization.Away g R')
    {M : ModuleCat.{0} R} {M' : ModuleCat.{0} R'} (m : M ⟶ (ModuleCat.restrictScalars f).obj M')
    (hm : IsLocalizedModule (Submonoid.powers g) m.hom) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} f).homEquiv M M').symm m) := by
  let := f.toAlgebra
  let : Module R M' := Module.compHom M' f
  have : IsScalarTower R R' M' := ⟨fun r s x => mul_smul (f r) s x⟩
  let m' : M →ₗ[R] M' := m.hom
  have : IsLocalizedModule (Submonoid.powers g) m' := hm
  have hb : IsBaseChange R' m' := IsLocalizedModule.isBaseChange (Submonoid.powers g) R' m'
  rw [ConcreteCategory.isIso_iff_bijective]
  have he : ⇑((((ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} f).homEquiv M M').symm m)) =
      fun z : TensorProduct R R' M => hb.equiv z := by
    funext z
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add a b ha hb' => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) ha hb').trans
        (map_add _ _ _).symm)
    | tmul r x =>
      refine Eq.trans ?_ (hb.equiv_tmul r x).symm
      rfl
  exact he ▸ hb.equiv.bijective

/-- A functor applied to a map to a complex in a single degree, in that degree. -/
theorem CategoryTheory.Functor.mapHomologicalComplex_mkHomToSingle_f {C D : Type*} [Category C]
    [Category D] [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
    (G : C ⥤ D) [G.Additive] {ι : Type*} {c : ComplexShape ι} [DecidableEq ι]
    {K : HomologicalComplex C c} {M : C} {j : ι} (u : K.X j ⟶ M)
    (hu : ∀ i, c.Rel i j → K.d i j ≫ u = 0) :
    ((G.mapHomologicalComplex c).map (HomologicalComplex.mkHomToSingle u hu) ≫
          (HomologicalComplex.singleMapHomologicalComplex G c j).hom.app M).f j ≫
        (HomologicalComplex.singleObjXSelf c j (G.obj M)).hom = G.map u := by
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.mkHomToSingle_f]
  refine ((Category.assoc _ _ _).trans ?_).trans
    ((G.map_comp _ (HomologicalComplex.singleObjXSelf c j M).hom).symm.trans
      (congrArg G.map ((Category.assoc _ _ _).trans
        ((congrArg (u ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id u)))))
  exact congrArg _ ((Category.assoc _ _ _).trans
    ((congrArg _ (Iso.inv_hom_id _)).trans (Category.comp_id _)))

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} (φ : Map X Y) (M : Y.Modules)

/-- The augmentation of the resolution at an open in degree zero. -/
theorem totResolutionAug_f_zero (V : Q) (y : (totResolution M V).X 0) :
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((totFunctor V).obj M)).hom
        ((totResolutionAug M V).f 0 y) =
      (totFunctor V).map (AugmentedResolution.diff M (freeCounit ℂ Y.Site) 0) y :=
  (ConcreteCategory.comp_apply _ _ _).symm.trans
    (ConcreteCategory.congr_hom ((totFunctor V).mapHomologicalComplex_mkHomToSingle_f _ _) y)

variable {M}

/-- The sections on an open of the cohomology of the bar complex are finite, and zero outside
`[-d, 0]`. -/
theorem finite_tot_homology_bar (hM : IsCoherent M) (U : P) (d : ℕ)
    [IsNoetherianRing (X.ring U)] [IsNoetherianRing (Y.ring (φ.base U))]
    (hd : ∀ N : ModuleCat.{0} (Y.ring (φ.base U)), Module.Finite (Y.ring (φ.base U)) N →
      HasProjectiveDimensionLE N d) (n : ℤ) :
    Module.Finite (X.ring U) (Tot (((bar φ.bimodule).obj M).homology n) U) ∧
      (n < -d ∨ 0 < n →
        IsZero ((totFunctor U).obj (((bar φ.bimodule).obj M).homology n))) := by
  have : Module.Finite (Y.ring (φ.base U)) ((totFunctor (φ.base U)).obj M) :=
    hM.finite_tot (φ.base U)
  have := hd ((totFunctor (φ.base U)).obj M) this
  let f := (φ.app U).toRingHom
  have := (ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} f).left_adjoint_additive
  obtain ⟨hfin, hzero⟩ := CochainComplex.finite_homology_map_of_resolution f d
    (F := totResolution M (φ.base U)) (fun _ => Module.Flat.of_free)
    (totResolutionAug M (φ.base U)) (𝟙_ (ModuleCat.{0} (X.ring U))) n
  let e : (totFunctor U).obj (((bar φ.bimodule).obj M).homology n) ≅
      (((ModuleCat.extendScalars.{0, 0, 0} f ⋙ tensorRight (𝟙_ _)).mapHomologicalComplex _).obj
        (totResolution M (φ.base U))).homology n :=
    ((((bar φ.bimodule).obj M).sc n).mapHomologyIso (totFunctor U)).symm ≪≫
      (HomologicalComplex.homologyFunctor _ _ n).mapIso ((BarOpen.barIso φ U M).symm ≪≫
        (NatIso.mapHomologicalComplex
          (Functor.rightUnitor _ ≪≫ Functor.isoWhiskerLeft (ModuleCat.extendScalars.{0, 0, 0} f)
            (rightUnitorNatIso (ModuleCat.{0} (X.ring U))).symm) (ComplexShape.up ℤ)).app _)
  exact ⟨Module.Finite.equiv e.toLinearEquiv.symm, fun hn => (hzero hn).of_iso e⟩

/-- The cohomology of the bar complex localises. -/
theorem isLocalizedModule_totResHom_homology_bar (hM : IsCoherent M) [IsNoetherianFlat Y]
    [hY : IsLocalizing Y] {U U' : P} (h : U ≤ U') (g : X.ring U)
    (hg : letI := (X.res h).toRingHom.toAlgebra; IsLocalization.Away g (X.ring U')) (n : ℤ) :
    IsLocalizedModule (Submonoid.powers g)
      (totResHom (((bar φ.bimodule).obj M).homology n) h).hom := by
  let C := (bar φ.bimodule).obj M
  let hV := φ.base_monotone h
  let rA := (Y.res hV).toRingHom
  let rB := (X.res h).toRingHom
  let f := (φ.app U).toRingHom
  let f' := (φ.app U').toRingHom
  have comm : f'.comp rA = rB.comp f := RingHom.ext fun r => (φ.natural h r).symm
  obtain ⟨gY, hgY⟩ := hY.exists_away hV
  -- the map of extended resolutions
  let τ : ((totFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).obj C ⟶
      ((ModuleCat.restrictScalars rB).mapHomologicalComplex _).obj
        (((totFunctor U').mapHomologicalComplex _).obj C) :=
    (NatTrans.mapHomologicalComplex (totResNat h) _).app C
  let ψ := (BarOpen.barIso φ U M).hom ≫ τ ≫
    ((ModuleCat.restrictScalars rB).mapHomologicalComplex _).map (BarOpen.barIso φ U' M).inv
  have hψ (i : ℤ) (y : (totResolution M (φ.base U)).X i) :
      ψ.f i (ModuleCat.extendUnit f ((totResolution M (φ.base U)).X i) y) =
        ModuleCat.extendUnit f' ((totResolution M (φ.base U')).X i)
          ((totResolutionRes M hV).f i y) := by
    let := f.toAlgebra
    let := f'.toAlgebra
    have hi := BarOpen.barIso_hom_f_totRes φ M h i 1 y
    rw [map_one] at hi
    refine ((congrArg ((BarOpen.barIso φ U' M).inv.f i) hi.symm).trans ?_)
    exact ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom (BarOpen.barIso φ U' M).hom_inv_id i) _
  have hψloc : IsLocalizedModule (Submonoid.powers g) (HomologicalComplex.homologyMap ψ n).hom :=
    CochainComplex.isLocalizedModule_homologyMap_baseChange (totResolutionAug M (φ.base U))
      (totResolutionAug M (φ.base U')) (fun _ => Module.Flat.of_free)
      (fun _ => Module.Flat.of_free) comm (IsNoetherianFlat.flat hV) (Submonoid.powers g) hg
      (totResHom M hV)
      (ModuleCat.isIso_homEquiv_symm_of_isLocalizedModule rA gY hgY (totResHom M hV)
        (hM.isLocalizedModule_totRes hV gY hgY))
      (totResolutionRes M hV) (fun y =>
        (totResolutionAug_f_zero M (φ.base U') _).trans ((totRes_totMap hV _ _).trans
          (congrArg (totResHom M hV).hom (totResolutionAug_f_zero M (φ.base U) y)).symm)) ψ hψ n
  -- transfer to the cohomology of the bar complex
  have hτ : τ = (BarOpen.barIso φ U M).inv ≫ ψ ≫
      ((ModuleCat.restrictScalars rB).mapHomologicalComplex _).map (BarOpen.barIso φ U' M).hom := by
    simp only [ψ, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have hτloc : IsLocalizedModule (Submonoid.powers g) (HomologicalComplex.homologyMap τ n).hom := by
    rw [hτ, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
    have := IsLocalizedModule.of_linearEquiv (Submonoid.powers g) _
      ((HomologicalComplex.homologyFunctor _ _ n).mapIso
        (((ModuleCat.restrictScalars rB).mapHomologicalComplex _).mapIso
          (BarOpen.barIso φ U' M))).toLinearEquiv (hf := hψloc)
    exact IsLocalizedModule.of_linearEquiv_right (Submonoid.powers g) _
      ((HomologicalComplex.homologyFunctor _ _ n).mapIso (BarOpen.barIso φ U M)).symm.toLinearEquiv
      (hf := this)
  have happ := NatTrans.app_homology (totResNat (X := X) h) (C.sc n)
  show IsLocalizedModule (Submonoid.powers g) ((totResNat (X := X) h).app (C.sc n).homology).hom
  rw [happ]
  have := IsLocalizedModule.of_linearEquiv (Submonoid.powers g) _
    ((C.sc n).mapHomologyIso
      (totFunctor U' ⋙ ModuleCat.restrictScalars rB)).toLinearEquiv (hf := hτloc)
  exact IsLocalizedModule.of_linearEquiv_right (Submonoid.powers g) _
    ((C.sc n).mapHomologyIso (totFunctor U)).symm.toLinearEquiv (hf := this)

/-- **Derived pullback keeps bounded coherent cohomology**, finite modules over the rings of the
target having bounded projective dimension. -/
theorem isBoundedCoherent_derivedPullback [IsLocalizing Y] [hX : IsLocalizing X] (d : ℕ)
    (hd : ∀ (V : Q) (N : ModuleCat.{0} (Y.ring V)), Module.Finite (Y.ring V) N →
      HasProjectiveDimensionLE N d)
    {A : DerivedCategory Y.Modules} (hA : isBoundedCoherent Y A) :
    isBoundedCoherent X ((derivedPullback φ).obj A) := by
  refine isBoundedCoherent_obj_of_single _ (fun M hM => ?_) hA
  refine (isBoundedCoherent X).prop_of_iso
    (((derivedPullback φ).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ Y.Modules 0).app M)) ≪≫
      (BarOpen.nonempty_derivedPullback_single_iso φ M).some).symm ?_
  let C := (bar φ.bimodule).obj M
  have hH (n : ℤ) : (DerivedCategory.homologyFunctor X.Modules n).obj (DerivedCategory.Q.obj C) ≅
      C.homology n :=
    (DerivedCategory.homologyFunctorFactors X.Modules n).app C
  have hfin (n : ℤ) (U : P) :=
    have := (inferInstance : IsNoetherianFlat X).isNoetherianRing U
    have := (inferInstance : IsNoetherianFlat Y).isNoetherianRing (φ.base U)
    finite_tot_homology_bar φ hM U d (hd _) n
  refine ⟨⟨-d, 0, fun n hn => (isZero_of_totFunctor fun U => (hfin n U).2 hn).of_iso (hH n)⟩,
    fun n => IsCoherent.of_iso (hH n).symm (isCoherent_of_finite_of_isLocalized
      (fun U => (hfin n U).1) fun {U U'} h => ?_)⟩
  obtain ⟨g, hg⟩ := hX.exists_away h
  exact ⟨g, hg, isLocalizedModule_totResHom_homology_bar φ hM h g hg n⟩

end AlgebraicGeometry.GradedRingDiagram
