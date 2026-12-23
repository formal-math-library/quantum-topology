import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.PointSections
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.FamilySides
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.FibrePairs
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.Proofs.CrystalFamily
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Proofs.ExtendedFamilies
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.QCohComparison.Proofs.Localization
import Canon.Lemmas.InfinityCat.MarkedDescent.SectionsBaseChange

/-!
# Functors of extended crystals localise complexes when crystals at classical points do

For the derived stack of a smooth separated scheme of finite type, restriction of D-modules to the
classical points of the scheme is an equivalence, and it takes the functor of a family extending
the crystals to the crystals at the classical points.  So that functor localises the complexes of
D-modules when the crystals at classical points localise them.

## Main results

* `DerivedGeometry.exists_isLocalizationAt_of_isExtendedCrystal`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.diagramMappingSimplex InfinityCat.MarkedPair CobordismGeneral.Localisation
  AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Prestack SmoothCrystals

variable {k : Type u} [Field k] [CharZero k]
  {F : (smoothSeparatedFiniteType k).FullSubcategory ⥤ Prestack k}
  (η : (smoothSeparatedFiniteType k).ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)
  (X : (smoothSeparatedFiniteType k).FullSubcategory)

omit [CharZero k] in
/-- Chains of complexes as chains of tuples of one complex lie over the scheme. -/
theorem nerveMap_single_operatorToBase :
    nerveMap (DModuleTuple.single X) ≫
      operatorToBase (DModuleTuple.proj.{u} (P := smoothSeparatedFiniteType k)) =
        SSet.const (nerveEquiv.symm (op X)) := by
  ext d σ
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- **The functor of an extended crystal localises complexes on a scheme** when the crystals at its
classical points localise them and the family of crystals restricts to them. -/
theorem exists_isLocalizationAt_of_isExtendedCrystal
    (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X))
    {Λ : ∀ X, (dModuleOver X).toSSet ⟶ DModTensor (F.obj X)}
    (hΛ : IsExtendedCrystal η (reductionPairs.family (smoothSeparatedFiniteType k)) Λ)
    (hloc : IsLocalizationAt (nerveEdges ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
      (ReductionPoint.crystalPointSections X))
    (hpt : ∀ s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet,
      s ≫ (operatorFibre DModuleTuple.proj X).ι = nerveMap (DModuleTuple.single X) →
      AreNaturallyEquivalentOver (moduleFamilyProj k)
        (nerve (ReductionPoint X.obj) ◁ s ≫
          pairsAt DModuleTuple.proj (ReductionPoint.diagram (smoothSeparatedFiniteType k).ι) X ≫
            reductionPairs.family (smoothSeparatedFiniteType k))
        (nerveProdMap _ _ ≫ ReductionPoint.crystalFamily X)) :
    ∃ (s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet)
      (l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ DMod (F.obj X)),
      s ≫ (operatorFibre DModuleTuple.proj X).ι = nerveMap (DModuleTuple.single X) ∧
      l ≫ (DMod (F.obj X)).ι = s ≫ Λ X ∧
      IsLocalizationAt (nerveEdges ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj))) l := by
  obtain ⟨Φ, hΦ, he⟩ := hΛ
  have hM := isCoCartesianFibration_moduleFamilyProj (k := k)
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  have := hM.1
  let P := smoothSeparatedFiniteType k
  obtain ⟨s, hs⟩ : ∃ s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶
      (dModuleOver X).toSSet, s ≫ (operatorFibre (DModuleTuple.proj (P := P)) X).ι =
        nerveMap (DModuleTuple.single X) :=
    ⟨Subcomplex.lift _ (range_le_fibre _ _ _ (nerveMap_single_operatorToBase X)),
      Subcomplex.lift_ι _ _⟩
  have hsp : (s ≫ Λ X) ≫ qcohProj (deRham (F.obj X)) = SSet.const (NFin.pt 1) := by
    refine (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (hΦ.proj X)).trans ?_)
    rw [reassoc_of% hs]
    ext d σ
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  let l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ DMod (F.obj X) :=
    Subcomplex.lift (s ≫ Λ X) (range_le_fibre _ _ _ hsp)
  refine ⟨s, l, hs, Subcomplex.lift_ι _ _, ?_⟩
  let v : nerve (ReductionPoint X.obj) ⟶ DGAlgebra k :=
    nerveMap (ReductionPoint.forget X.obj) ≫ resolvedPoints k
  let gQ : (dgPoints (deRham (F.obj X)) : SSet.{u + 1}) ⊗ NFin.{u + 1} ⟶
      DGAlgebra k ⊗ NFin.{u + 1} := dgPoints.algebra (deRham (F.obj X)) ▷ NFin.{u + 1}
  let t := ReductionPoint.toDgPoints (η.app X)
  have ha : t ▷ NFin.{u + 1} ≫ gQ = v ▷ NFin.{u + 1} :=
    (comp_whiskerRight _ _ _).symm.trans
      (congrArg (· ▷ NFin.{u + 1}) (ReductionPoint.toDgPoints_algebra (η.app X)))
  let Γ := coCartesianSectionsProj (moduleFamilyProj k) (v ▷ NFin.{u + 1})
  have hΓ : IsCoCartesianFibration Γ := hM.isCoCartesianFibration_familiesProj
  have hΓQ : IsCoCartesianFibration (coCartesianSectionsProj (moduleFamilyProj k) gQ) :=
    hM.isCoCartesianFibration_familiesProj
  have : InnerFibration Γ := hΓ.1
  have : InnerFibration (coCartesianSectionsProj (moduleFamilyProj k) gQ) := hΓQ.1
  have : Quasicategory (coCartesianSections (moduleFamilyProj k) (v ▷ NFin.{u + 1}) :
      SSet.{u + 1}) := quasicategory_of_innerFibration Γ
  have : LocallyOfFiniteType ((smoothSeparatedFiniteType k).ι.obj X).hom :=
    inferInstanceAs (LocallyOfFiniteType X.obj.hom)
  have : IsSeparated ((smoothSeparatedFiniteType k).ι.obj X).hom :=
    inferInstanceAs (IsSeparated X.obj.hom)
  have hR : InfinityCat.IsEquivalence
      (coCartesianSectionsRestrictTo (moduleFamilyProj k) t ha) :=
    (ReductionPoint.isEquivalence_restrict_of_isUniversalMapTo (η.app X) (hη X)).comp
      (isEquivalence_homOfLE_of_eq ha _)
  have hRo := hR.isEquivalenceOver hΓQ hΓ (coCartesianSectionsRestrictTo_proj t ha)
  have hIo := (isEquivalence_of_isIso (𝟙 (coCartesianSections (moduleFamilyProj k)
    (v ▷ NFin.{u + 1}) : SSet.{u + 1}))).isEquivalenceOver hΓ hΓ (Category.id_comp Γ)
  obtain ⟨φ, hφ, hφf⟩ := exists_isIso_sectionsAt_of_isPullback
    (isPullback_moduleOneProj (k := k)) hM (fst (nerve (ReductionPoint X.obj)) Δ[0] ≫ v)
    (stdSimplex.obj₀Equiv.symm 0) (v ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) (by
      rw [baseAt_fst, baseAt, lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id,
        SSet.comp_const])
  let n := ReductionPoint.crystalPointSections X ≫ φ
  have hq : InnerFibration (moduleOneProj k) :=
    (hM.of_isPullback isPullback_moduleOneProj).1
  have := quasicategory_sectionsOver hq v
  have hn : IsLocalizationAt (nerveEdges ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj))) n :=
    isLocalizationAt_comp_of_isEquivalence hloc (isEquivalence_of_isIso φ)
  have hnf : familyOf (n ≫ (MarkedPair.sectionsAt (moduleFamilyProj k) (v ▷ NFin.{u + 1})
      (NFin.pt.{u + 1} 1)).ι) = nerveProdMap _ _ ≫ ReductionPoint.crystalFamily X := by
    refine Eq.trans ?_ (ReductionPoint.crystalPointSections_sectionFamily X)
    refine Eq.trans ?_ (congrArg (nerve (ReductionPoint X.obj) ◁
      ReductionPoint.crystalPointSections X ≫ ·) hφf)
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalClosed.uncurry_natural_left]
    rfl
  have hfm : AreNaturallyEquivalentOver Γ
      ((s ≫ Λ X) ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) t ha)
      ((n ≫ (MarkedPair.sectionsAt (moduleFamilyProj k) (v ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1)).ι) ≫ 𝟙 _) := by
    rw [Category.comp_id]
    refine areNaturallyEquivalentOver_of_familyOf ?_ ?_
    · exact ((Category.assoc _ _ _).trans ((congrArg ((s ≫ Λ X) ≫ ·) hRo.1).trans hsp)).trans
        ((Category.assoc _ _ _).trans ((congrArg (n ≫ ·) (fibre_ι_comp _ _)).trans
          (SSet.comp_const _ _))).symm
    have e : familyOf ((s ≫ Λ X) ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) t ha) =
        nerve (ReductionPoint X.obj) ◁ s ≫
          pairsAt DModuleTuple.proj (ReductionPoint.diagram P.ι) X ≫
            pairsMap (ReductionPoint.toPointsFamily η) ≫ Φ := by
      refine (familyOf_comp_restrictTo t ha (s ≫ Λ X)).trans ?_
      have e₁ : familyOf (q := moduleFamilyProj k) (g := gQ) (s ≫ Λ X) =
          (dgPoints (deRham (F.obj X)) : SSet.{u + 1}) ◁ s ≫
            pairsOver DModuleTuple.proj (F ⋙ deRhamFunctor k) X ≫ Φ := by
        rw [← hΦ.restrict X, ← MonoidalClosed.uncurry_natural_left]
        exact congrArg MonoidalClosed.uncurry (Category.assoc _ _ _)
      rw [e₁, ← whisker_exchange_assoc]
      exact congrArg (nerve (ReductionPoint X.obj) ◁ s ≫ ·)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ)
          (pairsAt_pairsMap DModuleTuple.proj (ReductionPoint.toPointsFamily η) X).symm).trans
            (Category.assoc _ _ _)))
    refine (congrArg₂ (AreNaturallyEquivalentOver (moduleFamilyProj k)) e hnf).mpr ?_
    exact CatTransfer.areNaturallyEquivalentOver_trans hM
      (CatTransfer.areNaturallyEquivalentOver_comp_left _
        (CatTransfer.areNaturallyEquivalentOver_comp_left _ he)) (hpt s hs)
  exact isLocalizationAt_fibre_of_equivalences hRo hIo hsp hfm (Subcomplex.lift_ι _ _) rfl hn

end DerivedGeometry

end
