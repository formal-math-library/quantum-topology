import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.DerivedGeometry.BaseChange.Dictionary
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Proofs.CoordinateLocalisation
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.OpenClassicalPoints
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.Proofs.PointsCoverDetection
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.Proofs.FiniteTypeRestriction
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.DescendsSmallModel
import Canon.Lemmas.InfinityCat.DiscreteSpacesEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LocalizationEquivalence
import Canon.Lemmas.InfinityCat.RestrictionDescent
import Canon.Lemmas.InfinityCat.SectionsRestrictionReflects

/-!
# Crystals on an affine open with étale coordinates localise complexes over the operators

Let the functions on an affine open of a smooth scheme have étale coordinates. The classical
points of the scheme in the open are the points of finite type of the functions, so the crystals
of the complexes over their operators give a localisation at quasi-isomorphisms with values in the
sections of modules over these points. A map to the sections over all classical points restricts,
up to equivalence, to it through a functor to the complexes as soon as the families agree.

## Main results

* `InfinityCat.MarkedPair.areNaturallyEquivalent_of_sectionFamily`;
* `DerivedGeometry.SmoothCrystals.exists_affinePart_localisation`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityFoundations CobordismGeneral.Localisation AlgebraicGeometry MarkedPair

noncomputable section

namespace InfinityCat.MarkedPair

variable {E S K L : SSet.{u}} [Quasicategory S] {q : E ⟶ S} [InnerFibration q] {v : K ⟶ S}

/-- Maps to the sections over a map are naturally equivalent when their families are, over the
base. -/
theorem areNaturallyEquivalent_of_sectionFamily {f f' : L ⟶ sectionsOver q v}
    (h : AreNaturallyEquivalentOver q
      (K ◁ f ≫ sectionFamily q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0))
      (K ◁ f' ≫ sectionFamily q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0))) :
    AreNaturallyEquivalent f f' := by
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let g : K ⊗ (Δ[0] : SSet.{u}) ⟶ S := fst _ _ ≫ v
  have := isIso_fibre_ι_point (coCartesianSectionsProj q g) pt
  rw [← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left] at h
  have he := areNaturallyEquivalentOver_of_familyOf (f := f ≫ (sectionsAt q g pt).ι)
    (f' := f' ≫ (sectionsAt q g pt).ι)
    (by simp only [Category.assoc, fibre_ι_comp, SSet.comp_const]) h
  have hc := he.areNaturallyEquivalent.comp_right (inv (sectionsAt q g pt).ι)
  simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using hc

omit [Quasicategory S] [InnerFibration q] in
/-- The family of a map to sections followed by a restriction. -/
theorem whiskerLeft_comp_restriction_family {C : SSet.{u}} {u' : C ⟶ S} {Z : SSet.{u}}
    (f : L ⟶ sectionsOver q v) (r : C ⟶ K) (h : r ≫ v = u') (θ : E ⟶ Z) :
    C ◁ (f ≫ restriction q r h) ≫
        sectionFamily q (fst C Δ[0] ≫ u') (stdSimplex.obj₀Equiv.symm 0) ≫ θ =
      r ▷ L ≫ K ◁ f ≫ sectionFamily q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0) ≫ θ := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% restriction_family r h,
    whisker_exchange_assoc]

end InfinityCat.MarkedPair

namespace DerivedGeometry.SmoothCrystals

open ReductionPoint (landsInPart)

attribute [local instance] functionsModule sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {σ : Type u} [Finite σ] {W : X.left.Opens} [Algebra (MvPolynomial σ k) Γ(X.left, W)]
  [IsScalarTower k (MvPolynomial σ k) Γ(X.left, W)]
  [Algebra.FormallyEtale (MvPolynomial σ k) Γ(X.left, W)]

include σ in
/-- **Crystals on an affine open with étale coordinates localise complexes over the operators**,
and a map to the sections over all classical points restricts to them along a functor when the
families agree at the points of finite type of the functions. -/
theorem exists_affinePart_localisation (hW : IsAffineOpen W) {A : Type (u + 1)} [Category.{u} A]
    (T : A ⥤ CochainComplex (ModuleCat.{u} (differentialOperators k Γ(X.left, W))) ℤ)
    (Ψ : nerve A ⟶ sectionsOver (moduleOneProj k)
      (nerveMap (ReductionPoint.forget X) ≫ resolvedPoints k))
    (hΨ :
      haveI := smooth_functions (k := k) hW
      AreNaturallyEquivalentOver (moduleFamilyProj k)
      (nerveMap (ClassicalPoint.toReductionPoint (openPoint hW)) ▷ _ ≫ _ ◁ Ψ ≫
        sectionFamily (moduleOneProj k)
          (fst _ Δ[0] ≫ nerveMap (ReductionPoint.forget X) ≫ resolvedPoints k)
          (stdSimplex.obj₀Equiv.symm 0) ≫
        (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι)
      (nerveMap (finiteTypePoints k Γ(X.left, W)).ι ▷ _ ≫ _ ◁ nerveMap T ≫ PointModels.pointPairs ≫
        (PointModels.standard k Γ(X.left, W)).resolvedComparison)) :
    ∃ c : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k Γ(X.left, W))) ℤ) ⟶
        sectionsOver (moduleOneProj k)
          ((landsInPart W).ι ≫ nerveMap (ReductionPoint.forget X) ≫ resolvedPoints k),
      IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
        (ModuleCat.{u} (differentialOperators k Γ(X.left, W))) (ComplexShape.up ℤ))) c ∧
      NatEquiv (Ψ ≫ restriction (moduleOneProj k) (landsInPart W).ι rfl) (nerveMap T ≫ c) := by
  have := smooth_functions (k := k) hW
  let R := Γ(X.left, W)
  let Q := PointModels.standard k R
  have hQ : Q.IsResolved := PointModels.isResolved_standard k R
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have : Quasicategory (Δ[0] : SSet.{u + 1}) := HomInitial.quasicategory_point.{u + 1}
  have hM := isCoCartesianFibration_moduleFamilyProj (k := k)
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := hM.1
  have := hq.1
  let θ := (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι
  obtain ⟨φ, hφ, hφf⟩ := exists_isIso_sectionsAt_of_isPullback
    (isPullback_moduleOneProj (k := k)) hM (fst _ Δ[0] ≫ Q.pointAlgebras)
    (stdSimplex.obj₀Equiv.symm 0) (Q.pointAlgebras ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) (by
      rw [baseAt_fst, baseAt, lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id,
        SSet.comp_const])
  let c₀ : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) ⟶
      sectionsOver (moduleOneProj k) Q.pointAlgebras := PointModels.crystalSections hQ ≫ inv φ
  have hc₀ : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
      (ModuleCat.{u} (differentialOperators k R)) (ComplexShape.up ℤ))) c₀ := by
    have := quasicategory_sectionsOver hq.1 Q.pointAlgebras
    have := quasicategory_sectionsAt (q := moduleFamilyProj k)
      (g := Q.pointAlgebras ▷ NFin.{u + 1}) (t := NFin.pt.{u + 1} 1) hM.1
    exact isLocalizationAt_comp_of_isEquivalence
      (PointModels.isLocalizationAt_crystalSections_of_formallyEtale σ hQ)
      (isEquivalence_of_isIso (asIso φ).inv)
  have hc₀f : nerve (ClassicalPoint k R) ◁ c₀ ≫ sectionFamily (moduleOneProj k)
      (fst _ Δ[0] ≫ Q.pointAlgebras) (stdSimplex.obj₀Equiv.symm 0) ≫ θ =
        PointModels.pointPairs ≫ Q.resolvedComparison := by
    rw [← hφf, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, ← MonoidalClosed.uncurry_natural_left, PointModels.crystalSections,
      Subcomplex.lift_ι_assoc]
    exact (PointModels.exists_crystalTuples hQ).choose_spec.1
  have hFT : Descends (moduleOneProj k) Q.pointAlgebras (nerveMap (finiteTypePoints k R).ι) :=
    descends_of_isEquivalence_coCartesianSectionsRestrict hq.1 _ _
      (isRightCofinal_finiteTypeInclusion.isEquivalence_coCartesianSectionsRestrict hq _)
  have := isEquivalence_toLandsIn hW
  have : IsIso (nerveToFull (ReductionPoint.landsIn (X := X) W)) :=
    ⟨fullToNerve _, nerveToFull_fullToNerve _, fullToNerve_nerveToFull _⟩
  have : Quasicategory (landsInPart W : SSet.{u + 1}) :=
    (isEquivalence_of_isIso (asIso (nerveToFull (ReductionPoint.landsIn (X := X) W))).inv).1
  let a : (nerve (finiteTypePoints k R).FullSubcategory : SSet.{u + 1}) ⟶
      (landsInPart W : SSet.{u + 1}) :=
    nerveMap (toLandsIn hW) ≫ nerveToFull (ReductionPoint.landsIn W)
  have ha : InfinityCat.IsEquivalence a :=
    (isEquivalence_nerveMap_of_isEquivalence (toLandsIn hW)).comp (isEquivalence_of_isIso _)
  have hcomp : (a ≫ (landsInPart W).ι) ≫
      nerveMap (ReductionPoint.forget X) ≫ resolvedPoints k =
        nerveMap (finiteTypePoints k R).ι ≫ Q.pointAlgebras :=
    ClassicalPoint.nerveMap_toReductionPoint_forget (openPoint hW)
  let c₁ := c₀ ≫ restriction (moduleOneProj k) (nerveMap (finiteTypePoints k R).ι)
    (rfl : _ ≫ Q.pointAlgebras = _)
  let rP := restriction (moduleOneProj k) a
    (((Category.assoc _ _ _).symm.trans hcomp) :
      a ≫ (landsInPart W).ι ≫ nerveMap (ReductionPoint.forget X) ≫
        resolvedPoints k = _)
  have hrP : InfinityCat.IsEquivalence rP := (descends_iff_isEquivalence _).1
    (descends_of_isEquivalence hq _ ha)
  have hsq : AreNaturallyEquivalent
      ((Ψ ≫ restriction (moduleOneProj k) (landsInPart W).ι rfl) ≫ rP) (nerveMap T ≫ c₁) := by
    refine areNaturallyEquivalent_of_sectionFamily ?_
    have := innerFibration_moduleFamilyProj k
    refine areNaturallyEquivalentOver_of_isPullback isPullback_moduleOneProj hM ?_ ?_
    · simp only [Category.assoc, MarkedPair.sectionFamily_comp, whiskerLeft_fst_assoc]
    simp only [c₁, rP, Category.assoc]
    convert hΨ using 1
    · rw [restriction_comp]
      exact whiskerLeft_comp_restriction_family Ψ _ _ _
    · rw [← Category.assoc (nerveMap T)]
      refine (whiskerLeft_comp_restriction_family (nerveMap T ≫ c₀) _ _ _).trans ?_
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hc₀f]
  obtain ⟨hd, hs, G, h₁, h₂⟩ := id hrP
  refine ⟨c₁ ≫ G, isLocalizationAt_comp_of_isEquivalence
    (isLocalizationAt_comp_of_isEquivalence hc₀
      ((descends_iff_isEquivalence _).1 hFT)) ⟨hs, hd, rP, h₂.symm, h₁.symm⟩, ?_⟩
  have e := (h₁.comp_left (Ψ ≫ restriction (moduleOneProj k) (landsInPart W).ι rfl)).trans
    (by simpa only [Category.assoc] using hsq.comp_right G)
  have := hd
  refine natEquiv_of_areNaturallyEquivalent ?_
  simpa only [Category.comp_id, Category.assoc] using e

end DerivedGeometry.SmoothCrystals

end
