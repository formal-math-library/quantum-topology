import Canon.DerivedGeometry.ExteriorProduct
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.InertMaps
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.OriginComparison
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.EvalRestrict
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.TrivialCoaction
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.VectorSpaces.Inverse
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.MappingPrestack.PointValues
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.InfinityCat.CatTransfer.OverFactor
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.FamilyTransportUnique
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.SatakeTheory.RankOne.NerveFunctors
import Mathlib.Algebra.Category.CommAlgCat.Monoidal

/-!
# Sheaves pulled back from the point, as sections of trivial representations

A complex of vector spaces gives a sheaf on the point, whose pullback to a prestack under the
classifying prestack restricts to sections over the trivial torsors.  These are the sections of
the complex with trivial coaction: both are restricted from coCartesian sections over the
commutative algebras, and those are determined by their values at the field, which is initial.

## Main results

* `DerivedGeometry.ComoduleTuple.areNaturallyEquivalentOver_toBaseSections`: over algebras.
* `DerivedGeometry.ComoduleTuple.areNaturallyEquivalentOver_pullback_toPoint`: over trivial
  torsors, for the pullback along the map to the point.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- As dg points of the point, the resolutions of commutative algebras keep their algebras. -/
theorem resolvedPoints_pointSection_algebra :
    (resolvedPoints k ≫ Prestack.pointOfAlgebra) ▷ NFin.{u + 1} ≫
        Prestack.dgPoints.algebra (Prestack.point k) ▷ NFin.{u + 1} =
      resolvedPoints k ▷ NFin.{u + 1} := by
  rw [← comp_whiskerRight, Category.assoc]
  congr 1

namespace ComoduleTuple

open TrivialTorsors

variable (k) in
/-- A tuple of complexes of vector spaces maps onto the models of it with trivial coactions. -/
def trivialModelsMap (H : Type u) [CommRing H] [HopfAlgebra k H] :
    𝟭 (SemifreeOperators (groundAlgebra k)) ⟶ SemifreeOperators.toComoduleTuple k ⋙
      restrict (Bialgebra.unitBialgHom k H) ⋙ models k H :=
  modelUnit k ≫ Functor.whiskerLeft (SemifreeOperators.toComoduleTuple k)
    (restrictModelsIso (Bialgebra.unitBialgHom k H)).inv

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

omit [CharZero k] in
/-- The maps onto the models are isomorphisms. -/
theorem isIso_trivialModelsMap_app (X : SemifreeOperators (groundAlgebra k)) :
    IsIso ((trivialModelsMap k H).app X) := by
  have : IsIso ((modelUnit k).app X) :=
    ⟨⟨ofModels ((SemifreeOperators.toComoduleTuple k).obj X), rfl⟩,
      Subtype.ext (modelIso ((SemifreeOperators.toComoduleTuple k).obj X)).hom_inv_id,
      Subtype.ext (modelIso ((SemifreeOperators.toComoduleTuple k).obj X)).inv_hom_id⟩
  rw [trivialModelsMap, NatTrans.comp_app]
  infer_instance

/-- **Trivial coactions over algebras.** The sections over algebras of complexes of vector spaces
with trivial coaction are the restrictions of the sheaves on the point of these complexes. -/
theorem areNaturallyEquivalentOver_toBaseSections
    {E : (Vect k : SSet.{u + 1}) ⟶ Prestack.QCohTensor (Prestack.point k)}
    (hE : AreNaturallyEquivalentOver (vectProj k)
      (E ≫ Prestack.evaluation (Prestack.point k) (Prestack.groundPoint k)) (𝟙 _)) :
    AreNaturallyEquivalentOver
      (coCartesianSectionsProj (moduleFamilyProj k) (resolvedPoints k ▷ NFin.{u + 1}))
      (constantForms (groundSemifree k) ≫ E ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k)
        (g := Prestack.dgPoints.algebra (Prestack.point k) ▷ NFin.{u + 1})
        (resolvedPoints k ≫ Prestack.pointOfAlgebra) resolvedPoints_pointSection_algebra)
      (nerveMap (SemifreeOperators.toComoduleTuple k) ≫ toBaseSections k H) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hM := (isCoCartesianFamily_moduleFamilyProj k).1
  have := hM.1
  let p₀ := coCartesianSectionsProj (moduleFamilyProj k) (resolvedPoints k ▷ NFin.{u + 1})
  let Q := algebraVertex (resolvedGround k)
  have hp : IsCoCartesianFibration p₀ := hM.isCoCartesianFibration_familiesProj
  have hQ : IsCoCartesianFibration (modProj Q) := hM.of_isPullback (Prestack.isPullback_mod Q)
  have := hp.1
  have := hQ.1
  have : Quasicategory (Mod Q : SSet.{u + 1}) := quasicategory_of_innerFibration (modProj Q)
  -- evaluation at the field is an equivalence over the positions
  let v : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm (CommAlgCat.of k k)
  have hv : IsStronglyInitial v := fun n σ hσ =>
    nerve_boundary_extension_of_isInitial CommAlgCat.isInitialSelf n σ hσ
  have hvQ : (resolvedPoints k).app (op ⦋0⦌) v = Q :=
    congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)
  have hg : lift (SSet.const v) (𝟙 NFin.{u + 1}) ≫ resolvedPoints k ▷ NFin.{u + 1} =
      lift (SSet.const Q) (𝟙 _) := by
    rw [lift_whiskerRight, SSet.const_comp, hvQ]
  obtain ⟨e, heπ, het, her⟩ := hM.exists_evaluation_trivialFibration_of_isStronglyInitial hv
    (hg ▸ Prestack.isPullback_mod Q)
  replace het : e ≫ (Mod Q).ι = coCartesianSectionsEval (moduleFamilyProj k)
      (resolvedPoints k ▷ NFin.{u + 1}) v := het
  have : Quasicategory (coCartesianSections (moduleFamilyProj k)
      (resolvedPoints k ▷ NFin.{u + 1}) : SSet.{u + 1}) := quasicategory_of_innerFibration p₀
  have he : IsEquivalenceOver p₀ (modProj Q) e :=
    (isEquivalence_of_trivialFibration e fun n =>
      her _ (MorphismProperty.monomorphisms.infer_property _)).isEquivalenceOver hp hQ heπ
  refine CatTransfer.areNaturallyEquivalentOver_of_comp hp hQ he ?_
  -- the values at the field
  obtain ⟨B, hBa, hBm, -, hB⟩ := exists_originComparison k H
  have hbase : toBaseSections k H ≫ e =
      nerveMap (restrict (Bialgebra.unitBialgHom k H)) ≫ toSections k H ≫ sectionsValue k H := by
    rw [toBaseSections, Category.assoc, Category.assoc]
    refine congrArg (fun z => nerveMap _ ≫ toSections k H ≫ z) ?_
    refine (cancel_mono (Mod Q).ι).1 ?_
    rw [Category.assoc, het]
    exact (coCartesianSectionsRestrictTo_comp_eval (moduleFamilyProj k)
      (g := resolutionsMap k H ▷ NFin.{u + 1}) (nerveMap (ofBase k H)) _ v).trans
        (Subcomplex.lift_ι _ _).symm
  let L := coCartesianSectionsRestrictTo (moduleFamilyProj k)
    (g := Prestack.dgPoints.algebra (Prestack.point k) ▷ NFin.{u + 1})
    (resolvedPoints k ≫ Prestack.pointOfAlgebra) resolvedPoints_pointSection_algebra
  have hL : (L ≫ e) ≫ (Mod Q).ι = coCartesianSectionsEval (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (Prestack.point k) ▷ NFin.{u + 1})
      (Prestack.pointOfAlgebra.app _ Q) := by
    rw [Category.assoc, het, ← hvQ]
    exact coCartesianSectionsRestrict_comp_eval (moduleFamilyProj k) _
      (resolvedPoints k ≫ Prestack.pointOfAlgebra) v
  let f := algebraEdge (R := groundSemifree k) (S := resolvedGround k) (toResolvedGround k)
  have hev : AreNaturallyEquivalentOver (modProj Q)
      (Prestack.evaluation (Prestack.point k) (Prestack.groundPoint k) ≫ B) (L ≫ e) :=
    (show IsCoCartesianFibration (lift (moduleFamilyToAlgebra k) (moduleFamilyToNFin k))
      from hM).areNaturallyEquivalentOver_eval_edge
        (a := Prestack.dgPoints.algebra (Prestack.point k)) (f.map Prestack.pointOfAlgebra)
        (f := f) rfl hBa hBm (Subcomplex.lift_ι _ _) hL
  let cF := constantForms (groundSemifree k)
  have hl : AreNaturallyEquivalentOver (modProj Q) ((cF ≫ E ≫ L) ≫ e) (cF ≫ B) := by
    have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left (cF ≫ E) hev
    have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left cF
      (CatTransfer.areNaturallyEquivalentOver_comp_right B hBm.1 hE)
    simp only [Category.assoc, Category.id_comp] at h₁ h₂ ⊢
    exact CatTransfer.areNaturallyEquivalentOver_trans hQ
      (CatTransfer.areNaturallyEquivalentOver_symm hQ h₁) h₂
  have hr : AreNaturallyEquivalentOver (modProj Q)
      ((nerveMap (SemifreeOperators.toComoduleTuple k) ≫ toBaseSections k H) ≫ e) (cF ≫ B) := by
    have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left
      (nerveMap (SemifreeOperators.toComoduleTuple k ⋙ restrict (Bialgebra.unitBialgHom k H))) hB
    rw [Category.assoc, hbase, ← SatakeTheory.RankOne.nerveMap_comp_assoc]
    refine CatTransfer.areNaturallyEquivalentOver_trans hQ h₁
      (CatTransfer.areNaturallyEquivalentOver_symm hQ ?_)
    let η := trivialModelsMap k H
    have hη : IsInvertibleTransformation (nerveHomotopy η) :=
      (isInvertibleTransformation_nerveHomotopy_iff η).2 isIso_trivialModelsMap_app
    let P := SemifreeOperators.toFinPtd (groundAlgebra k)
    have hI : ∀ X, P.map (η.app X) = 𝟙 (P.obj X) := fun X =>
      (Category.id_comp _).trans (Category.id_comp _)
    have hmap : ∀ {X Y} (F : X ⟶ Y), P.map ((SemifreeOperators.toComoduleTuple k ⋙
        restrict (Bialgebra.unitBialgHom k H) ⋙ models k H).map F) = P.map F := fun F =>
      (Category.id_comp _).trans (Category.comp_id _)
    have hfun : transformationFunctor η ⋙ P =
        CategoryTheory.Prod.snd (Fin 2) (SemifreeOperators (groundAlgebra k)) ⋙ P := by
      refine CategoryTheory.Functor.hext (fun ⟨b, i⟩ => by fin_cases b <;> rfl) ?_
      rintro ⟨b, i⟩ ⟨b', i'⟩ ⟨g, F⟩
      have hle := leOfHom g
      obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
      fin_cases b <;> fin_cases b'
      · exact heq_of_eq (congrArg P.map (Category.id_comp _))
      · exact heq_of_eq ((P.map_comp (η.app i) _).trans
          ((congrArg₂ (· ≫ ·) (hI i) (hmap F)).trans (Category.id_comp _)))
      · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
      · exact heq_of_eq ((congrArg P.map (Category.id_comp _)).trans (hmap F))
    have hpos : nerveHomotopy η ≫ SemifreeOperators.toNFin (groundAlgebra k) =
        fst _ _ ≫ SemifreeOperators.toNFin (groundAlgebra k) := by
      ext d ⟨σ, t⟩
      exact congrArg ((SimplexCategory.toCat.map
        (stdSimplex.objEquiv t)).toFunctor.prod' σ ⋙ ·) hfun
    refine areNaturallyEquivalentOver_of_transformation (nerveHomotopy η ≫ cF ≫ B) ?_ ?_ ?_
      fun x => ?_
    · rw [ι₀_nerveHomotopy_assoc]
      rfl
    · rw [ι₁_nerveHomotopy_assoc]
      rfl
    · have hcF : cF ≫ B ≫ modProj Q = SemifreeOperators.toNFin (groundAlgebra k) :=
        (congrArg (cF ≫ ·) hBm.1).trans (constantForms_comp_toNFin (groundSemifree k))
      simp only [Category.assoc]
      rw [hcF, hpos]
    · refine isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map (cF ≫ B)) ?_ ((hη x).map _)
      change (cF ≫ B).app _ _ = SSet.yonedaEquiv _
      exact ((congrArg SSet.yonedaEquiv (Category.assoc (lift (SSet.const x) (𝟙 Δ[1]))
        (nerveHomotopy η) (cF ≫ B)).symm).trans (SSet.yonedaEquiv_comp _ _)).symm
  exact CatTransfer.areNaturallyEquivalentOver_trans hQ hl
    (CatTransfer.areNaturallyEquivalentOver_symm hQ hr)

/-- **The map to the point.** Let `E` be a section over pointed finite sets of the value at the
ground ring on sheaves on the point.  Pulled back to a prestack with trivial torsor points `s` and
restricted to the trivial torsors, the sheaf of a complex of vector spaces is the section of that
complex with trivial coaction. -/
theorem areNaturallyEquivalentOver_pullback_toPoint {Z : Prestack k}
    (s : nerve (TrivialTorsors k H) ⟶ (Prestack.dgPoints Z : SSet.{u + 1}))
    (hs : s ≫ Prestack.dgPoints.algebra Z = resolutionsMap k H)
    {E : (Vect k : SSet.{u + 1}) ⟶ Prestack.QCohTensor (Prestack.point k)}
    (hE : AreNaturallyEquivalentOver (vectProj k)
      (E ≫ Prestack.evaluation (Prestack.point k) (Prestack.groundPoint k)) (𝟙 _)) :
    AreNaturallyEquivalentOver (sectionsProj k H)
      (constantForms (groundSemifree k) ≫ E ≫ Prestack.pullback (Prestack.toPoint Z) ≫
        coCartesianSectionsRestrictTo (moduleFamilyProj k) s
          ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ NFin.{u + 1}) hs)))
      (nerveMap (SemifreeOperators.toComoduleTuple k ⋙
        restrict (Bialgebra.unitBialgHom k H)) ≫ toSections k H) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hM := (isCoCartesianFamily_moduleFamilyProj k).1
  have : InnerFibration (sectionsProj k H) := hM.isCoCartesianFibration_familiesProj.1
  let R₀ := coCartesianSectionsRestrictTo (moduleFamilyProj k)
    (g := resolvedPoints k ▷ NFin.{u + 1}) (g₁ := resolutionsMap k H ▷ NFin.{u + 1})
    (nerveMap (toBase k H))
    ((comp_whiskerRight _ _ _).symm.trans
      (congrArg (· ▷ NFin.{u + 1}) (resolutionsMap_eq (H := H)).symm))
  have key : s ≫ Prestack.dgPointsMap (Prestack.toPoint Z) =
      nerveMap (toBase k H) ≫ resolvedPoints k ≫ Prestack.pointOfAlgebra := by
    have h : ∀ {W : SSet.{u + 1}} (a : W ⟶ Prestack.dgPoints (Prestack.point k)),
        a = (a ≫ Prestack.dgPoints.algebra (Prestack.point k)) ≫ Prestack.pointOfAlgebra := by
      intro W a
      refine (cancel_mono (Prestack.dgPoints (Prestack.point k)).ι).1 ?_
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
      exact Prod.ext (a.app d x).2 rfl
    rw [h (s ≫ Prestack.dgPointsMap (Prestack.toPoint Z)), Category.assoc s,
      Prestack.dgPointsMap_algebra, hs, resolutionsMap_eq, Category.assoc]
  have hR : Prestack.pullback (Prestack.toPoint Z) ≫
        coCartesianSectionsRestrictTo (moduleFamilyProj k) s
          ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ NFin.{u + 1}) hs)) =
      coCartesianSectionsRestrictTo (moduleFamilyProj k)
        (g := Prestack.dgPoints.algebra (Prestack.point k) ▷ NFin.{u + 1})
        (resolvedPoints k ≫ Prestack.pointOfAlgebra) resolvedPoints_pointSection_algebra ≫ R₀ := by
    change coCartesianSectionsRestrictTo (moduleFamilyProj k)
      (g := Prestack.dgPoints.algebra (Prestack.point k) ▷ NFin.{u + 1})
      (g₁ := Prestack.dgPoints.algebra Z ▷ NFin.{u + 1})
      (Prestack.dgPointsMap (Prestack.toPoint Z))
      ((comp_whiskerRight _ _ _).symm.trans
        (congrArg (· ▷ NFin.{u + 1}) (Prestack.dgPointsMap_algebra _))) ≫ _ = _
    exact coCartesianSectionsRestrictTo_square key _ _ _ _
  have h := CatTransfer.areNaturallyEquivalentOver_comp_right R₀
    (coCartesianSectionsRestrictTo_proj _ _)
    (areNaturallyEquivalentOver_toBaseSections (H := H) hE)
  refine (congrArg₂ (AreNaturallyEquivalentOver (sectionsProj k H)) ?_ ?_).mp h
  · exact (Category.assoc _ _ _).trans (congrArg (constantForms (groundSemifree k) ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (E ≫ ·) hR.symm)))
  · exact (Category.assoc _ _ _).trans
      ((congrArg (nerveMap (SemifreeOperators.toComoduleTuple k) ≫ ·)
        (toSections_trivial k H)).trans (SatakeTheory.RankOne.nerveMap_comp_assoc
          (SemifreeOperators.toComoduleTuple k) (restrict (Bialgebra.unitBialgHom k H))
          (toSections k H)).symm)

end ComoduleTuple

end DerivedGeometry
