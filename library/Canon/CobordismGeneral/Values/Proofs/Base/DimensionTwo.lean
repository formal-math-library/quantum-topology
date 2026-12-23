import Canon.CobordismGeneral.Values.Proofs.Configuration.Classes
import Canon.CobordismGeneral.Values.Proofs.Pairs.PairsForm
import Canon.CobordismLow.DimensionTwo.Proofs

/-!
# Theories in dimension two as pairs

The base of the induction on the values: in dimension two the maps out of the framed bordisms are
the pairs of a map out of those without critical points of the last time and a universal cap over
the boundary that it prescribes.

## Main definitions

* `CobordismGeneral.Values.planeCap s`, `planeCapBoundary s`: the cap and its boundary among
  bordisms with two vectors.

## Main results

* `CobordismGeneral.Values.capClasses_zero`: in two directions the chosen caps are those of the
  low dimension.
* `CobordismGeneral.Values.π₀_mk_planeCap_mem_capClasses`: every theory has a universal cap.
* `CobordismGeneral.Values.isPairsForm_planeCap`: theories are pairs.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord Canon.Bordism CobordismLow
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.Framed
open CobordismLow.DimensionTwo.Generation (noCriticalSub noCriticalSub_le minimumSub minimumSub_le
  saddleSub saddleSub_le birthSub)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (directionSimplices regularSub forgetRegular zeroRegular framesIso)
open CobordismLow.Sites (cornerCap cornerCapBoundary birthZeroOneOld)
open CobordismLow.Local (Sub part capPairs)
open Canon (mapSpace componentsSubcomplex)

noncomputable section

namespace CobordismGeneral.Values

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- In two directions the chosen caps are the universal caps. -/
theorem capClasses_zero (hC : IsSymmetricMonoidalComplete C) :
    capClasses (j := 0) hC = Local.capClasses hC := by
  ext c
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  exact (mk_mem_capClasses_iff (j := 0) hC y).trans
    ⟨fun h ↦ ⟨y, rfl, h⟩, fun ⟨o, e, h⟩ ↦ h.of_π₀_eq
      (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)) e⟩

/-- Forgetting the labels of a labelled bordism without critical points of the last time. -/
def forgetPlane :
    noCriticalSub.toDiagram ⟶ (regularSub (fieldStructure (frameType 2 2))).toDiagram :=
  Sub.lift (noCriticalSub.ι ≫ forgetLabels) _ fun z ↦
    (CobordismLow.Slices.criticalSub_false_eq.le _ z.2 :)

/-- Framings without critical points of the last time, as two vectors. -/
def planeFrames : (regularSub (framingStructure 2)).toDiagram ⟶
    (regularSub (fieldStructure (frameType 2 2))).toDiagram :=
  Sub.lift ((regularSub _).ι ≫ framesIso.hom) _ fun z ↦ z.2

/-- It has an inverse. -/
theorem isIso_planeFrames : IsIso planeFrames :=
  ⟨Sub.lift ((regularSub _).ι ≫ framesIso.inv) _ fun {d L} z ↦
      (congrArg CobordismLow.Slices.IsRegular (CobordismLow.Slices.fst_framesIso_inv z.1)).mpr z.2,
    (cancel_mono (regularSub (framingStructure 2)).ι).1
      (show (regularSub (framingStructure 2)).ι ≫ framesIso.hom ≫ framesIso.inv = _ by
        rw [Iso.hom_inv_id, Category.comp_id, Category.id_comp]),
    (cancel_mono (regularSub (fieldStructure (frameType 2 2))).ι).1
      (show (regularSub (fieldStructure (frameType 2 2))).ι ≫ framesIso.inv ≫ framesIso.hom = _ by
        rw [Iso.inv_hom_id, Category.comp_id, Category.id_comp])⟩

/-- Forgetting labels without critical points is seen as a weak equivalence. -/
theorem isWeakEquivalence_precomp_forgetPlane (hC : IsSymmetricMonoidalComplete C) :
    Canon.IsWeakEquivalence (mapSpace.precomp forgetPlane (Local.model C)) := by
  refine Local.IsLocal.isWeakEquivalence_precomp_of_fibrant (Local.isLocal_of_levelwise fun d ↦ ?_)
    (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC))
    (Local.isTarget_of_isSymmetricMonoidalComplete
      (Local.isSymmetricMonoidalComplete_curry_model hC))
  have h : IsIso (Sub.homOfLE (show noCriticalSub ≤ regularSub (fieldStructure labelType) from
      CobordismLow.Slices.criticalSub_false_eq.le)) :=
    ⟨Sub.homOfLE CobordismLow.Slices.criticalSub_false_eq.ge, rfl, rfl⟩
  have := isIso_planeFrames
  have e : forgetPlane = Sub.homOfLE (show noCriticalSub ≤ regularSub (fieldStructure labelType)
      from CobordismLow.Slices.criticalSub_false_eq.le) ≫ forgetRegular ≫ planeFrames :=
    (cancel_mono (regularSub (fieldStructure (frameType 2 2))).ι).1
      (show noCriticalSub.ι ≫ forgetLabels =
        noCriticalSub.ι ≫ forgetLabels ≫ framesIso.inv ≫ framesIso.hom by
          rw [Iso.inv_hom_id, Category.comp_id])
  rw [e]
  exact (isWeakEquivalence_of_isIso _).comp
    ((CobordismLow.Slices.isWeakEquivalence_forgetRegular_app d).comp
      (isWeakEquivalence_of_isIso _))

/-- The cap among bordisms with two vectors. -/
def planeCap (s : directionSimplices _⦋0⦌) :
    (part Local.pairCorner).toDiagram ⟶ fieldBord (frameType 2 2) :=
  cornerCap s ≫ minimumSub.ι ≫ forgetLabels

/-- The boundary of the cap among bordisms with two vectors and no critical points. -/
def planeCapBoundary (s : directionSimplices _⦋0⦌) :
    (part Local.cornerBoundary).toDiagram ⟶
      (regularSub (fieldStructure (frameType 2 2))).toDiagram :=
  cornerCapBoundary s ≫ forgetPlane

/-- The boundary of the cap is that of the cap. -/
theorem planeCapBoundary_ι (s : directionSimplices _⦋0⦌) :
    planeCapBoundary s ≫ (regularSub (fieldStructure (frameType 2 2))).ι =
      Sub.homOfLE (Local.part_mono Local.cornerBoundary_le) ≫ planeCap s :=
  rfl

/-- **Every map out of the framed bordisms has a universal cap.** -/
theorem π₀_mk_planeCap_mem_capClasses (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (s : directionSimplices _⦋0⦌)
    (y : (mapSpace (fieldBord (frameType 2 2)) (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk ((mapSpace.precomp (planeCap s) (Local.model C)).app (op ⦋0⦌) y) ∈
      capClasses (j := 0) hC := by
  rw [capClasses_zero]
  have h := Local.mk_mem_classesOver_birthZeroOne hC hD
    ((mapSpace.precomp (birthSub.ι ≫ forgetLabels) (Local.model C)).app _ y)
  rw [Local.mk_mem_classesOver, ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp] at h
  have h' : SSet.π₀.mk ((mapSpace.precomp (minimumSub.ι ≫ forgetLabels)
      (Local.model C)).app _ y) ∈ Local.classesOver birthZeroOneOld
        (Local.pointClasses (Local.adjunctionClasses hC) directionSimplices) := by
    rw [Local.mk_mem_classesOver, ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp]
    exact h
  rw [Local.classesOver_birthZeroOneOld hC s, Local.mk_mem_classesOver,
    ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp] at h'
  exact h'

/-- The positively framed point with two vectors, without critical points of the last time. -/
def planePoint :
    ((regularSub (fieldStructure (frameType 2 2))).toDiagram.obj (objectIndex 2)) _⦋0⦌ :=
  (forgetPlane.app (objectIndex 2)).app (op ⦋0⦌) (labelledPoint fun _ ↦ False)

/-- It is the positively framed point. -/
theorem planePoint_ι :
    ((regularSub (fieldStructure (frameType 2 2))).ι.app (objectIndex 2)).app (op ⦋0⦌) planePoint =
      framesPoint :=
  forgetLabels_labelledPoint fun _ ↦ False

/-- Evaluation at the point is a weak equivalence on the pairs with a universal cap. -/
theorem isWeakEquivalence_planePairs (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (s : directionSimplices _⦋0⦌) :
    Canon.IsWeakEquivalence
      ((capPairs (mapSpace.precomp (planeCapBoundary s) (Local.model C))
        (mapSpace.precomp (Sub.homOfLE (Local.part_mono Local.cornerBoundary_le)) (Local.model C))
          (capClasses (j := 0) hC)).ι ≫ pullback.fst _ _ ≫
            mapSpace.precomp (CobordismLow.Slices.elementMap planePoint) (Local.model C)) := by
  rw [capClasses_zero]
  have hF := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have hN := CobordismLow.Slices.isWeakEquivalence_cornerPairs hC hD s
  have := Canon.mapSpace.kanComplex hF (X := noCriticalSub.toDiagram)
  have := Canon.mapSpace.kanComplex hF
    (X := (regularSub (fieldStructure (frameType 2 2))).toDiagram)
  have := Canon.mapSpace.fibration_precomp
    (Sub.homOfLE (Local.part_mono Local.cornerBoundary_le)) hF
  rw [planeCapBoundary, Canon.mapSpace.precomp_comp,
    show CobordismLow.Slices.elementMap planePoint =
      CobordismLow.Slices.elementMap (labelledPoint fun _ ↦ False) ≫ forgetPlane from
      (Local.elementMap_comp _ _).symm, Canon.mapSpace.precomp_comp]
  exact Local.isWeakEquivalence_components_pullback_of_map
    (isWeakEquivalence_precomp_forgetPlane hC) _ _ _ hN

/-- Evaluation at the point is a weak equivalence on maps out of the framed bordisms. -/
theorem isWeakEquivalence_precomp_planePoint (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) : Canon.IsWeakEquivalence (mapSpace.precomp
      (CobordismLow.Slices.elementMap planePoint ≫
        (regularSub (fieldStructure (frameType 2 2))).ι) (Local.model C)) := by
  obtain ⟨E, hE, hEeval⟩ := exists_coreToFieldBord C hC
  have h := ((cobordism_hypothesis_framed_dimension_two_proved C hC).2 hD).2.of_homotopyClass_eq
    hEeval
  rw [← Local.isWeakEquivalence_evalAt_iff, Local.elementMap_comp,
    CobordismLow.Slices.elementMap_app_id, planePoint_ι]
  exact IsWeakEquivalence.of_comp_left hE h

/-- **Theories in dimension two are pairs** of a map out of the bordisms without critical points of
the last time and a universal cap. -/
theorem isPairsForm_planeCap (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (s : directionSimplices _⦋0⦌) :
    IsPairsForm (Z := Local.model C) (planeCapBoundary_ι s) (capClasses (j := 0) hC) :=
  isPairsForm_of_evaluation _ (π₀_mk_planeCap_mem_capClasses hC hD s)
    (CobordismLow.Slices.elementMap planePoint) (isWeakEquivalence_planePairs hC hD s)
    (isWeakEquivalence_precomp_planePoint hC hD)

end CobordismGeneral.Values
