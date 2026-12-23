import Canon.CobordismGeneral.Assembly.Proofs.Composition
import Canon.CobordismGeneral.Slices.Proofs.LabelledPoint
import Canon.CobordismGeneral.Values.Proofs.Pairs.PairsForm

/-!
# Theories as pairs, in one dimension

The invariant of the induction on the dimension: framed theories are the pairs of a theory on the
bordisms without critical points of the last time and a chosen cap over the boundary which it
prescribes. It follows from evaluation at the point, from evaluation on the pairs and from the
fact that every map puts the chosen components on the first family of pairs.

## Main definitions

* `CobordismGeneral.Assembly.forgetFirst n`: the first class of the filtration among the framed
  bordisms without critical points.
* `CobordismGeneral.Assembly.frameCap cap`, `frameCapBoundary v`: a cap and its boundary with the
  labels forgotten.
* `CobordismGeneral.Assembly.regularPoint n`: the point among these bordisms.

## Main results

* `CobordismGeneral.Assembly.π₀_mk_frameCap_mem`: every theory has a chosen cap.
* `CobordismGeneral.Assembly.isWeakEquivalence_framePairs`: evaluation on the unlabelled pairs.
* `CobordismGeneral.Assembly.isPairsForm_of_generators`: theories are pairs.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord
  Canon.Bordism HomotopicalAlgebra CobordismLow CobordismLow.Local
open CobordismLow.Slices (regularSub continuousPoint_mem_regularSub)
open Canon (mapSpace componentsSubcomplex)
open CobordismGeneral.Generation (filtration monotone_filtration filtration_zero_eq)
open CobordismGeneral.Slices (forgetRegular labelledPoint)
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismGeneral.Assembly

variable {n : ℕ}

/-- The bordisms of the first class of the filtration, with their labels forgotten. -/
def forgetFirst (n : ℕ) :
    (filtration n 0).toDiagram ⟶
      (regularSub (fieldStructure (frameType (n + 1) (n + 1)))).toDiagram :=
  Sub.lift ((filtration n 0).ι ≫ forgetLabels (n + 1)) _ fun z ↦
    (filtration_zero_eq.le _ z.2 :)

/-- Forgetting the labels of the first class is seen as a weak equivalence. -/
theorem isLocal_forgetFirst : IsLocal (forgetFirst n) := by
  have : IsIso (Sub.homOfLE (filtration_zero_eq (n := n)).le) :=
    ⟨Sub.homOfLE filtration_zero_eq.ge, rfl, rfl⟩
  let φ : (regularSub (framingStructure (n + 1))).toDiagram ⟶
      (regularSub (fieldStructure (frameType (n + 1) (n + 1)))).toDiagram :=
    Sub.lift ((regularSub _).ι ≫ (framesIso (n + 1)).hom) _ fun z ↦ z.2
  have : IsIso φ :=
    ⟨Sub.lift ((regularSub _).ι ≫ (framesIso (n + 1)).inv) _ fun {d L} z ↦
        (congrArg CobordismLow.Slices.IsRegular
          (CobordismGeneral.Slices.fst_framesIso_inv z.1)).mpr z.2,
      (cancel_mono (regularSub (framingStructure (n + 1))).ι).1
        ((congrArg ((regularSub _).ι ≫ ·) (framesIso (n + 1)).hom_inv_id).trans
          (Category.comp_id _)),
      (cancel_mono (regularSub (fieldStructure (frameType (n + 1) (n + 1)))).ι).1
        ((congrArg ((regularSub _).ι ≫ ·) (framesIso (n + 1)).inv_hom_id).trans
          (Category.comp_id _))⟩
  have e : forgetFirst n = Sub.homOfLE filtration_zero_eq.le ≫ forgetRegular n ≫ φ :=
    (cancel_mono (regularSub (fieldStructure (frameType (n + 1) (n + 1)))).ι).1
      ((congrArg (((filtration n 0).ι ≫ forgetLabels (n + 1)) ≫ ·)
        (framesIso (n + 1)).inv_hom_id).trans (Category.comp_id _)).symm
  rw [e]
  exact (isLocal_of_isIso _).comp
    (CobordismGeneral.Slices.isLocal_forgetRegular.comp (isLocal_of_isIso φ))

/-- The point with its standard framing, among the bordisms without critical points. -/
def regularPoint (n : ℕ) :
    ((regularSub (fieldStructure (frameType (n + 1) (n + 1)))).toDiagram.obj
      (objectIndex (n + 1))) _⦋0⦌ :=
  ⟨framesPoint (n + 1), continuousPoint_mem_regularSub n⟩

/-- Forgetting the labels sends the labelled point to the point. -/
theorem forgetFirst_labelledPoint :
    ((forgetFirst n).app (objectIndex (n + 1))).app (op ⦋0⦌) (labelledPoint n) =
      regularPoint n :=
  Subtype.ext (CobordismGeneral.Slices.forgetLabels_labelledPoint n)

variable {O B : Diagram (n + 1)}

/-- A cap among the minima, with the labels forgotten. -/
def frameCap (cap : B ⟶ (filtration n 1).toDiagram) :
    B ⟶ fieldBord (frameType (n + 1) (n + 1)) :=
  cap ≫ (filtration n 1).ι ≫ forgetLabels (n + 1)

/-- The boundary of a cap, with the labels forgotten. -/
def frameCapBoundary (v : O ⟶ (filtration n 0).toDiagram) :
    O ⟶ (regularSub (fieldStructure (frameType (n + 1) (n + 1)))).toDiagram :=
  v ≫ forgetFirst n

variable {v : O ⟶ (filtration n 0).toDiagram} {i : O ⟶ B} {cap : B ⟶ (filtration n 1).toDiagram}

/-- The boundary without labels is that of the cap without labels. -/
theorem frameCapBoundary_ι
    (h : v ≫ Sub.homOfLE (monotone_filtration (Nat.zero_le 1)) = i ≫ cap) :
    frameCapBoundary v ≫ (regularSub (fieldStructure (frameType (n + 1) (n + 1)))).ι =
      i ≫ frameCap cap := by
  rw [frameCap, ← Category.assoc, ← h]
  rfl

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)} {O₀ : Diagram (n + 1)}
  {S₀ : SSet.{0}} {w : O₀ ⋙ tensorRight S₀ ⟶ (filtration n 1).toDiagram}
  {U : Set (SSet.π₀ (mapSpace B (model C)))} {T₀ : Set (SSet.π₀ (mapSpace O₀ (model C)))}

/-- **Every theory has a chosen cap**, when the first family sees the chosen caps and every map
is forced into the chosen components on it. -/
theorem π₀_mk_frameCap_mem
    (hclasses : classesOver w (pointClasses T₀ S₀) = classesOver cap U)
    (hforced : ∀ z : (mapSpace (filtration n 2).toDiagram (model C)) _⦋0⦌,
      SSet.π₀.mk z ∈ classesOver (w ≫ Sub.homOfLE (monotone_filtration (Nat.le_succ 1)))
        (pointClasses T₀ S₀))
    (y : (mapSpace (fieldBord (frameType (n + 1) (n + 1))) (model C)) _⦋0⦌) :
    SSet.π₀.mk ((mapSpace.precomp (frameCap cap) (model C)).app (op ⦋0⦌) y) ∈ U := by
  have h := hforced ((mapSpace.precomp
    ((filtration n 2).ι ≫ forgetLabels (n + 1)) (model C)).app _ y)
  rw [classesOver_comp, hclasses, ← classesOver_comp, mk_mem_classesOver,
    ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp] at h
  exact h

/-- Evaluation at the point on the pairs with forgotten labels. -/
theorem isWeakEquivalence_framePairs (hC : IsSymmetricMonoidalComplete C) [Mono i]
    (hbase : Canon.IsWeakEquivalence
      ((componentsSubcomplex (pullback (mapSpace.precomp v (model C))
        (mapSpace.precomp i (model C))) (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U)).ι ≫
        pullback.fst _ _ ≫ mapSpace.precomp (Slices.elementMap (labelledPoint n)) (model C))) :
    Canon.IsWeakEquivalence
      ((capPairs (mapSpace.precomp (frameCapBoundary v) (model C))
        (mapSpace.precomp i (model C)) U).ι ≫ pullback.fst _ _ ≫
          mapSpace.precomp (Slices.elementMap (regularPoint n)) (model C)) := by
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  have := kanComplex_mapSpace_model hT (filtration n 0).toDiagram
  have := kanComplex_mapSpace_model hT
    (regularSub (fieldStructure (frameType (n + 1) (n + 1)))).toDiagram
  have := fibration_precomp_model i hT
  have e : mapSpace.precomp (Slices.elementMap (regularPoint n)) (model C) =
      mapSpace.precomp (forgetFirst n) (model C) ≫
        mapSpace.precomp (Slices.elementMap (labelledPoint n)) (model C) := by
    rw [← Canon.mapSpace.precomp_comp, Local.elementMap_comp, forgetFirst_labelledPoint]
  rw [frameCapBoundary, Canon.mapSpace.precomp_comp, e]
  exact isWeakEquivalence_components_pullback_of_map
    (isLocal_forgetFirst.isWeakEquivalence hT) _ _ _ hbase

/-- Evaluation at the point, on the maps out of the framed bordisms. -/
theorem isWeakEquivalence_precomp_regularPoint (hC : IsSymmetricMonoidalComplete C)
    (heval : HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (n + 1) C)) :
    Canon.IsWeakEquivalence (mapSpace.precomp
      (Slices.elementMap (regularPoint n) ≫
        (regularSub (fieldStructure (frameType (n + 1) (n + 1)))).ι) (model C)) := by
  obtain ⟨E, hE, hEeval⟩ := exists_coreToFieldBord C hC
  rw [← isWeakEquivalence_evalAt_iff, Local.elementMap_comp, Slices.elementMap_app_id]
  exact HigherCat.IsWeakEquivalence.of_comp_left hE (heval.of_homotopyClass_eq hEeval)

/-- **Theories are pairs.** If evaluation at the point is a weak equivalence on framed field
theories and on the pairs with a chosen cap, and every map is forced into the chosen components
on the first family, then framed theories have the pairs form: restriction to a theory without
critical points and a chosen cap is a weak equivalence. -/
theorem isPairsForm_of_generators (hC : IsSymmetricMonoidalComplete C) [Mono i]
    (hcap : v ≫ Sub.homOfLE (monotone_filtration (Nat.zero_le 1)) = i ≫ cap)
    (heval : HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (n + 1) C))
    (hbase : Canon.IsWeakEquivalence
      ((componentsSubcomplex (pullback (mapSpace.precomp v (model C))
        (mapSpace.precomp i (model C))) (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U)).ι ≫
        pullback.fst _ _ ≫ mapSpace.precomp (Slices.elementMap (labelledPoint n)) (model C)))
    (hclasses : classesOver w (pointClasses T₀ S₀) = classesOver cap U)
    (hforced : ∀ z : (mapSpace (filtration n 2).toDiagram (model C)) _⦋0⦌,
      SSet.π₀.mk z ∈ classesOver (w ≫ Sub.homOfLE (monotone_filtration (Nat.le_succ 1)))
        (pointClasses T₀ S₀)) :
    Values.IsPairsForm (Z := model C) (frameCapBoundary_ι hcap) U :=
  Values.isPairsForm_of_evaluation _ (π₀_mk_frameCap_mem hclasses hforced)
    (Slices.elementMap (regularPoint n)) (isWeakEquivalence_framePairs hC hbase)
    (isWeakEquivalence_precomp_regularPoint hC heval)

end CobordismGeneral.Assembly
