/-
Transformations out of the free fully dual pair from equivalences of the values of the point.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.DualData
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Reflect
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Solve
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.Adjunction
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.Transformation
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.ZigzagCells
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.HomomorphismDual
import Canon.Other.Proofs.Lemmas.TQFT.Extended.OrientedTransformation

/-!
# Transformations from equivalences at the positive point

Let `H` and `K` be homomorphisms out of the free bicategory on a fully dual pair and `f` an
equivalence between their values at the positive point. A map of duals with a square at the
evaluation determines the other three squares: those at the two adjoints are mates and the one at
the coevaluation makes the first cusp compatible. The second cusp is then compatible by the
swallowtail, so `f` is the component of a transformation.

## Main results

* `CobordismLow.FreeFramed.exists_transformation`: every equivalence is a component.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalComputad
open Canon.SymmetricMonoidalPresentation.Free Canon.SymmetricMonoidalPresentation.Free.Components
open Canon.ArrowPair

noncomputable section

namespace CobordismLow

section

variable {P : SymmetricMonoidalPresentation.{0}} {C : Type u} [Bicategory.{w, v} C]
  [SymmetricMonoidalBicategory C] {H K : SymmetricMonoidalHomomorphism P.Free C}
  {D : Components H.toSymmetricMonoidalHomomorphismData K.toSymmetricMonoidalHomomorphismData}
  {σ : ∀ {x y : Word P.Obj} (f : P.Hom x y), D.SquareAt (ofHom f)}

/-- If the square at a right adjoint is the mate of the one at the left adjoint, the unit is
compatible. -/
theorem isSquareCompatible_unit_of_mate {a b : P.Free} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g)
    (h : (D.sentenceSquare σ g).inv = mateEquiv (H.toPseudofunctor.mapAdjunction adj)
      (K.toPseudofunctor.mapAdjunction adj) (D.sentenceSquare σ f).hom) :
    D.IsSquareCompatible σ adj.unit := by
  have hu : IsCompatiblePair (((D.pairData σ).mapId a).inv ≫ (D.pairData σ).map₂ adj.unit ≫
      ((D.pairData σ).mapComp f g).hom) := ⟨BicatSquare.unit_of_mateEquiv h⟩
  rw [IsCompatiblePair.comp_left_iff, IsCompatiblePair.comp_right_iff] at hu
  exact ⟨hu⟩

set_option maxHeartbeats 4000000 in
-- The pasting is long.
set_option synthInstance.maxHeartbeats 400000 in
-- Compatibility of the pasting is found by instance search.
set_option synthInstance.maxSize 4000 in
/-- The comparison of the first zigzag of the images with the image of the zigzag is a compatible
pair. -/
theorem isCompatiblePair_imageZigzagFst {a b : P.Free} (e : tensorObj a b ⟶ unit)
    (c : unit ⟶ tensorObj b a) :
    IsCompatiblePair ((D.pairData σ).imageZigzagFst e c).hom := by
  have : IsCompatibleData (D.pairData σ) := inferInstance
  have : IsCompatiblePair ((D.pairData σ).map₂Iso
      (SymmetricMonoidalBicategoryData.associator a b a).unit.symm).hom :=
    (IsSquareCompatible.symm (D := D) (σ := σ)
      (SymmetricMonoidalBicategoryData.associator a b a).unit).isCompatiblePair
  dsimp only [SymmetricMonoidalHomomorphismData.imageZigzagFst]
  infer_instance

set_option maxHeartbeats 4000000 in
-- The pasting is long.
set_option synthInstance.maxHeartbeats 400000 in
-- Compatibility of the pasting is found by instance search.
set_option synthInstance.maxSize 4000 in
/-- The comparison of the two zigzags after the coevaluation is compatible. -/
theorem isSquareCompatible_zigzagCoevIso {a b : P.Free} (e : tensorObj a b ⟶ unit)
    (c : unit ⟶ tensorObj b a) : D.IsSquareCompatible σ (zigzagCoevIso e c).hom := by
  dsimp only [zigzagCoevIso, comp₅TensorRight, comp₅TensorLeft, comp₃TensorLeft, comp₃TensorRight,
    associatorNatFirst, associatorNatSecond, associatorNatThird, associatorInvNatFirst,
    associatorInvNat, leftUnitorInvTensor, rightUnitorInvTensor, pentagonatorSplit,
    compTensorLeft, compTensorRight, rightUnitorUnitIso, interchange, bicategoricalIsoComp]
  simp only [BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso]
  infer_instance

end

namespace FreeFramed

variable {C : Type u} [Bicategory.{w, v} C] [SymmetricMonoidalBicategory C]
  {H K : SymmetricMonoidalHomomorphism presentation.Free C}

/-- The components at the two generating objects. -/
def pointApp (f : H.obj universalData.plus ⟶ K.obj universalData.plus)
    (t : H.obj universalData.minus ⟶ K.obj universalData.minus) :
    ∀ x : Bord2.Oriented.Point, H.obj (⟨.of x⟩ : presentation.Free) ⟶ K.obj ⟨.of x⟩
  | .plus => f
  | .minus => t

/-- The components at all objects. -/
abbrev pointComponents (f : H.obj universalData.plus ⟶ K.obj universalData.plus)
    (t : H.obj universalData.minus ⟶ K.obj universalData.minus) :
    Components H.toSymmetricMonoidalHomomorphismData K.toSymmetricMonoidalHomomorphismData :=
  componentsOfGenerators (pointApp f t)

variable {f : H.obj universalData.plus ⟶ K.obj universalData.plus}
  {t : H.obj universalData.minus ⟶ K.obj universalData.minus}

/-- The component at the unit is an equivalence. -/
theorem isInternalEquivalence_app_unit :
    IsInternalEquivalence ((pointComponents f t).app (unit : presentation.Free)) :=
  let i := ((WeakInverse.ofEquivalence H.unitComparison).symm).comp
    (WeakInverse.ofEquivalence K.unitComparison)
  ⟨_, ⟨i.unit⟩, ⟨i.counit⟩⟩

/-- The component at the two points is an equivalence. -/
theorem isInternalEquivalence_app_tensor (hf : IsInternalEquivalence f)
    (ht : IsInternalEquivalence t) : IsInternalEquivalence
      ((pointComponents f t).app (tensorObj universalData.plus universalData.minus)) := by
  obtain ⟨g, ⟨u⟩, ⟨c⟩⟩ := SerreData.isInternalEquivalence_tensor hf ht
  let i := ((WeakInverse.ofEquivalence (H.tensorComparison universalData.plus
    universalData.minus)).symm).comp ((WeakInverse.mk u c).comp
      (WeakInverse.ofEquivalence (K.tensorComparison universalData.plus universalData.minus)))
  exact ⟨_, ⟨i.unit⟩, ⟨i.counit⟩⟩

set_option maxHeartbeats 2000000 in
-- The comparisons of the images are long pastings.
/-- A square at the coevaluation from a given one at its image. -/
theorem exists_coev_eq (δ : BicatSquare
    (H.imageCoev (universalData.coev ≫ braiding universalData.plus universalData.minus))
    (K.imageCoev (universalData.coev ≫ braiding universalData.plus universalData.minus))
    (𝟙 unit) (tensorHom t f)) :
    ∃ s : (pointComponents f t).SquareAt (ofHom (P := presentation) Elbow.coev),
      BicatSquare.paste (BicatSquare.paste (pointComponents f t).unitSquare
        ((pointComponents f t).compSquare s
          ((pointComponents f t).braidingSquare universalData.plus universalData.minus)))
        ((pointComponents f t).tensorCell universalData.minus universalData.plus).mate = δ := by
  let D := pointComponents f t
  let χ := (WeakInverse.ofEquivalence
    (K.tensorComparison universalData.minus universalData.plus)).symm
  obtain ⟨R₁, h₁⟩ := BicatSquare.exists_paste_eq χ
    (D.tensorCell universalData.minus universalData.plus).mate δ
  let R₂ := BicatSquare.solveLeft (WeakInverse.ofEquivalence H.unitComparison) D.unitSquare R₁
  let iK : WeakInverse (K.map (braiding universalData.plus universalData.minus)) _ :=
    (WeakInverse.mk (cohIso (P := presentation) (Coherence.braidingUnit _ _))
      (cohIso (Coherence.braidingCounit _ _))).map K.toPseudofunctor
  obtain ⟨s, hs⟩ := BicatSquare.exists_paste_eq iK
    (D.braidingSquare universalData.plus universalData.minus)
    (BicatSquare.changeEnds
      (H.mapComp universalData.coev (braiding universalData.plus universalData.minus))
      (K.mapComp universalData.coev (braiding universalData.plus universalData.minus)) R₂)
  refine ⟨s, ?_⟩
  have e : D.compSquare s (D.braidingSquare universalData.plus universalData.minus) = R₂ := by
    change BicatSquare.changeEnds _ _ (BicatSquare.paste s _) = R₂
    rw [hs]
    ext
    simp
  exact (congrArg (fun R => BicatSquare.paste (BicatSquare.paste D.unitSquare R)
      (D.tensorCell universalData.minus universalData.plus).mate) e).trans
    ((congrArg (fun R => BicatSquare.paste R
      (D.tensorCell universalData.minus universalData.plus).mate)
        (BicatSquare.paste_solveLeft _ _ R₁)).trans h₁)

set_option maxHeartbeats 4000000 in
-- The comparisons of the images are long pastings.
set_option synthInstance.maxHeartbeats 400000 in
-- Compatibility of the pastings is found by instance search.
set_option synthInstance.maxSize 4000 in
/-- Over an equivalence at the positive point there are squares at the four generating
1-morphisms for which the first cusp and the units of the two adjunctions are compatible. -/
theorem exists_squares (hf : IsInternalEquivalence f) (ht : IsInternalEquivalence t)
    (γ : BicatSquare (H.imageEv universalData.ev) (K.imageEv universalData.ev) (tensorHom f t)
      (𝟙 unit)) :
    ∃ σ : ∀ {x y : Word presentation.Obj} (e : presentation.Hom x y),
        (pointComponents f t).SquareAt (ofHom e),
      (pointComponents f t).IsSquareCompatible σ universalData.cuspPlus.hom ∧
      (pointComponents f t).IsSquareCompatible σ universalData.adjRight.unit ∧
      (pointComponents f t).IsSquareCompatible σ universalData.adjLeft.unit := by
  let D := pointComponents f t
  obtain ⟨se, hse⟩ := BicatSquare.exists_paste_eq
    (WeakInverse.ofEquivalence K.unitComparison).symm D.unitSquare.mate
    (BicatSquare.solveLeft (WeakInverse.ofEquivalence
      (H.tensorComparison universalData.plus universalData.minus))
      (D.tensorCell universalData.plus universalData.minus) γ)
  obtain ⟨p, ⟨pu⟩, ⟨pc⟩⟩ := isInternalEquivalence_app_tensor hf ht
  obtain ⟨q, ⟨qu⟩, ⟨qc⟩⟩ := isInternalEquivalence_app_unit (f := f) (t := t)
  let eT := Bicategory.Equivalence.mkOfAdjointifyCounit pu pc
  let eU := Bicategory.Equivalence.mkOfAdjointifyCounit qu qc
  have hR : IsIso (mateEquiv (H.toPseudofunctor.mapAdjunction universalData.adjRight)
      (K.toPseudofunctor.mapAdjunction universalData.adjRight) se.hom) :=
    isIso_mateEquiv _ _ eT eU se
  let sr : D.SquareAt (ofHom (P := presentation) Elbow.evRight) :=
    (@asIso _ _ _ _ _ hR).symm
  have hL : IsIso ((mateEquiv (H.toPseudofunctor.mapAdjunction universalData.adjLeft)
      (K.toPseudofunctor.mapAdjunction universalData.adjLeft)).symm se.inv) :=
    isIso_mateEquiv_symm _ _ eU eT se.symm
  let sl : D.SquareAt (ofHom (P := presentation) Elbow.evLeft) := @asIso _ _ _ _ _ hL
  let c' := universalData.coev ≫ braiding universalData.plus universalData.minus
  let iH := H.imageZigzagFst universalData.ev c' ≪≫ H.map₂Iso universalData.cuspPlus ≪≫
    H.mapId universalData.plus
  let iK := K.imageZigzagFst universalData.ev c' ≪≫ K.map₂Iso universalData.cuspPlus ≪≫
    K.mapId universalData.plus
  let iK' := K.imageZigzagSnd universalData.ev c' ≪≫ K.map₂Iso universalData.cuspMinus ≪≫
    K.mapId universalData.minus
  obtain ⟨δ, hδ⟩ := exists_coevSquare (X := ⟨_, _, f⟩) (X' := ⟨_, _, t⟩) hf
    (H.imageEv universalData.ev) (K.imageEv universalData.ev) γ iH iK iK'
  obtain ⟨sc, hsc⟩ := exists_coev_eq δ
  let σ : ∀ {x y : Word presentation.Obj} (e : presentation.Hom x y), D.SquareAt (ofHom e) :=
    fun e => match e with
      | .ev => se
      | .coev => sc
      | .evRight => sr
      | .evLeft => sl
  refine ⟨σ, ?_, ?_, ?_⟩
  · let F := D.pairData σ
    have he : Hom.square (F.imageEv universalData.ev) = γ := by
      change BicatSquare.paste (D.tensorCell universalData.plus universalData.minus)
        (BicatSquare.paste se D.unitSquare.mate) = γ
      rw [hse]
      exact BicatSquare.paste_solveLeft _ _ γ
    have hc : Hom.square (F.imageCoev c') = δ := hsc
    have : IsCompatibleData F := inferInstanceAs (IsCompatibleData (D.pairData σ))
    have h : IsCompatiblePair ((F.imageZigzagFst universalData.ev c' ≪≫
        F.map₂Iso universalData.cuspPlus ≪≫ F.mapId universalData.plus).hom) := by
      rw [← he, ← hc] at hδ
      exact hδ
    have : IsCompatiblePair (F.imageZigzagFst universalData.ev c').hom :=
      isCompatiblePair_imageZigzagFst universalData.ev c'
    change IsCompatiblePair ((F.imageZigzagFst universalData.ev c').hom ≫
      F.map₂ universalData.cuspPlus.hom ≫ (F.mapId universalData.plus).hom) at h
    rw [IsCompatiblePair.comp_left_iff, IsCompatiblePair.comp_right_iff] at h
    exact ⟨h⟩
  · exact isSquareCompatible_unit_of_mate universalData.adjRight rfl
  · refine isSquareCompatible_unit_of_mate universalData.adjLeft ?_
    exact ((Bicategory.mateEquiv _ _).apply_symm_apply _).symm

variable {σ : ∀ {x y : Word presentation.Obj} (e : presentation.Hom x y),
    (pointComponents f t).SquareAt (ofHom e)}

set_option maxHeartbeats 4000000 in
-- The swallowtail is a long pasting.
set_option synthInstance.maxHeartbeats 400000 in
-- Compatibility of the pasting is found by instance search.
set_option synthInstance.maxSize 4000 in
/-- Squares compatible with the first cusp are compatible with the second, by the swallowtail. -/
theorem isSquareCompatible_cuspMinus
    [(pointComponents f t).IsSquareCompatible σ universalData.cuspPlus.hom] :
    (pointComponents f t).IsSquareCompatible σ universalData.cuspMinus.hom := by
  have e := universalData.swallowtail
  dsimp only [swallowtailCell] at e
  have : (pointComponents f t).IsSquareCompatible σ (zigzagCoevIso universalData.ev
      (universalData.coev ≫ braiding universalData.plus universalData.minus)).hom :=
    isSquareCompatible_zigzagCoevIso _ _
  simp only [Bicategory.whiskerLeft_comp, Category.assoc] at e
  have h := (congrArg ((pointComponents f t).IsSquareCompatible σ) e).mpr inferInstance
  simp only [IsSquareCompatible.comp_left_iff, IsSquareCompatible.comp_right_iff] at h
  let a := universalData.plus
  let b := universalData.minus
  let c := universalData.coev ≫ braiding a b
  let r := removal (P := presentation) universalData.ev b
  let T := tensorHom c (𝟙 b) ≫ r
  let l := SymmetricMonoidalBicategoryData.leftUnitor b
  let i : l.inv ≫ T ≅ 𝟙 b := universalData.cuspMinus
  let j : 𝟙 _ ≅ T ≫ l.inv :=
    l.unit ≪≫ whiskerRightIso ((ρ_ l.hom).symm ≪≫ whiskerLeftIso l.hom i.symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso l.unit.symm T ≪≫ λ_ T) l.inv
  exact isSquareCompatible_of_whiskerLeft_tensor universalData.ev c ⟨j, i⟩ h

/-- Squares compatible with the first cusp and with the two units commute with all eight
generating 2-morphisms. -/
theorem isNaturalAtGenerators
    [(pointComponents f t).IsSquareCompatible σ universalData.cuspPlus.hom]
    [(pointComponents f t).IsSquareCompatible σ universalData.adjRight.unit]
    [(pointComponents f t).IsSquareCompatible σ universalData.adjLeft.unit] :
    (pointComponents f t).IsNaturalAtGenerators σ := by
  have cuspMinus := isSquareCompatible_cuspMinus (f := f) (t := t) (σ := σ)
  rintro ⟨a⟩ ⟨b⟩ g g' η
  refine (show (pointComponents f t).IsSquareCompatible σ (ofHom₂ η) from
    ?_).isCompatiblePair.commutes
  cases η
  · exact (congrArg ((pointComponents f t).IsSquareCompatible σ)
      (eq_of_heq (universalModel_hom₂ .cuspPlusDeath))).mp
        (inferInstanceAs ((pointComponents f t).IsSquareCompatible σ universalData.cuspPlus.hom))
  · exact (congrArg ((pointComponents f t).IsSquareCompatible σ)
      (eq_of_heq (universalModel_hom₂ .cuspPlusBirth))).mp
        (IsSquareCompatible.inv universalData.cuspPlus)
  · exact (congrArg ((pointComponents f t).IsSquareCompatible σ)
      (eq_of_heq (universalModel_hom₂ .cuspMinusDeath))).mp cuspMinus
  · exact (congrArg ((pointComponents f t).IsSquareCompatible σ)
      (eq_of_heq (universalModel_hom₂ .cuspMinusBirth))).mp
        (IsSquareCompatible.inv universalData.cuspMinus)
  · exact (congrArg ((pointComponents f t).IsSquareCompatible σ)
      (eq_of_heq (universalModel_hom₂ .rightUnit))).mp
        (inferInstanceAs ((pointComponents f t).IsSquareCompatible σ universalData.adjRight.unit))
  · exact (congrArg ((pointComponents f t).IsSquareCompatible σ)
      (eq_of_heq (universalModel_hom₂ .rightCounit))).mp
        (IsSquareCompatible.counit_of_unit universalData.adjRight)
  · exact (congrArg ((pointComponents f t).IsSquareCompatible σ)
      (eq_of_heq (universalModel_hom₂ .leftUnit))).mp
        (inferInstanceAs ((pointComponents f t).IsSquareCompatible σ universalData.adjLeft.unit))
  · exact (congrArg ((pointComponents f t).IsSquareCompatible σ)
      (eq_of_heq (universalModel_hom₂ .leftCounit))).mp
        (IsSquareCompatible.counit_of_unit universalData.adjLeft)

/-- Every equivalence between values at the positive point is the component of a
transformation. -/
theorem exists_transformation (hf : IsInternalEquivalence f) :
    ∃ θ : SymmetricMonoidalTransformation H K, θ.app universalData.plus = f := by
  obtain ⟨t, ⟨γ⟩⟩ := SerreData.exists_evSquare (H.imageSerreData universalData.serreData)
    (K.imageSerreData universalData.serreData) hf
  have ht := SerreData.isInternalEquivalence_of_evSquare (H.imageSerreData universalData.serreData)
    (K.imageSerreData universalData.serreData) hf γ
  obtain ⟨σ, _, _, _⟩ := exists_squares hf ht γ
  exact ⟨(pointComponents f t).transformation σ isNaturalAtGenerators, rfl⟩

end FreeFramed

end CobordismLow
