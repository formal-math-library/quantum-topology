/-
Evaluations at every object of a target with duals.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ElbowEvaluations
import Canon.FusionFieldTheory.Framed.Proofs.Converse.ImageAdjunctions
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.AdjointElbows
import Canon.FusionFieldTheory.Proofs.Extension.EvaluationReflect
import Canon.FusionFieldTheory.Proofs.Extension.ModelTransfer

/-!
# Evaluations in a target with duals

Every object of a target with duals for objects is, in the model, the value of a theory of lists
at the positive point, where the cap is an evaluation in both orders.  The comparison with the
model is a levelwise weak equivalence, so in the target every object is, up to an invertible
1-morphism, the first component of a pairing that is an evaluation in both orders.  Every
1-morphism over one label has a left adjoint there.

## Main results

* `FusionFieldTheory.exists_isEvaluation_both_of_map`
* `FusionFieldTheory.exists_isEvaluation_both`
* `FusionFieldTheory.exists_leftAdjoint_of_hasDuals`
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne.Lists (capFamily capPoints singlePoint posName
  posName_ne_negName capFamily_face_one capFamily_face_zero capPoints_first faceLevels Family)
open CobordismLow.Local (model)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

variable {C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {hC' : IsSymmetricMonoidalComplete C'}

/-- Along a levelwise weak equivalence of targets, a pairing that is an evaluation in both orders
at an object in the component of an image gives one at the object itself. -/
theorem exists_isEvaluation_both_of_map {F : C ⟶ C'}
    (hF : ∀ m K, IsWeakEquivalence ((F.app m).app K)) (a : LabelBicat hC oneLabel)
    (o : LabelBicat hC noLabel) (A : LabelBicat hC' twoLabel) (o' : LabelBicat hC' noLabel)
    (ha : SSet.π₀.mk ((labelMap hC' fstLabel).obj A).mark =
      SSet.π₀.mk ((Extension.targetMap hC hC' F oneLabel).obj a).mark)
    {cap : (labelMap hC' gammaFold).obj A ⟶
      (labelMap hC' (SegalGamma.unitHom oneLabel)).obj o'}
    (hcap : IsEvaluation (ownPair A) cap) (hcap' : IsEvaluation (ownPair A).swap cap) :
    ∃ (p : LabelBicat hC twoLabel) (j : (labelMap hC fstLabel).obj p ⟶ a)
      (ev : (labelMap hC gammaFold).obj p ⟶
        (labelMap hC (SegalGamma.unitHom oneLabel)).obj o),
      IsInvertible j ∧ IsEvaluation (ownPair p) ev ∧ IsEvaluation (ownPair p).swap ev := by
  have hlab : ∀ {k k' : SegalGamma} (g : k ⟶ k') (x : LabelBicat hC k),
      (Extension.targetMap hC hC' F k').obj ((labelMap hC g).obj x) =
        (labelMap hC' g).obj ((Extension.targetMap hC hC' F k).obj x) := fun g x =>
    (Extension.labelMap_obj_targetMap F g x).symm
  obtain ⟨p, E, hE⟩ := Extension.exists_targetMap_invertible (hC := hC) (hC' := hC') hF A
  obtain ⟨E', ⟨i⟩, ⟨i'⟩⟩ := id hE
  have hE' : IsInvertible E' := ⟨E, ⟨i'.symm⟩, ⟨i.symm⟩⟩
  let U' := (labelMap hC' (SegalGamma.unitHom oneLabel)).obj
    ((Extension.targetMap hC hC' F noLabel).obj o)
  obtain ⟨θ, hθ⟩ := exists_invertible_of_π₀_eq
    (a := (labelMap hC' (SegalGamma.unitHom oneLabel)).obj o') (b := U')
    (Bridge.π₀_mk_app_eq _ (π₀_eq_of_noLabel _ _))
  obtain ⟨θ', ⟨t⟩, ⟨t'⟩⟩ := id hθ
  let fE : (labelMap hC' gammaFold).obj ((Extension.targetMap hC hC' F twoLabel).obj p) ⟶
      (labelMap hC' gammaFold).obj A :=
    (labelHom hC' gammaFold rfl rfl).obj E
  let fE' : (labelMap hC' gammaFold).obj A ⟶
      (labelMap hC' gammaFold).obj ((Extension.targetMap hC hC' F twoLabel).obj p) :=
    (labelHom hC' gammaFold rfl rfl).obj E'
  let e : 𝟙 ((labelMap hC' gammaFold).obj A) ≅ fE' ≫ fE :=
    (labelHomId hC' gammaFold rfl).symm ≪≫
      (labelHom hC' gammaFold rfl rfl).mapIso i'.symm ≪≫
      (labelHomCompNat hC' gammaFold rfl rfl rfl).app (E', E)
  obtain ⟨k₁, k₂⟩ := IsEvaluation.of_foldIso
    (w := (Extension.targetMap hC hC' F twoLabel).obj p) (w' := A)
    (f := fE ≫ cap ≫ θ) (f' := cap) (k := E') hE' (l := θ') ⟨θ, ⟨t'.symm⟩, ⟨t.symm⟩⟩
    ((Bicategory.leftUnitor cap).symm ≪≫
      Bicategory.whiskerRightIso e cap ≪≫ Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ ((Bicategory.rightUnitor _).symm ≪≫
        Bicategory.whiskerLeftIso _ t ≪≫ (Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso (Bicategory.associator _ _ _) _))
  obtain ⟨q, hq⟩ := exists_invertible_of_π₀_eq (a := (labelMap hC' fstLabel).obj A)
    (b := (Extension.targetMap hC hC' F oneLabel).obj a) ha
  have hy := hlab fstLabel p
  let jM := (labelHom hC' fstLabel rfl rfl).obj E ≫ q
  have hm := hlab gammaFold p
  have hu := hlab (SegalGamma.unitHom oneLabel) o
  have := Extension.isEquivalence_targetHom (hC := hC) (hC' := hC') hF hy
    (rfl : (Extension.targetMap hC hC' F oneLabel).obj a = _)
  have := Extension.isEquivalence_targetHom (hC := hC) (hC' := hC') hF hm hu
  obtain ⟨j, ⟨ij⟩⟩ : ∃ j, Nonempty ((Extension.targetHom (hC := hC) (hC' := hC') F hy
      (rfl : (Extension.targetMap hC hC' F oneLabel).obj a = _)).obj j ≅ jM) :=
    ⟨_, ⟨(Extension.targetHom F hy rfl).objObjPreimageIso jM⟩⟩
  obtain ⟨ev, ⟨i₀⟩⟩ : ∃ ev, Nonempty ((Extension.targetHom F hm hu).obj ev ≅ fE ≫ cap ≫ θ) :=
    ⟨_, ⟨(Extension.targetHom F hm hu).objObjPreimageIso _⟩⟩
  refine ⟨p, j, ev,
    Extension.isInvertible_of_targetHom hF hy rfl
      (((isInvertible_labelHom _ rfl rfl hE).comp hq).of_iso ij.symm),
    Extension.isEvaluation_of_targetHom hF (ownPair p)
      (ownPair ((Extension.targetMap hC hC' F twoLabel).obj p)) rfl hy
      (hlab sndLabel p) hm hu i₀ (k₁ hcap),
    Extension.isEvaluation_of_targetHom hF (ownPair p).swap
      (ownPair ((Extension.targetMap hC hC' F twoLabel).obj p)).swap
      (hlab TensorObj.swapLabel p) (hlab sndLabel p) hy hm hu i₀ (k₂ hcap')⟩

/-- **In a target with duals for objects every object has an evaluation in both orders.** -/
theorem exists_isEvaluation_both (hC : IsSymmetricMonoidalComplete C)
    (hd : AdmitsAdjoints 1 (deloopingSpace C))
    (a : LabelBicat hC oneLabel) (o : LabelBicat hC noLabel) :
    ∃ (p : LabelBicat hC twoLabel) (j : (labelMap hC fstLabel).obj p ⟶ a)
      (ev : (labelMap hC gammaFold).obj p ⟶
        (labelMap hC (SegalGamma.unitHom oneLabel)).obj o),
      IsInvertible j ∧ IsEvaluation (ownPair p) ev ∧ IsEvaluation (ownPair p).swap ev := by
  let hM := CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC
  let Φ := Extension.targetMap hC hM (Extension.toModel C)
  obtain ⟨z, hz⟩ := exists_listTheory_value hC hd ((Φ oneLabel).obj a).mark
  let A : LabelBicat hM twoLabel := familyObj hM z (capPoints posName_ne_negName)
  let g₀ : twoLabel ⟶ noLabel := SegalGamma.ofFun (m' := 0) ![0, 0]
  have hfst : (labelMap hM fstLabel).obj A = familyObj hM z (singlePoint true posName) :=
    (labelMap_familyObj hM z fstLabel _).trans (congrArg (familyObj hM z)
      ((congrArg (fun g => (capPoints posName_ne_negName).pull
        (CobordismLow.DimensionOne.Lists.labelMap g) OrderHom.id)
          (SegalGamma.hom_ext (by decide) : fstLabel = SegalGamma.segalMorphism 2 0)).trans
        capPoints_first))
  have hs : familyObj hM z ((capFamily posName_ne_negName).pull some (faceLevels 0 1)) =
      (labelMap hM gammaFold).obj A :=
    (congrArg (familyObj hM z) (capFamily_face_one.trans (congrArg
      (fun g => (capPoints posName_ne_negName).pull
        (CobordismLow.DimensionOne.Lists.labelMap g) OrderHom.id)
          (SegalGamma.hom_ext (by decide) : SegalGamma.ofFun ![1, 1] = gammaFold)))).trans
      (labelMap_familyObj hM z gammaFold _).symm
  have ht : familyObj hM z ((capFamily posName_ne_negName).pull some (faceLevels 0 0)) =
      (labelMap hM (SegalGamma.unitHom oneLabel)).obj ((labelMap hM g₀).obj A) :=
    (congrArg (familyObj hM z) capFamily_face_zero).trans
      (((labelMap_obj_comp hM (g := g₀) (g' := SegalGamma.unitHom oneLabel) rfl A).symm.trans
        ((labelMap_familyObj hM z _ _).trans (congrArg (familyObj hM z)
          (Family.pull_ofVec_eq_empty (Fin.forall_fin_one.2 rfl))))).symm)
  let cap : (labelMap hM gammaFold).obj A ⟶
      (labelMap hM (SegalGamma.unitHom oneLabel)).obj ((labelMap hM g₀).obj A) :=
    familyArr hM z (capFamily posName_ne_negName) hs ht
  obtain ⟨hcap, hcap'⟩ := isEvaluation_capFamily hM z posName_ne_negName (A := A) rfl
    (hs := hs) (ht := ht)
  exact exists_isEvaluation_both_of_map (Extension.isWeakEquivalence_toModel (C := C)) a o A
    ((labelMap hM g₀).obj A) ((congrArg (fun x => SSet.π₀.mk x.mark) hfst).trans hz) hcap hcap'

/-- **In a target with duals every 1-morphism has a left adjoint.** -/
theorem exists_leftAdjoint_of_hasDuals (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    {x y : LabelBicat hC oneLabel} (f : x ⟶ y) :
    ∃ l : y ⟶ x, Nonempty (Bicategory.Adjunction l f) :=
  exists_leftAdjoint (isSegalSpace_cells_row hC oneLabel) (isSegalSpace_cells_column hC oneLabel)
    (isCompleteSegalSpace_cells_row hC oneLabel (op ⦋2⦌)) f
    (isAdjointable_of_admitsAdjoints (hC.2 (1 : ℕ)) (hd.2 1 one_pos (by norm_num)) _)

end FusionFieldTheory
