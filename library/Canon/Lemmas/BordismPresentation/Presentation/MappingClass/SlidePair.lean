/-
Two tori moved past the pants and past the copants.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Crossed
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.StarRelations
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# Two tori moved past a third

A pair of tori at the first input of `m` slides to the pair after it, and a pair before `Δ` to the
pair at the first output, by the mate.  The two slides place the automorphisms of two tori in
three tori in a row: as the middle curves seen from the first pants, and seen from the last
copants.

## Main definitions

* `BordismPresentation.MappingClass.pairSlideIso`, `comulPairIso`: the two slides.
* `BordismPresentation.MappingClass.behindHom`, `aheadHom`: the two placements in three tori.

## Main results

* `comulPairIso_inv`: the second slide is the mate of the first.
* `behindHom_afterHom_rightTube`, `behindHom_joinTube`, `aheadHom_of_fixed`,
  `aheadHom_beforeHom`: the values.
-/

universe w v u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} (h : D.IsRibbon)

/-- A pair of tori at the first input slides through `m`. -/
def pairSlideIso : N.monoidal.tensorHom (torus D ≫ torus D) (𝟙 D.obj) ≫ D.mul ≅
    D.mul ≫ torus D ≫ torus D :=
  whiskerRightIso (N.monoidal.tensorCompRight (torus D) (torus D) D.obj) D.mul ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (iotaL h).symm ≪≫ slideIso (iotaL h).symm (torus D)

/-- An automorphism of two tori, moved from the first input to after `m`. -/
def pairHom : Aut (torus D ≫ torus D) →* Aut (D.mul ≫ torus D ≫ torus D) :=
  (carryHom (pairSlideIso h)).comp <| (afterHom _ D.mul).comp <|
    (tensorAut N.monoidal.toTensorAssociator).comp (MonoidHom.inl _ (Aut (𝟙 D.obj)))

/-- The first torus, slid. -/
theorem pairHom_afterHom (x : Aut (torus D)) :
    pairHom h (afterHom (torus D) (torus D) x) = carryHom (α_ D.mul (torus D) (torus D))
      (afterHom (D.mul ≫ torus D) (torus D) (carryHom (iotaL h).symm (onLeft D x))) := by
  refine Iso.ext ?_
  simp only [pairHom, pairSlideIso, slideIso, MonoidHom.coe_comp, Function.comp_apply,
    MonoidHom.inl_apply, carryHom_hom, afterHom_hom, tensorAut_hom, onLeft_hom, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  rw [show (1 : Aut (𝟙 D.obj)).hom = 𝟙 _ from rfl, tensorMap₂_whiskerRight_left]
  set X := tensorMap₂ N.monoidal.tensor x.hom (𝟙 (𝟙 D.obj))
  set C := N.monoidal.tensorCompRight (torus D) (torus D) D.obj
  calc _ = 𝟙 _ ⊗≫ (iotaL h).hom ▷ torus D ⊗≫
        N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ (iotaL h).hom ⊗≫
        ((C.inv ≫ C.hom) ≫ X ▷ N.monoidal.tensorHom (torus D) (𝟙 D.obj) ≫ C.inv ≫ C.hom) ▷
          D.mul ⊗≫
        N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ (iotaL h).inv ⊗≫
        (iotaL h).inv ▷ torus D ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (iotaL h).hom ▷ torus D ⊗≫
        (N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ (iotaL h).hom ≫ X ▷ _) ⊗≫
        N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ (iotaL h).inv ⊗≫
        (iotaL h).inv ▷ torus D ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, Category.comp_id, Category.id_comp]; bicategory
    _ = 𝟙 _ ⊗≫ (iotaL h).hom ▷ torus D ⊗≫ X ▷ (D.mul ≫ torus D) ⊗≫
        N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ ((iotaL h).hom ≫ (iotaL h).inv) ⊗≫
        (iotaL h).inv ▷ torus D ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A carried automorphism of the first torus is kept. -/
theorem pairHom_afterHom_of_mem {x : Aut (torus D)} (hx : x ∈ carriedLeft h) :
    pairHom h (afterHom (torus D) (torus D) x) =
      beforeHom D.mul _ (afterHom (torus D) (torus D) x) := by
  rw [pairHom_afterHom, carryHom_symm_eq (iotaL h) hx]
  exact Iso.ext (by simp)

/-- The second torus, slid. -/
theorem pairHom_beforeHom (x : Aut (torus D)) :
    pairHom h (beforeHom (torus D) (torus D) x) = carryHom (slideIso (iotaL h).symm (torus D))
      (beforeHom (N.monoidal.tensorHom (torus D) (𝟙 D.obj)) (D.mul ≫ torus D)
        (carryHom (iotaL h).symm (onLeft D x))) := by
  refine Iso.ext ?_
  simp only [pairHom, pairSlideIso, MonoidHom.coe_comp, Function.comp_apply,
    MonoidHom.inl_apply, carryHom_hom, beforeHom_hom, afterHom_hom, tensorAut_hom, onLeft_hom,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  rw [show (1 : Aut (𝟙 D.obj)).hom = 𝟙 _ from rfl, tensorMap₂_whiskerLeft_left]
  generalize tensorMap₂ N.monoidal.tensor x.hom (𝟙 (𝟙 D.obj)) = X
  set C := N.monoidal.tensorCompRight (torus D) (torus D) D.obj
  set J := slideIso (iotaL h).symm (torus D)
  calc _ = J.inv ⊗≫ N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ (iotaL h).hom ⊗≫
        ((C.inv ≫ C.hom) ≫ N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ X ≫ C.inv ≫ C.hom) ▷
          D.mul ⊗≫
        N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ (iotaL h).inv ⊗≫ J.hom := by bicategory
    _ = _ := by rw [Iso.inv_hom_id, Category.comp_id, Category.id_comp]; bicategory

/-- A carried automorphism of the second torus is kept. -/
theorem pairHom_beforeHom_of_mem {x : Aut (torus D)} (hx : x ∈ carriedLeft h) :
    pairHom h (beforeHom (torus D) (torus D) x) =
      beforeHom D.mul _ (beforeHom (torus D) (torus D) x) := by
  have hx' : carryHom (iotaL h).symm (onLeft D x) = beforeHom D.mul (torus D) x :=
    carryHom_symm_eq (iotaL h) hx
  rw [pairHom_beforeHom, hx', carryHom_slideIso_beforeHom]

/-- The slide of the pair read through the merge of the first torus and copants. -/
theorem associator_pairSlideIso :
    tensorMap₂ N.monoidal.tensor (α_ (torus D) D.comul D.mul).hom (𝟙 (𝟙 D.obj)) ▷ D.mul ≫
        (pairSlideIso h).hom =
      (N.monoidal.tensorCompRight (torus D ≫ D.comul) D.mul D.obj).hom ▷ D.mul ⊗≫
        N.monoidal.tensorHom (torus D ≫ D.comul) (𝟙 D.obj) ◁ D.assoc.hom ⊗≫
          (mergeIso h).hom ▷ D.mul ⊗≫ 𝟙 (D.mul ≫ torus D ≫ torus D) := by
  have hι : N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ (iotaL h).inv =
      N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁
        ((N.monoidal.tensorCompRight D.comul D.mul D.obj).hom ▷ D.mul ⊗≫
          N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁ D.assoc.hom ⊗≫
            (frobeniusatorRightIso D (rigidityLaw_of_isRibbon h)).hom ▷ D.mul ⊗≫
              𝟙 (D.mul ≫ torus D)) := by
    refine congrArg (_ ◁ ·) ?_
    simp only [iotaL, slide, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv]
    bicategory
  rw [tensorMap₂_associator_left]
  simp only [pairSlideIso, mergeIso, slideIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  rw [hι]
  set C := N.monoidal.tensorCompRight (torus D) (torus D) D.obj
  set C' := N.monoidal.tensorCompRight D.comul D.mul D.obj
  set C'' := N.monoidal.tensorCompRight (torus D) D.comul D.obj
  set E := N.monoidal.tensorCompRight (torus D ≫ D.comul) D.mul D.obj
  set F := frobeniusatorRightIso D (rigidityLaw_of_isRibbon h)
  calc _ = E.hom ▷ D.mul ⊗≫ C''.hom ▷ (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul) ⊗≫
        N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ C'.inv ▷ D.mul ⊗≫
        (C.inv ≫ C.hom) ▷ D.mul ⊗≫
        N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ C'.hom ▷ D.mul ⊗≫
        N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁
          (N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁ D.assoc.hom) ⊗≫
        N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ F.hom ▷ D.mul ⊗≫
        (iotaL h).inv ▷ torus D ⊗≫ 𝟙 (D.mul ≫ torus D ≫ torus D) := by
        bicategory
    _ = E.hom ▷ D.mul ⊗≫
        (C''.hom ▷ (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul) ≫
          (N.monoidal.tensorHom (torus D) (𝟙 D.obj) ≫ N.monoidal.tensorHom D.comul (𝟙 D.obj)) ◁
            D.assoc.hom) ⊗≫
        N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ F.hom ▷ D.mul ⊗≫
        (iotaL h).inv ▷ torus D ⊗≫ 𝟙 (D.mul ≫ torus D ≫ torus D) := by
        calc _ = E.hom ▷ D.mul ⊗≫ C''.hom ▷ (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul) ⊗≫
            N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ (C'.inv ≫ C'.hom) ▷ D.mul ⊗≫
            (N.monoidal.tensorHom (torus D) (𝟙 D.obj) ≫ N.monoidal.tensorHom D.comul (𝟙 D.obj)) ◁
              D.assoc.hom ⊗≫
            N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ F.hom ▷ D.mul ⊗≫
            (iotaL h).inv ▷ torus D ⊗≫ 𝟙 (D.mul ≫ torus D ≫ torus D) := by
              rw [Iso.inv_hom_id]; bicategory
          _ = _ := by rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- An automorphism of the first torus and copants, slid as it is merged. -/
theorem pairHom_firstPart (z : Aut (torus D ≫ D.comul)) :
    pairHom h (firstPart D z) = carryHom
        (α_ D.mul (torus D ≫ D.comul) D.mul ≪≫ whiskerLeftIso D.mul (α_ (torus D) D.comul D.mul))
      (afterHom (D.mul ≫ torus D ≫ D.comul) D.mul (mergeHom h z)) := by
  refine Iso.ext ((Iso.inv_comp_eq _).2 ?_)
  show tensorMap₂ N.monoidal.tensor
        ((α_ (torus D) D.comul D.mul).inv ≫ z.hom ▷ D.mul ≫ (α_ (torus D) D.comul D.mul).hom)
        (𝟙 (𝟙 D.obj)) ▷ D.mul ≫ (pairSlideIso h).hom =
    (pairSlideIso h).hom ≫
      ((α_ D.mul (torus D ≫ D.comul) D.mul ≪≫
          whiskerLeftIso D.mul (α_ (torus D) D.comul D.mul)).inv ≫
        ((mergeIso h).inv ≫ tensorMap₂ N.monoidal.tensor z.hom (𝟙 (𝟙 D.obj)) ▷
          (N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ≫
          (mergeIso h).hom) ▷ D.mul ≫
        (α_ D.mul (torus D ≫ D.comul) D.mul ≪≫
          whiskerLeftIso D.mul (α_ (torus D) D.comul D.mul)).hom)
  have hP := associator_pairSlideIso h
  have hi : tensorMap₂ N.monoidal.tensor (α_ (torus D) D.comul D.mul).inv (𝟙 (𝟙 D.obj)) ≫
      tensorMap₂ N.monoidal.tensor (α_ (torus D) D.comul D.mul).hom (𝟙 (𝟙 D.obj)) = 𝟙 _ := by
    rw [← tensorMap₂_comp_id, Iso.inv_hom_id, tensorMap₂_id]
  have hP' : (pairSlideIso h).hom =
      tensorMap₂ N.monoidal.tensor (α_ (torus D) D.comul D.mul).inv (𝟙 (𝟙 D.obj)) ▷ D.mul ≫
      ((N.monoidal.tensorCompRight (torus D ≫ D.comul) D.mul D.obj).hom ▷ D.mul ⊗≫
        N.monoidal.tensorHom (torus D ≫ D.comul) (𝟙 D.obj) ◁ D.assoc.hom ⊗≫
          (mergeIso h).hom ▷ D.mul ⊗≫ 𝟙 (D.mul ≫ torus D ≫ torus D)) := by
    rw [← hP, ← comp_whiskerRight_assoc, hi, id_whiskerRight, Category.id_comp]
  simp only [tensorMap₂_comp_id, comp_whiskerRight, Category.assoc]
  rw [hP, tensorMap₂_whiskerRight_left]
  conv_rhs => rw [hP']
  simp only [Category.assoc, comp_whiskerRight]
  refine congrArg (_ ≫ ·) ?_
  set Z := tensorMap₂ N.monoidal.tensor z.hom (𝟙 (𝟙 D.obj))
  set E := N.monoidal.tensorCompRight (torus D ≫ D.comul) D.mul D.obj
  set M := mergeIso h
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  symm
  calc _ = E.hom ▷ D.mul ⊗≫
        N.monoidal.tensorHom (torus D ≫ D.comul) (𝟙 D.obj) ◁ D.assoc.hom ⊗≫
        (M.hom ≫ M.inv) ▷ D.mul ⊗≫
        Z ▷ ((N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ≫
          D.mul) ⊗≫ M.hom ▷ D.mul ⊗≫ 𝟙 (D.mul ≫ torus D ≫ torus D) := by
        bicategory
    _ = E.hom ▷ D.mul ⊗≫
        (N.monoidal.tensorHom (torus D ≫ D.comul) (𝟙 D.obj) ◁ D.assoc.hom ≫
        Z ▷ (N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫
          D.mul)) ⊗≫ M.hom ▷ D.mul ⊗≫ 𝟙 (D.mul ≫ torus D ≫ torus D) := by
        rw [Iso.hom_inv_id]; bicategory
    _ = E.hom ▷ D.mul ⊗≫ Z ▷ (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul) ⊗≫
        (E.inv ≫ E.hom) ▷ D.mul ⊗≫
        N.monoidal.tensorHom (torus D ≫ D.comul) (𝟙 D.obj) ◁ D.assoc.hom ⊗≫
        M.hom ▷ D.mul ⊗≫ 𝟙 (D.mul ≫ torus D ≫ torus D) := by
        rw [whisker_exchange, Iso.inv_hom_id]; bicategory
    _ = _ := by bicategory

/-- The joining tube of the pair is kept. -/
theorem pairHom_joinTube :
    pairHom h (joinTube D h) = beforeHom D.mul _ (joinTube D h) := by
  rw [← firstPart_segment, pairHom_firstPart,
    mergeHom_segment h (z := segmentTwist D h) (isLinearRight_dehnTwistII h)]
  refine Iso.ext ?_
  simp only [firstPart, MonoidHom.comp_apply, carryHom_hom, beforeHom_hom, afterHom_hom,
    segmentTwist_hom, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  generalize D.dehnTwistII = X
  bicategory

/-- The right tube of the first torus is slid to II. -/
theorem carryHom_iotaL_segmentTwist :
    carryHom (iotaL h) (carryHom (α_ D.mul D.comul D.mul)
        (afterHom (D.mul ≫ D.comul) D.mul (segmentTwist D h))) = onLeft D (rightTube D) := by
  refine Iso.ext ((Iso.inv_comp_eq _).2 ?_)
  show ((α_ _ _ _).inv ≫ D.dehnTwistII ▷ D.mul ≫ (α_ _ _ _).hom) ≫ (iotaL h).hom = _
  rw [(dehnTwistII_eq D).trans (segmentLoopLeft_eq_right h).1, Category.assoc, Category.assoc]
  exact iotaL_segmentLoopRight h D.twist.hom

/-- Two tori behind the first copants of three. -/
def behindIso : D.comul ≫ D.mul ≫ torus D ≫ torus D ≅ (torus D ≫ torus D) ≫ torus D :=
  (α_ D.comul D.mul (torus D ≫ torus D)).symm ≪≫ (α_ (torus D) (torus D) (torus D)).symm

/-- An automorphism of two tori placed in three, behind the first pants. -/
def behindHom : Aut (torus D ≫ torus D) →* Aut ((torus D ≫ torus D) ≫ torus D) :=
  (carryHom behindIso).comp ((beforeHom D.comul _).comp (pairHom h))

/-- A carried automorphism of the first torus goes to the middle torus. -/
theorem behindHom_afterHom_of_mem {x : Aut (torus D)} (hx : x ∈ carriedLeft h) :
    behindHom h (afterHom (torus D) (torus D) x) =
      afterHom (torus D ≫ torus D) (torus D) (beforeHom (torus D) (torus D) x) := by
  simp only [behindHom, MonoidHom.comp_apply, pairHom_afterHom_of_mem h hx]
  refine Iso.ext ?_
  simp only [carryHom_hom, beforeHom_hom, afterHom_hom, behindIso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv]
  generalize x.hom = X
  bicategory

/-- A carried automorphism of the second torus goes to the last torus. -/
theorem behindHom_beforeHom_of_mem {x : Aut (torus D)} (hx : x ∈ carriedLeft h) :
    behindHom h (beforeHom (torus D) (torus D) x) =
      beforeHom (torus D ≫ torus D) (torus D) x := by
  simp only [behindHom, MonoidHom.comp_apply, pairHom_beforeHom_of_mem h hx]
  refine Iso.ext ?_
  simp only [carryHom_hom, beforeHom_hom, behindIso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv]
  generalize x.hom = X
  bicategory

/-- The right tube goes to the first joining tube. -/
theorem behindHom_afterHom_rightTube :
    behindHom h (afterHom (torus D) (torus D) (rightTube D)) =
      afterHom (torus D ≫ torus D) (torus D) (joinTube D h) := by
  simp only [behindHom, MonoidHom.comp_apply, pairHom_afterHom,
    carryHom_symm_eq (iotaL h) (carryHom_iotaL_segmentTwist h)]
  rw [← segmentPart_segment]
  refine Iso.ext ?_
  simp only [segmentPart, MonoidHom.comp_apply, carryHom_hom, beforeHom_hom, afterHom_hom,
    behindIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, segmentTwist_hom]
  generalize D.dehnTwistII = X
  bicategory

/-- The joining tube goes to the second joining tube. -/
theorem behindHom_joinTube :
    behindHom h (joinTube D h) = carryHom (α_ (torus D) (torus D) (torus D)).symm
      (beforeHom (torus D) (torus D ≫ torus D) (joinTube D h)) := by
  simp only [behindHom, MonoidHom.comp_apply, pairHom_joinTube]
  refine Iso.ext ?_
  simp only [carryHom_hom, beforeHom_hom, behindIso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv]
  generalize (joinTube D h).hom = X
  bicategory

/-- The neck before the pair goes to the first left tube. -/
theorem behindHom_sourceHom :
    behindHom h (afterHom (torus D) (torus D) (sourceHom (torus D) D.twist)) =
      afterHom (torus D ≫ torus D) (torus D) (afterHom (torus D) (torus D) (leftTube D)) := by
  have hs : carryHom (iotaL h).symm (onLeft D (sourceHom (torus D) D.twist)) =
      sourceHom (D.mul ≫ torus D) (factorAut D D.twist 1) := by
    refine Iso.ext ?_
    show (iotaL h).hom ≫
        tensorMap₂ N.monoidal.tensor (inLoop D.twist.hom (torus D)) (𝟙 (𝟙 D.obj)) ▷ D.mul ≫
          (iotaL h).inv =
      inLoop (pairLoop _ D.twist.hom (𝟙 _)) (D.mul ≫ torus D)
    rw [tensorMap₂_inLoop_left, ← inLoop_comp₁, inLoop_natural, Iso.hom_inv_id_assoc]
  simp only [behindHom, MonoidHom.comp_apply, pairHom_afterHom, hs]
  refine Iso.ext ?_
  simp only [leftTube, carryHom_hom, beforeHom_hom, afterHom_hom, sourceHom_hom, insertHom_hom,
    inLoop, behindIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
  generalize (factorAut D D.twist 1).hom = X
  bicategory

/-- A pair of tori before the copants slides to the first output. -/
def comulPairIso : (torus D ≫ torus D) ≫ D.comul ≅
    D.comul ≫ N.monoidal.tensorHom (torus D ≫ torus D) (𝟙 D.obj) :=
  α_ _ _ _ ≪≫ whiskerLeftIso (torus D) (torusComul D h) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (torusComul D h) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso D.comul (N.monoidal.tensorCompRight (torus D) (torus D) D.obj).symm

/-- The slide past the copants is the mate of the slide past the pants. -/
theorem comulPairIso_inv :
    (comulPairIso h).inv =
      mateEquiv (mulAdjunction D (biadjointLaw_of_isRibbon h))
          (mulAdjunction D (biadjointLaw_of_isRibbon h))
        (pairSlideIso h).hom := by
  let adj := mulAdjunction D (biadjointLaw_of_isRibbon h)
  have e := mate_natural adj (pairSlideIso h).hom
    (leftAdjointSquare.vcomp (iotaL h).inv (iotaL h).inv)
    (N.monoidal.tensorCompRight (torus D) (torus D) D.obj).hom (𝟙 _) (by
      simp [pairSlideIso, slideIso, leftAdjointSquare.vcomp])
  simp only [id_whiskerRight, Category.comp_id] at e
  rw [← e, mateEquiv_vcomp adj adj adj, ← torusComul_inv D h]
  simp [comulPairIso, rightAdjointSquare.vcomp]

/-- An automorphism of two tori moved from the first output to before the copants. -/
def comulPairHom : Aut (torus D ≫ torus D) →* Aut ((torus D ≫ torus D) ≫ D.comul) :=
  (carryHom (comulPairIso h).symm).comp <| (beforeHom D.comul _).comp <|
    (tensorAut N.monoidal.toTensorAssociator).comp (MonoidHom.inl _ (Aut (𝟙 D.obj)))

/-- What is kept at the pants is kept at the copants. -/
theorem comulPairHom_of_fixed {z : Aut (torus D ≫ torus D)}
    (hz : pairHom h z = beforeHom D.mul _ z) :
    comulPairHom h z = afterHom (torus D ≫ torus D) D.comul z := by
  refine carryHom_symm_eq (comulPairIso h) (Iso.ext ((Iso.inv_comp_eq _).2 ?_))
  let Z := tensorMap₂ N.monoidal.tensor z.hom (𝟙 (𝟙 D.obj))
  show z.hom ▷ D.comul ≫ (comulPairIso h).hom = (comulPairIso h).hom ≫ D.comul ◁ Z
  have e : Z ▷ D.mul ≫ (pairSlideIso h).hom = (pairSlideIso h).hom ≫ D.mul ◁ z.hom :=
    (Iso.inv_comp_eq _).1 (congrArg Iso.hom hz)
  have k := mate_natural (mulAdjunction D (biadjointLaw_of_isRibbon h)) _ _ _ _ e
  rw [← comulPairIso_inv h] at k
  rw [← cancel_epi (comulPairIso h).inv, ← reassoc_of% k]
  simp

/-- The second torus, slid. -/
theorem comulPairHom_beforeHom (x : Aut (torus D)) :
    comulPairHom h (beforeHom (torus D) (torus D) x) =
      carryHom (α_ (torus D) (torus D) D.comul).symm
        (beforeHom (torus D) (torus D ≫ D.comul) (comulHom h x)) := by
  refine Iso.ext ?_
  simp only [comulPairHom, comulPairIso, comulHom, MonoidHom.coe_comp, Function.comp_apply,
    MonoidHom.inl_apply, carryHom_hom, beforeHom_hom, tensorAut_hom, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  rw [show (1 : Aut (𝟙 D.obj)).hom = 𝟙 _ from rfl, tensorMap₂_whiskerLeft_left]
  set X := tensorMap₂ N.monoidal.tensor x.hom (𝟙 (𝟙 D.obj))
  set C := N.monoidal.tensorCompRight (torus D) (torus D) D.obj
  set F := torusComul D h
  calc _ = 𝟙 _ ⊗≫ torus D ◁ F.hom ⊗≫ F.hom ▷ N.monoidal.tensorHom (torus D) (𝟙 D.obj) ⊗≫
        D.comul ◁ ((C.inv ≫ C.hom) ≫ N.monoidal.tensorHom (torus D) (𝟙 D.obj) ◁ X ≫
          C.inv ≫ C.hom) ⊗≫
        F.inv ▷ N.monoidal.tensorHom (torus D) (𝟙 D.obj) ⊗≫ torus D ◁ F.inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ torus D ◁ F.hom ⊗≫
        (F.hom ▷ N.monoidal.tensorHom (torus D) (𝟙 D.obj) ≫
          (D.comul ≫ N.monoidal.tensorHom (torus D) (𝟙 D.obj)) ◁ X) ⊗≫
        F.inv ▷ N.monoidal.tensorHom (torus D) (𝟙 D.obj) ⊗≫ torus D ◁ F.inv ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, Category.comp_id, Category.id_comp]; bicategory
    _ = 𝟙 _ ⊗≫ torus D ◁ F.hom ⊗≫ (torus D ≫ D.comul) ◁ X ⊗≫
        (F.hom ≫ F.inv) ▷ N.monoidal.tensorHom (torus D) (𝟙 D.obj) ⊗≫ torus D ◁ F.inv ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- An automorphism of two tori placed in three, ahead of the last copants. -/
def aheadHom : Aut (torus D ≫ torus D) →* Aut ((torus D ≫ torus D) ≫ torus D) :=
  (carryHom (α_ (torus D ≫ torus D) D.comul D.mul)).comp
    ((afterHom ((torus D ≫ torus D) ≫ D.comul) D.mul).comp (comulPairHom h))

/-- What is kept at the pants is placed in the first pair. -/
theorem aheadHom_of_fixed {z : Aut (torus D ≫ torus D)}
    (hz : pairHom h z = beforeHom D.mul _ z) :
    aheadHom h z = afterHom (torus D ≫ torus D) (torus D) z := by
  simp only [aheadHom, MonoidHom.comp_apply, comulPairHom_of_fixed h hz]
  exact Iso.ext (by simp)

/-- The second torus of the pair is placed through its slide past the copants. -/
theorem aheadHom_beforeHom (x : Aut (torus D)) :
    aheadHom h (beforeHom (torus D) (torus D) x) =
      carryHom (α_ (torus D) (torus D) (torus D)).symm
        (beforeHom (torus D) (torus D ≫ torus D) (firstPart D (comulHom h x))) := by
  simp only [aheadHom, MonoidHom.comp_apply, comulPairHom_beforeHom]
  refine Iso.ext ?_
  simp only [firstPart, MonoidHom.comp_apply, carryHom_hom, beforeHom_hom, afterHom_hom,
    Iso.symm_hom, Iso.symm_inv]
  generalize (comulHom h x).hom = X
  bicategory

/-- The right tube of the second torus goes to the second joining tube. -/
theorem aheadHom_beforeHom_rightTube :
    aheadHom h (beforeHom (torus D) (torus D) (rightTube D)) =
      carryHom (α_ (torus D) (torus D) (torus D)).symm
        (beforeHom (torus D) (torus D ≫ torus D) (joinTube D h)) := by
  rw [aheadHom_beforeHom, comulHom_rightTube, firstPart_segment]

/-- The neck after the pair goes to the last left tube. -/
theorem aheadHom_targetHom :
    aheadHom h (beforeHom (torus D) (torus D) (targetHom (torus D) D.twist)) =
      beforeHom (torus D ≫ torus D) (torus D) (leftTube D) := by
  rw [aheadHom_beforeHom, comulHom_target, firstPart_target, ← carryHom_beforeHom]
  exact Iso.ext (by simp)

end BordismPresentation.MappingClass
