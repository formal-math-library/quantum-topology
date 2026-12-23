/-
An automorphism carried to the second input as a loop at the left frame.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.LoopFrame
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Braid
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# Carried automorphisms at the left frame

An automorphism of the torus which is carried to the second input is, at the left frame, an
automorphism of the cup of a pair and pants on the second input, conjugated by the associator and
the frame.

## Main definitions

* `BordismPresentation.MappingClass.loopFrameIso`: the frame of a loop at the second input.

## Main results

* `BordismPresentation.MappingClass.eq_loopFrame`: a carried automorphism at that frame.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- A pair and pants on the second input, then pants, as the torus at the left frame. -/
def loopFrameIso (h : D.RigidityLaw) :
    (N.monoidal.tensorUnit.rInvApp D.obj ≫
        N.monoidal.tensorHom (𝟙 D.obj) ((D.unit ≫ D.comul) ≫ D.mul)) ≫ D.mul ≅ torus D :=
  (whiskerRightIso (whiskerLeftIso _
      (N.monoidal.tensorCompLeft D.obj (D.unit ≫ D.comul) D.mul) ≪≫ (α_ _ _ _).symm) D.mul ≪≫
        α_ _ _ _) ≪≫
    whiskerLeftIso _ (Pseudomonoid.assocInv D.mul D.assoc) ≪≫
    (whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _) D.mul ≪≫
      whiskerRightIso (leftFrameIso D h) D.mul)

variable (h : D.IsRibbon)

/-- The loop frame is the unit opened on the second input and the slide of the torus. -/
theorem loopFrameIso_hom :
    (loopFrameIso D (rigidityLaw_of_isRibbon h)).hom =
      𝟙 _ ⊗≫ (N.monoidal.tensorUnit.rInvApp D.obj ◁
          (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (α_ D.unit D.comul D.mul).hom ≫
            (N.monoidal.tensorCompLeft D.obj D.unit (torus D)).hom)) ▷ D.mul ⊗≫
        unitPath D ◁ (iotaR h).inv ⊗≫ (unitSection D).hom ▷ torus D ⊗≫ 𝟙 (torus D) := by
  have hα := tensorMap₂_associator_right N.monoidal.toTensorAssociator (X := D.obj) D.unit
      D.comul D.mul
  have hl : (leftFrameIso D (rigidityLaw_of_isRibbon h)).hom = (leftFrameSplit D).hom ≫
      unitPath D ◁ (frobeniusatorLeftIso D (rigidityLaw_of_isRibbon h)).hom ≫ (α_ _ _ _).inv ≫
        (unitSection D).hom ▷ D.comul ≫ (λ_ D.comul).hom :=
    frame_regroup (N.monoidal.tensorCompLeft D.obj D.unit D.comul)
      (frobeniusatorLeftIso D (rigidityLaw_of_isRibbon h)) D.rightUnit (rightUnitorCounitApp D.obj)
  have hs : (leftFrameSplit D).hom =
      N.monoidal.tensorUnit.rInvApp D.obj ◁
          ((N.monoidal.tensorCompLeft D.obj D.unit D.comul).hom ▷ _ ≫ (α_ _ _ _).hom) ≫
        (α_ (N.monoidal.tensorUnit.rInvApp D.obj) _ _).inv :=
    rfl
  have hL : (loopFrameIso D (rigidityLaw_of_isRibbon h)).hom =
      ((N.monoidal.tensorUnit.rInvApp D.obj ◁
          (N.monoidal.tensorCompLeft D.obj (D.unit ≫ D.comul) D.mul).hom ≫ (α_ _ _ _).inv) ▷ D.mul ≫
        (α_ _ _ _).hom) ≫
      (N.monoidal.tensorUnit.rInvApp D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) (D.unit ≫ D.comul)) ◁
          (Pseudomonoid.assocInv D.mul D.assoc).hom ≫
        _ ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).hom ▷ D.mul ≫
          (leftFrameIso D (rigidityLaw_of_isRibbon h)).hom ▷ D.mul :=
    rfl
  have hI : (iotaR h).inv =
      (N.monoidal.tensorCompLeft D.obj D.comul D.mul).hom ▷ D.mul ≫
        ((((α_ _ _ _).hom ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁
            ((Pseudomonoid.assocInv D.mul D.assoc).hom ≫ (α_ _ _ _).inv)) ≫ (α_ _ _ _).inv) ≫
          (frobeniusatorLeftIso D (rigidityLaw_of_isRibbon h)).hom ▷ D.mul) ≫ (α_ _ _ _).hom :=
    rfl
  rw [hL, hI, hl, hs, hα]
  generalize unitSection D = U
  generalize frobeniusatorLeftIso D (rigidityLaw_of_isRibbon h) = φ
  generalize Pseudomonoid.assocInv D.mul D.assoc = A
  generalize N.monoidal.tensorCompLeft D.obj (D.unit ≫ D.comul) D.mul = C
  generalize N.monoidal.tensorCompLeft D.obj D.unit (torus D) = T
  generalize N.monoidal.tensorCompLeft D.obj D.comul D.mul = C'
  generalize N.monoidal.tensorCompLeft D.obj D.unit D.comul = T'
  symm
  calc _ = 𝟙 _ ⊗≫ (N.monoidal.tensorUnit.rInvApp D.obj ◁ C.hom) ▷ D.mul ⊗≫
        (N.monoidal.tensorUnit.rInvApp D.obj ◁ T'.hom ▷ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ▷
            D.mul ⊗≫
        (unitPath D ◁ C'.inv) ▷ D.mul ⊗≫
        (N.monoidal.tensorUnit.rInvApp D.obj ◁ (T.inv ≫ T.hom)) ▷ D.mul ⊗≫
        (unitPath D ◁ C'.hom) ▷ D.mul ⊗≫
        (unitPath D ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul) ◁ A.hom ⊗≫
        unitPath D ◁ φ.hom ▷ D.mul ⊗≫ U.hom ▷ torus D ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (N.monoidal.tensorUnit.rInvApp D.obj ◁ C.hom) ▷ D.mul ⊗≫
        (N.monoidal.tensorUnit.rInvApp D.obj ◁ T'.hom ▷ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ▷
            D.mul ⊗≫
        (unitPath D ◁ (C'.inv ≫ C'.hom)) ▷ D.mul ⊗≫
        (unitPath D ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul) ◁ A.hom ⊗≫
        unitPath D ◁ φ.hom ▷ D.mul ⊗≫ U.hom ▷ torus D ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (N.monoidal.tensorUnit.rInvApp D.obj ◁ C.hom) ▷ D.mul ⊗≫
        N.monoidal.tensorUnit.rInvApp D.obj ◁
          (T'.hom ▷ (N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul) ≫
            (N.monoidal.tensorHom (𝟙 D.obj) D.unit ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul) ◁
              A.hom) ⊗≫
        unitPath D ◁ φ.hom ▷ D.mul ⊗≫ U.hom ▷ torus D ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- **An automorphism carried to the second input is its loop at the frame.** -/
theorem eq_loopFrame {x : Aut (torus D)} (hx : x ∈ carriedRight h)
    (z : Aut ((N.monoidal.tensorUnit.rInvApp D.obj ≫
      N.monoidal.tensorHom (𝟙 D.obj) ((D.unit ≫ D.comul) ≫ D.mul)) ≫ D.mul))
    (hz : z.hom = (N.monoidal.tensorUnit.rInvApp D.obj ◁
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj))
        ((α_ D.unit D.comul D.mul).hom ≫ D.unit ◁ x.hom ≫ (α_ D.unit D.comul D.mul).inv)) ▷ D.mul) :
    x = carryHom (loopFrameIso D (rigidityLaw_of_isRibbon h)) z := by
  refine Iso.ext ?_
  rw [carryHom_hom, hz, eq_comm, Iso.inv_comp_eq, loopFrameIso_hom D h]
  have hm := (mem_carriedRight h).1 hx
  have hw : tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (D.unit ◁ x.hom) =
      (N.monoidal.tensorCompLeft D.obj D.unit (torus D)).hom ≫
        N.monoidal.tensorHom (𝟙 D.obj) D.unit ◁ tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) x.hom ≫
          (N.monoidal.tensorCompLeft D.obj D.unit (torus D)).inv := by
    exact tensorMap₂_whiskerLeft_right _ _ _
  have hid : tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (α_ D.unit D.comul D.mul).inv ≫
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (α_ D.unit D.comul D.mul).hom = 𝟙 _ := by
    rw [← tensorMap₂_comp, Iso.inv_hom_id, Category.comp_id, tensorMap₂_id]
  rw [← Category.comp_id (𝟙 (𝟙 D.obj)), tensorMap₂_comp, ← Category.comp_id (𝟙 (𝟙 D.obj)),
    tensorMap₂_comp, Category.comp_id, Category.comp_id, hw]
  generalize tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (α_ D.unit D.comul D.mul).hom = a
    at hid ⊢
  generalize tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (α_ D.unit D.comul D.mul).inv = a'
    at hid ⊢
  generalize tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) x.hom = t at hm ⊢
  generalize iotaR h = I at hm ⊢
  generalize x.hom = y at hm ⊢
  generalize N.monoidal.tensorCompLeft D.obj D.unit (torus D) = T at hid ⊢
  generalize unitSection D = U
  have hm' : t ▷ D.mul ≫ I.inv = I.inv ≫ D.mul ◁ y := by
    rw [Iso.comp_inv_eq, Category.assoc, hm, Iso.inv_hom_id_assoc]
  calc _ = 𝟙 _ ⊗≫ (N.monoidal.tensorUnit.rInvApp D.obj ◁
          (a ≫ T.hom ≫ N.monoidal.tensorHom (𝟙 D.obj) D.unit ◁ t ≫ T.inv ≫ (a' ≫ a) ≫ T.hom)) ▷
            D.mul ⊗≫
        unitPath D ◁ I.inv ⊗≫ U.hom ▷ torus D ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (N.monoidal.tensorUnit.rInvApp D.obj ◁ (a ≫ T.hom)) ▷ D.mul ⊗≫
        unitPath D ◁ (t ▷ D.mul ≫ I.inv) ⊗≫ U.hom ▷ torus D ⊗≫ 𝟙 _ := by
      rw [hid, Category.id_comp, Iso.inv_hom_id, Category.comp_id]; bicategory
    _ = 𝟙 _ ⊗≫ (N.monoidal.tensorUnit.rInvApp D.obj ◁ (a ≫ T.hom)) ▷ D.mul ⊗≫
        unitPath D ◁ I.inv ⊗≫ ((unitPath D ≫ D.mul) ◁ y ≫ U.hom ▷ torus D) ⊗≫ 𝟙 _ := by
      rw [hm']; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end BordismPresentation.MappingClass
