/-
The lantern on a product followed by a coproduct.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Snake
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.TubeLantern
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Natural
import Canon.Lemmas.BordismPresentation.Presentation.Planar.RightLinear
import Canon.Lemmas.BordismPresentation.Presentation.Planar.SegmentSides

/-!
# The lantern on `m ≫ Δ`

Tensoring with an identity and capping the second output with the new factor makes `m ≫ Δ` the
product of three inputs, and loses nothing.  It carries II to the twist of the last pair, II read
past the braiding of `m` to that of the skipped pair, the twist of the neck to that of the first
pair and the twists of the four ends to those of the inputs and of the output.  So the lantern of
three inputs is a relation on `m ≫ Δ`.

## Main definitions

* `BordismPresentation.MappingClass.capHom`: the homomorphism.
* `BordismPresentation.MappingClass.braidedSegment`: II read past the braiding.

## Main results

* `BordismPresentation.MappingClass.capHom_injective`.
* `BordismPresentation.MappingClass.neck_lantern`: **the relation.**
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

variable {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N)

/-- The second of two factors capped. -/
abbrev capTail : N.monoidal.tensorObj D.obj D.obj ⟶ D.obj :=
  N.monoidal.tensorHom (𝟙 D.obj) D.counit ≫ N.monoidal.tensorUnit.rApp D.obj

/-- A capped copants is a cylinder. -/
def comulCapIso (hB : D.BiadjointLaw) : D.comul ≫ capTail D ≅ 𝟙 D.obj :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (counitRightIso D hB) _ ≪≫ (rightUnitorApp D).counit

/-- `m ≫ Δ` capped at the second output is `m`. -/
def segmentCapIso (hB : D.BiadjointLaw) : (D.mul ≫ D.comul) ≫ capTail D ≅ D.mul :=
  α_ _ _ _ ≪≫ whiskerLeftIso D.mul (comulCapIso D hB) ≪≫ ρ_ _

/-- A copants next to the new factor, capped, is `m`. -/
def capLastIso (hR : D.RigidityLaw) (hB : D.BiadjointLaw) :
    N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫
      capSecond D ≫ N.monoidal.tensorUnit.rApp D.obj ≅ D.mul :=
  whiskerLeftIso _
      (whiskerRightIso (whiskerLeftIso _ (N.monoidal.tensorCompLeft D.obj D.mul D.counit)) _ ≪≫
        whiskerRightIso (α_ _ _ _).symm _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (frobeniusatorRightIso D hR) _ ≪≫ segmentCapIso D hB

/-- `m ≫ Δ` next to the new factor, capped, is the product of three inputs. -/
def capIso (hR : D.RigidityLaw) (hB : D.BiadjointLaw) :
    N.monoidal.tensorHom (D.mul ≫ D.comul) (𝟙 D.obj) ≫
      capSecond D ≫ N.monoidal.tensorUnit.rApp D.obj ≅ product₃ D :=
  whiskerRightIso (N.monoidal.tensorCompRight D.mul D.comul D.obj) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (capLastIso D hR hB)

/-- Automorphisms of `m ≫ Δ` on the product of three inputs. -/
def capHom (hR : D.RigidityLaw) (hB : D.BiadjointLaw) :
    Aut (D.mul ≫ D.comul) →* Aut (product₃ D) :=
  (carryHom (capIso D hR hB)).comp ((afterHom _ _).comp
    ((tensorAut N.monoidal.toTensorAssociator).comp
      (MonoidHom.inl (Aut (D.mul ≫ D.comul)) (Aut (𝟙 D.obj)))))

theorem capHom_hom (hR : D.RigidityLaw) (hB : D.BiadjointLaw) (x : Aut (D.mul ≫ D.comul)) :
    (capHom D hR hB x).hom = (capIso D hR hB).inv ≫
      tensorMap₂ N.monoidal.tensor x.hom (𝟙 (𝟙 D.obj)) ▷
        (capSecond D ≫ N.monoidal.tensorUnit.rApp D.obj) ≫ (capIso D hR hB).hom :=
  rfl

/-- **Capping loses nothing.** -/
theorem capHom_injective (hR : D.RigidityLaw) (hB : D.BiadjointLaw) :
    Function.Injective (capHom D hR hB) := fun x y e => by
  refine Iso.ext (eq_of_capSecond hR hB (whiskerRight_injective (N.monoidal.tensorUnit.rApp D.obj)
    (N.monoidal.tensorUnit.rightUnitor.inv.app D.obj) (rightUnitorApp D).unit ?_))
  have e' := congrArg Iso.hom e
  rw [capHom_hom, capHom_hom, cancel_epi, cancel_mono] at e'
  simpa only [whiskerRight_comp, cancel_epi, cancel_mono] using e'

/-- A cell of `m` before the copants acts on the first pair. -/
theorem capHom_afterHom (hR : D.RigidityLaw) (hB : D.BiadjointLaw) (y : Aut D.mul) :
    capHom D hR hB (afterHom D.mul D.comul y) =
      afterHom _ D.mul (tensorAut N.monoidal.toTensorAssociator (y, (1 : Aut (𝟙 D.obj)))) := by
  refine Iso.ext ?_
  rw [capHom_hom, afterHom_hom, afterHom_hom, tensorAut_hom, tensorMap₂_whiskerRight_left]
  change _ = tensorMap₂ N.monoidal.tensor y.hom (𝟙 (𝟙 D.obj)) ▷ D.mul
  simp only [capIso, Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerLeftIso_hom, Category.assoc, comp_whiskerRight,
    inv_hom_whiskerRight_assoc]
  calc _ = N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ (capLastIso D hR hB).inv ≫
        tensorMap₂ N.monoidal.tensor y.hom (𝟙 (𝟙 D.obj)) ▷
            (N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫ capSecond D ≫
              N.monoidal.tensorUnit.rApp D.obj) ≫
          N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ (capLastIso D hR hB).hom := by simp
    _ = _ := by rw [← whisker_exchange]; simp

/-- The last two of three factors multiplied. -/
abbrev mulLast : N.monoidal.tensorObj (N.monoidal.tensorObj D.obj D.obj) D.obj ⟶
    N.monoidal.tensorObj D.obj D.obj :=
  N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul

/-- A cell which commutes with a multiplication on the right acts on the right bracketing, as
the cell capped. -/
theorem capHom_of_isLinearRight (hR : D.RigidityLaw) (hB : D.BiadjointLaw)
    (x : Aut (D.mul ≫ D.comul)) (hx : IsLinearRight D x.hom) :
    (capHom D hR hB x).hom = atLeft D.mul D.assoc (rightOuter D.mul
      ((segmentCapIso D hB).inv ≫ x.hom ▷ capTail D ≫ (segmentCapIso D hB).hom)) := by
  unfold IsLinearRight at hx
  rw [capHom_hom, atLeft, rightOuter]
  generalize x.hom = X at hx ⊢
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (N.monoidal.tensorCompRight D.mul D.comul D.obj).inv ≫
    tensorMap₂ N.monoidal.tensor X (𝟙 (𝟙 D.obj)) ≫
      (N.monoidal.tensorCompRight D.mul D.comul D.obj).hom := ⟨_, rfl⟩
  rw [← hY] at hx
  have hT : tensorMap₂ N.monoidal.tensor X (𝟙 (𝟙 D.obj)) =
      (N.monoidal.tensorCompRight D.mul D.comul D.obj).hom ≫ Y ≫
        (N.monoidal.tensorCompRight D.mul D.comul D.obj).inv := by simp [hY]
  have hmid : 𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul ≫ D.comul) ⊗≫
      N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ D.frobeniusatorRightInv ⊗≫ Y ▷ mulLast D ⊗≫
        N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ D.frobeniusatorRight ⊗≫
          𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul ≫ D.comul) =
      𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul ≫ D.comul) ⊗≫ D.assoc.hom ▷ D.comul ⊗≫
        mulLast D ◁ X ⊗≫ D.assoc.inv ▷ D.comul ⊗≫
          𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul ≫ D.comul) := by
    calc _ = 𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul ≫ D.comul) ⊗≫
          (D.assoc.hom ≫ D.assoc.inv) ▷ D.comul ⊗≫
            N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ D.frobeniusatorRightInv ⊗≫ Y ▷ mulLast D ⊗≫
              N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ D.frobeniusatorRight ⊗≫
                𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul ≫ D.comul) := by
          rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul ≫ D.comul) ⊗≫
          D.assoc.hom ▷ D.comul ⊗≫
          (𝟙 (mulLast D ≫ D.mul ≫ D.comul) ⊗≫ mulLast D ◁ X ⊗≫ D.assoc.inv ▷ D.comul ⊗≫
            𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul ≫ D.comul)) ⊗≫
              𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul ≫ D.comul) := by
          rw [hx]; bicategory
      _ = _ := by bicategory
  rw [hT]
  simp only [capIso, capLastIso, Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerLeftIso_hom, Iso.symm_hom, Iso.symm_inv,
    Category.assoc, comp_whiskerRight, whiskerLeft_comp, inv_hom_whiskerRight_assoc,
    frobeniusatorRightIso]
  generalize hJ : N.monoidal.tensorCompLeft D.obj D.mul D.counit = J
  calc _ = 𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul) ⊗≫
        N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ (segmentCapIso D hB).inv ⊗≫
        N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ D.frobeniusatorRightInv ▷ capTail D ⊗≫
        (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫
          N.monoidal.assocApp D.obj D.obj D.obj) ◁ J.inv ▷ N.monoidal.tensorUnit.rApp D.obj ⊗≫
        (Y ▷ (N.monoidal.assocApp D.obj D.obj D.obj ≫
            N.monoidal.tensorHom (𝟙 D.obj) (D.mul ≫ D.counit)) ≫
          (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ N.monoidal.tensorHom D.comul (𝟙 D.obj)) ◁
            (N.monoidal.assocApp D.obj D.obj D.obj ◁ J.hom)) ▷
              N.monoidal.tensorUnit.rApp D.obj ⊗≫
        N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ D.frobeniusatorRight ▷ capTail D ⊗≫
        N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ (segmentCapIso D hB).hom := by
        bicategory
    _ = 𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul) ⊗≫
        N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ (segmentCapIso D hB).inv ⊗≫
        N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ D.frobeniusatorRightInv ▷ capTail D ⊗≫
        (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫
          N.monoidal.assocApp D.obj D.obj D.obj) ◁ (J.inv ≫ J.hom) ▷
            N.monoidal.tensorUnit.rApp D.obj ⊗≫
        Y ▷ (mulLast D ≫ N.monoidal.tensorHom (𝟙 D.obj) D.counit) ▷
          N.monoidal.tensorUnit.rApp D.obj ⊗≫
        N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ D.frobeniusatorRight ▷ capTail D ⊗≫
        N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ (segmentCapIso D hB).hom := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul) ⊗≫
        N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ (segmentCapIso D hB).inv ⊗≫
        (𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul ≫ D.comul) ⊗≫
          N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ D.frobeniusatorRightInv ⊗≫ Y ▷ mulLast D ⊗≫
            N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ D.frobeniusatorRight ⊗≫
              𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul ≫ D.comul)) ▷ capTail D ⊗≫
        N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ (segmentCapIso D hB).hom := by
        rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul) ⊗≫
        (N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ (segmentCapIso D hB).inv ⊗≫
          D.assoc.hom ▷ (D.comul ≫ capTail D) ⊗≫
            𝟙 (mulLast D ≫ (D.mul ≫ D.comul) ≫ capTail D)) ⊗≫
          mulLast D ◁ X ▷ capTail D ⊗≫
          D.assoc.inv ▷ (D.comul ≫ capTail D) ⊗≫
            N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ (segmentCapIso D hB).hom := by
        rw [hmid]; bicategory
    _ = 𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul) ⊗≫
        ((N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul) ◁ (comulCapIso D hB).inv ≫
          D.assoc.hom ▷ (D.comul ≫ capTail D)) ⊗≫
          mulLast D ◁
            X ▷ capTail D ⊗≫
          (D.assoc.inv ▷ (D.comul ≫ capTail D) ≫
            (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul) ◁ (comulCapIso D hB).hom) ⊗≫
          𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul) := by
        simp only [segmentCapIso, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
          whiskerLeftIso_inv]
        bicategory
    _ = _ := by
        rw [whisker_exchange, ← whisker_exchange D.assoc.inv]
        simp only [segmentCapIso, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
          whiskerLeftIso_inv]
        bicategory

/-- A cell of `m ≫ Δ` conjugated by the braiding. -/
def braidConj : Aut (D.mul ≫ D.comul) →* Aut (D.mul ≫ D.comul) :=
  (carryHom (whiskerRightIso D.braid D.comul ≪≫ α_ _ _ _).symm).comp
    (beforeHom (N.symmetric.braiding.bApp D.obj D.obj) (D.mul ≫ D.comul))

/-- II read past the braiding of `m`. -/
def braidedSegment (h : D.IsRibbon) : Aut (D.mul ≫ D.comul) :=
  braidConj D (segmentTwist D h)

/-- A cell read past a 1-cell before `m` is read past it on the first two inputs. -/
theorem capHom_before (hR : D.RigidityLaw) (hB : D.BiadjointLaw)
    (q : N.monoidal.tensorObj D.obj D.obj ⟶ N.monoidal.tensorObj D.obj D.obj)
    (c : D.mul ≅ q ≫ D.mul) (x : Aut (D.mul ≫ D.comul)) :
    capHom D hR hB (carryHom (whiskerRightIso c D.comul ≪≫ α_ _ _ _).symm
        (beforeHom q _ x)) =
      carryHom (whiskerRightIso (N.monoidal.tensorHomIso c (Iso.refl (𝟙 D.obj)) ≪≫
          N.monoidal.tensorCompRight q D.mul D.obj) D.mul ≪≫ α_ _ _ _).symm
        (beforeHom (N.monoidal.tensorHom q (𝟙 D.obj)) (product₃ D) (capHom D hR hB x)) := by
  refine Iso.ext ?_
  have hα : tensorMap₂ N.monoidal.tensor (α_ q D.mul D.comul).inv (𝟙 (𝟙 D.obj)) =
      (N.monoidal.tensorCompRight (q ≫ D.mul) D.comul D.obj ≪≫
        whiskerRightIso (N.monoidal.tensorCompRight q D.mul D.obj) _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (N.monoidal.tensorCompRight D.mul D.comul D.obj).symm ≪≫
            (N.monoidal.tensorCompRight q (D.mul ≫ D.comul) D.obj).symm).inv :=
    congrArg Iso.inv (Iso.ext (α := N.monoidal.tensorHomIso (α_ q D.mul D.comul) (Iso.refl _))
      (tensorMap₂_associator_left _ q D.mul D.comul))
  simp only [capHom_hom, carryHom_hom, beforeHom_hom, Iso.symm_hom, Iso.symm_inv,
    Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv, tensorMap₂_comp_id,
    tensorMap₂_whiskerRight_left, tensorMap₂_whiskerLeft_left, tensorMap₂_associator_left,
    capIso, whiskerLeftIso_hom, whiskerLeftIso_inv, hα]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, TensorAssociator.tensorHomIso]
  change _ = (tensorMap₂ N.monoidal.tensor c.hom (𝟙 (𝟙 D.obj)) ≫ _) ▷ _ ≫ _ ≫ _ ≫ _ ≫
    (_ ≫ tensorMap₂ N.monoidal.tensor c.inv (𝟙 (𝟙 D.obj))) ▷ _
  generalize tensorMap₂ N.monoidal.tensor c.hom (𝟙 (𝟙 D.obj)) = K
  generalize tensorMap₂ N.monoidal.tensor c.inv (𝟙 (𝟙 D.obj)) = K'
  generalize tensorMap₂ N.monoidal.tensor x.hom (𝟙 (𝟙 D.obj)) = X
  simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
  calc _ = 𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul) ⊗≫
        (N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ (capLastIso D hR hB).inv ≫
          (K ≫ (N.monoidal.tensorCompRight q D.mul D.obj).hom) ▷
            (N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫ capSecond D ≫
              N.monoidal.tensorUnit.rApp D.obj)) ⊗≫
        N.monoidal.tensorHom q (𝟙 D.obj) ◁
          ((N.monoidal.tensorCompRight D.mul D.comul D.obj).inv ≫ X ≫
            (N.monoidal.tensorCompRight D.mul D.comul D.obj).hom) ▷
              (capSecond D ≫ N.monoidal.tensorUnit.rApp D.obj) ⊗≫
        (((N.monoidal.tensorCompRight q D.mul D.obj).inv ≫ K') ▷
            (N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫ capSecond D ≫
              N.monoidal.tensorUnit.rApp D.obj) ≫
          N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ (capLastIso D hR hB).hom) ⊗≫
        𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul) := by bicategory
    _ = _ := by
        rw [whisker_exchange,
          ← whisker_exchange (_ ≫ K') (capLastIso D hR hB).hom]
        bicategory

/-- A cell read past the braiding of `m` has the first two inputs exchanged. -/
theorem capHom_braidedSegment (h : D.IsRibbon) :
    capHom D (rigidityLaw_of_isRibbon h) (biadjointLaw_of_isRibbon h) (braidedSegment D h) =
      carryHom (innerBraid D.mul D.braid).symm
        (beforeHom (N.monoidal.tensorHom (N.symmetric.braiding.bApp D.obj D.obj) (𝟙 D.obj))
          (product₃ D) (capHom D (rigidityLaw_of_isRibbon h) (biadjointLaw_of_isRibbon h)
              (segmentTwist D h))) :=
  capHom_before D _ _ _ D.braid (segmentTwist D h)

/-- Loops at the sources. -/
theorem capHom_sourceHom (hR : D.RigidityLaw) (hB : D.BiadjointLaw)
    (p : Aut (𝟙 (N.monoidal.tensorObj D.obj D.obj))) :
    (capHom D hR hB (sourceHom _ p)).hom =
      inLoop (pairLoop N.monoidal.toTensorAssociator p.hom (𝟙 (𝟙 D.obj))) (product₃ D) := by
  rw [capHom_hom, sourceHom_hom, tensorMap₂_inLoop_left, ← inLoop_comp₁, inLoop_natural,
    Iso.inv_hom_id_assoc]

/-- The twist of the first output becomes that of the product. -/
theorem capHom_targetHom_first (hR : D.RigidityLaw) (hB : D.BiadjointLaw) :
    capHom D hR hB (targetHom _ (factorAut D D.twist 1)) =
      targetHom (product₃ D) D.twist := by
  refine Iso.ext ?_
  have e : inLoop (pairLoop N.monoidal.toTensorAssociator
      (pairLoop N.monoidal.toTensorAssociator D.twist.hom (𝟙 (𝟙 D.obj))) (𝟙 (𝟙 D.obj)))
      (capSecond D ≫ N.monoidal.tensorUnit.rApp D.obj) =
      outLoop (capSecond D ≫ N.monoidal.tensorUnit.rApp D.obj) D.twist.hom := by
    rw [outLoop_comp₂ (capSecond D), ← inLoop_rApp, inLoop_comp₁, ← outLoop_whiskerRight]
    congr 1
    rw [capSecond, inLoop_comp₁, inLoop_assocApp, outLoop_whiskerRight, pairLoop_id,
      ← outLoop_tensor_first, ← outLoop_comp₂]
  change (capIso D hR hB).inv ≫ tensorMap₂ N.monoidal.tensor (outLoop (D.mul ≫ D.comul)
      (pairLoop N.monoidal.toTensorAssociator D.twist.hom (𝟙 (𝟙 D.obj)))) (𝟙 (𝟙 D.obj)) ▷ _ ≫
    (capIso D hR hB).hom = outLoop _ D.twist.hom
  rw [tensorMap₂_outLoop_left, outLoop_whiskerRight, e, ← outLoop_comp₂, outLoop_natural,
    Iso.inv_hom_id_assoc]

/-- The twist of the second output becomes that of the third input. -/
theorem capHom_targetHom_second (hR : D.RigidityLaw) (hB : D.BiadjointLaw) (hL : D.RibbonLaw) :
    (capHom D hR hB (targetHom _ (factorAut D 1 D.twist))).hom =
      loop₃ D.mul D.twist.hom := by
  have hme : inLoop (pairLoop N.monoidal.toTensorAssociator D.twist.hom (𝟙 (𝟙 D.obj)))
      (D.mul ≫ D.counit) =
        inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) D.twist.hom)
          (D.mul ≫ D.counit) := by
    simp only [inLoop, pairLoop, comp_whiskerRight]
    rw [hL]
  have e : ∀ x y : 𝟙 D.obj ⟶ 𝟙 D.obj,
      inLoop (pairLoop N.monoidal.toTensorAssociator
          (pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) x) y) (capSecond D) =
        N.monoidal.assocApp D.obj D.obj D.obj ◁ tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj))
          (inLoop (pairLoop N.monoidal.toTensorAssociator x y) (D.mul ≫ D.counit)) := fun x y => by
    rw [inLoop_comp₁, inLoop_assocApp, outLoop_whiskerRight, tensorMap₂_inLoop_right]
  have e' : inLoop (pairLoop N.monoidal.toTensorAssociator
      (pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) D.twist.hom) (𝟙 (𝟙 D.obj)))
      (capSecond D) = inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 _)) D.twist.hom)
        (capSecond D) := by
    rw [e, hme, ← e, pairLoop_id]
  change (capIso D hR hB).inv ≫ tensorMap₂ N.monoidal.tensor (outLoop (D.mul ≫ D.comul)
      (pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) D.twist.hom)) (𝟙 (𝟙 D.obj)) ▷ _ ≫
    (capIso D hR hB).hom = _
  rw [tensorMap₂_outLoop_left, outLoop_whiskerRight, inLoop_comp₁, e', ← inLoop_comp₁,
    ← outLoop_whiskerRight, outLoop_tensor_second, ← inLoop_comp₁, inLoop_natural,
    Iso.inv_hom_id_assoc, loop₃, pairLoop_id]

/-- A loop passes the inverse right unitor. -/
theorem outLoop_rightUnitorInv (x : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    outLoop (rightUnitorApp D).inv
        (pairLoop N.monoidal.toTensorAssociator x (𝟙 (𝟙 _))) =
      inLoop x (rightUnitorApp D).inv := by
  refine whiskerRight_injective (N.monoidal.tensorUnit.rApp D.obj) _ (rightUnitorApp D).unit ?_
  rw [outLoop_whiskerRight, inLoop_rApp, ← outLoop_comp₂, ← inLoop_comp₁]
  have h := inLoop_natural x (rightUnitorApp D).counit.hom
  have h' := outLoop_natural (rightUnitorApp D).counit.hom x
  rw [outLoop_one, ← h, cancel_mono] at h'
  exact h'

/-- After the cap at the second output the loop on the middle circle is the loop at the second
input. -/
theorem middleCircle_capTail (hB : D.BiadjointLaw) (x : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj))
        (outLoop D.comul (pairLoop N.monoidal.toTensorAssociator x (𝟙 (𝟙 D.obj)))) ▷
        ((N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫
          capTail D) =
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (inLoop x D.comul) ▷
        ((N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫
          capTail D) := by
  have h₁ : outLoop D.comul (pairLoop N.monoidal.toTensorAssociator x (𝟙 (𝟙 D.obj))) ▷
        N.monoidal.tensorHom (𝟙 D.obj) D.counit =
      inLoop x D.comul ▷ N.monoidal.tensorHom (𝟙 D.obj) D.counit := by
    let j : D.comul ≫ N.monoidal.tensorHom (𝟙 D.obj) D.counit ≅ (rightUnitorApp D).inv :=
      counitRightIso D hB
    rw [outLoop_whiskerRight, ← outLoop_tensor_first, ← outLoop_comp₂, ← inLoop_comp₁,
      ← cancel_mono j.hom, outLoop_natural, inLoop_natural, outLoop_rightUnitorInv]
  have h₂ := congrArg (fun t => tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) t) h₁
  simp only [tensorMap₂_whiskerRight_right] at h₂
  rw [cancel_epi, cancel_mono] at h₂
  let i₁ : N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ N.monoidal.tensorHom (𝟙 D.obj) D.counit ≅
      N.monoidal.tensorHom (N.monoidal.tensorHom (𝟙 D.obj) (𝟙 D.obj)) D.counit ≫
        N.monoidal.tensorHom D.mul (𝟙 N.monoidal.tensorUnit.unit) :=
    tensorator N.monoidal.tensor D.mul (𝟙 D.obj) (𝟙 D.obj) D.counit ≪≫
      N.monoidal.tensorHomIso
        (ρ_ D.mul ≪≫ (λ_ D.mul).symm ≪≫
          whiskerRightIso (N.monoidal.tensorIdIso D.obj D.obj).symm D.mul)
        (λ_ D.counit ≪≫ (ρ_ D.counit).symm) ≪≫
      (tensorator N.monoidal.tensor (N.monoidal.tensorHom (𝟙 D.obj) (𝟙 D.obj)) D.mul D.counit
        (𝟙 _)).symm
  let i : (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫
      capTail D ≅ N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom (𝟙 D.obj) D.counit) ≫
        (N.monoidal.assocInvApp D.obj D.obj N.monoidal.tensorUnit.unit ≫
          N.monoidal.tensorHom D.mul (𝟙 N.monoidal.tensorUnit.unit)) ≫
            N.monoidal.tensorUnit.rApp D.obj :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso _ i₁ ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (N.monoidal.assocInvNat (𝟙 D.obj) (𝟙 D.obj) D.counit).symm _ ≪≫
        α_ _ _ _) _ ≪≫ α_ _ _ _
  rw [← cancel_mono (_ ◁ i.hom), ← whisker_exchange, ← whisker_exchange]
  simp only [whiskerRight_comp, h₂]

/-- Capped at the second output, II is the twist of the second input. -/
theorem segmentTwist_capped (h : D.IsRibbon) :
    (segmentCapIso D (biadjointLaw_of_isRibbon h)).inv ≫ (segmentTwist D h).hom ▷ capTail D ≫
        (segmentCapIso D (biadjointLaw_of_isRibbon h)).hom =
      secondLoop D.mul D.twist.hom := by
  have hB := biadjointLaw_of_isRibbon h
  have e : (N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁
      inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj))
        (pairLoop N.monoidal.toTensorAssociator D.twist.hom (𝟙 (𝟙 D.obj))))
        (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj))) ▷
          capTail D =
      inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) D.twist.hom)
        (N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫
          N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ▷
          capTail D := by
    rw [← outLoop_whiskerRight, ← tensorMap₂_outLoop_right, inLoop_comp₁,
      ← tensorMap₂_inLoop_right, ← cancel_mono (α_ _ _ _).hom, associator_naturality_left,
      associator_naturality_left, middleCircle_capTail D hB]
  rw [segmentTwist_hom, dehnTwistII_eq, segmentLoopLeft, comp_whiskerRight, comp_whiskerRight, e,
    ← comp_whiskerRight, inLoop_natural, ← comp_whiskerRight,
      reassoc_of% (rigidityLaw_of_isRibbon h).1.2,
    ← inLoop_comp₁, inLoop_natural, Iso.inv_hom_id_assoc, secondLoop]

/-- II is the twist of the last pair. -/
theorem capHom_segmentTwist (h : D.IsRibbon) :
    capHom D (rigidityLaw_of_isRibbon h) (biadjointLaw_of_isRibbon h) (segmentTwist D h) = lastAut D
        := by
  refine Iso.ext ?_
  rw [capHom_of_isLinearRight D _ _ _ (by
      rw [segmentTwist_hom, dehnTwistII_eq, (segmentLoopLeft_eq_right h).1]
      exact isLinearRight_segmentLoopRight h _),
    segmentTwist_capped, atLeft_rightOuter_secondLoop]
  rfl

/-- **The lantern on `m ≫ Δ`**: the neck, II past the braiding and II make the twists of the four
ends. -/
theorem neck_lantern (h : D.IsRibbon)
    (h' : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid) :
    afterHom D.mul D.comul (targetHom D.mul D.twist) * braidedSegment D h * segmentTwist D h =
      targetHom _ (factorAut D D.twist 1) * targetHom _ (factorAut D 1 D.twist) *
        sourceHom _ (factorAut D 1 D.twist) * sourceHom _ (factorAut D D.twist 1) := by
  refine capHom_injective D (rigidityLaw_of_isRibbon h) (biadjointLaw_of_isRibbon h) (Iso.ext ?_)
  simp only [map_mul, capHom_afterHom, capHom_braidedSegment, capHom_segmentTwist,
    capHom_targetHom_first, aut_mul_hom, capHom_sourceHom,
    capHom_targetHom_second D _ _ (ribbonLaw_of_isRibbon h)]
  exact lantern_of_hexagons N.sylleptic.compatR (hexagonLaw_of_isRibbon h) h'
      (balanceLaw_of_isRibbon h)

end BordismPresentation.MappingClass
