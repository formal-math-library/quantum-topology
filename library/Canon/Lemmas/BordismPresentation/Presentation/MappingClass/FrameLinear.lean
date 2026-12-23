/-
The left Frobeniusator as the left frame sliding through the product.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Frame
import Canon.Lemmas.BordismPresentation.Presentation.Planar.CopantsLinear
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The left frame slides through the product

The left frame `r⁻¹ ≫ (1 ⊗ uΔ) ≫ a⁻¹ ≫ (m ⊗ 1)` slides through a product on the left by
structure cells, the associator and the right unitor of the product: the last enters only
through the automorphism of `m` that makes `ρ` compatible with the slide of the unit.  Read on
the copants by the isomorphism of the frame, this slide is the left Frobeniusator.

## Main definitions

* `BordismPresentation.MappingClass.frameSlide`: the slide; it involves no unit or counit of
  `m ⊣ Δ`.

## Main results

* `BordismPresentation.MappingClass.frobeniusatorLeft_eq_frameSlide`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

/-- The isomorphism of a frame, regrouped at the inserted unit. -/
theorem frame_regroup {B : Type u} [Bicategory.{w, v} B] {a b c e f : B} {r : a ⟶ b} {uu : b ⟶ c}
    {R : b ⟶ a} {d : a ⟶ e} {m : c ⟶ a} {g : c ⟶ f} {n : f ⟶ e} {w' : b ⟶ f}
    (T : w' ≅ uu ≫ g) (φ : g ≫ n ≅ m ≫ d) (ρ' : uu ≫ m ≅ R) (k : r ≫ R ≅ 𝟙 a) :
    (whiskerLeftIso r (whiskerRightIso T n ≪≫ α_ uu g n ≪≫ whiskerLeftIso uu φ ≪≫
        (α_ uu m d).symm ≪≫ whiskerRightIso ρ' d) ≪≫
      (α_ r R d).symm ≪≫ whiskerRightIso k d ≪≫ λ_ d).hom =
    (whiskerLeftIso r (whiskerRightIso T n ≪≫ α_ uu g n) ≪≫ (α_ r uu (g ≫ n)).symm).hom ≫
      (r ≫ uu) ◁ φ.hom ≫ (α_ (r ≫ uu) m d).inv ≫
        (α_ r uu m ≪≫ whiskerLeftIso r ρ' ≪≫ k).hom ▷ d ≫ (λ_ d).hom := by
  simp

variable {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N)

/-- A unit inserted at the second input: `r⁻¹ ≫ (1 ⊗ u)`. -/
abbrev unitSecond : D.obj ⟶ N.monoidal.tensorObj D.obj D.obj :=
  N.monoidal.tensorUnit.rightUnitor.inv.app D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.unit

/-- A component of the counit of the right unitor. -/
def rightUnitorCounitApp (X : N.carrier) :
    N.monoidal.tensorUnit.rightUnitor.inv.app X ≫ N.monoidal.tensorUnit.rApp X ≅ 𝟙 X where
  hom := N.monoidal.tensorUnit.rightUnitor.counit.hom.as.app X
  inv := N.monoidal.tensorUnit.rightUnitor.counit.inv.as.app X
  hom_inv_id := congrArg (fun t => t.as.app X)
    N.monoidal.tensorUnit.rightUnitor.counit.hom_inv_id
  inv_hom_id := congrArg (fun t => t.as.app X)
    N.monoidal.tensorUnit.rightUnitor.counit.inv_hom_id

/-- A component of the unit of the right unitor. -/
def rightUnitorUnitApp (X : N.carrier) :
    𝟙 (N.monoidal.tensorObj X N.monoidal.tensorUnit.unit) ≅
      N.monoidal.tensorUnit.rApp X ≫ N.monoidal.tensorUnit.rightUnitor.inv.app X where
  hom := N.monoidal.tensorUnit.rightUnitor.unit.hom.as.app X
  inv := N.monoidal.tensorUnit.rightUnitor.unit.inv.as.app X
  hom_inv_id := congrArg (fun t => t.as.app X) N.monoidal.tensorUnit.rightUnitor.unit.hom_inv_id
  inv_hom_id := congrArg (fun t => t.as.app X) N.monoidal.tensorUnit.rightUnitor.unit.inv_hom_id

/-- A unit inserted in the second of two factors is one inserted after both. -/
def rightUnitorInvTensor (X Y : N.carrier) :
    N.monoidal.tensorHom (𝟙 X) (N.monoidal.tensorUnit.rightUnitor.inv.app Y) ≫
        N.monoidal.assocInvApp X Y N.monoidal.tensorUnit.unit ≅
      N.monoidal.tensorUnit.rightUnitor.inv.app (N.monoidal.tensorObj X Y) :=
  whiskerLeftIso _ ((ρ_ _).symm ≪≫
      whiskerLeftIso _ (rightUnitorUnitApp (N.monoidal.tensorObj X Y) ≪≫
        whiskerRightIso (N.monoidal.twoUnitors.rho X Y) _ ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (N.monoidal.assocCounitIso X Y _) _ ≪≫ λ_ _) ≪≫
    (α_ _ _ _).symm ≪≫
      whiskerRightIso ((N.monoidal.tensorCompLeft X _ _).symm ≪≫
        N.monoidal.tensorHomIso (Iso.refl _) (rightUnitorCounitApp Y) ≪≫
          N.monoidal.tensorIdIso X Y) _ ≪≫ λ_ _

/-- A product on the first input passes a unit at the second. -/
def unitPass :
    N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom (𝟙 D.obj) D.unit) ≫
        N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj) ≅
      (N.monoidal.assocInvApp D.obj D.obj N.monoidal.tensorUnit.unit ≫
          N.monoidal.tensorHom D.mul (𝟙 N.monoidal.tensorUnit.unit)) ≫
        N.monoidal.tensorHom (𝟙 D.obj) D.unit :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (N.monoidal.assocInvNat (𝟙 D.obj) (𝟙 D.obj) D.unit) _ ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso _
      (whiskerRightIso (N.monoidal.tensorHomIso (N.monoidal.tensorIdIso D.obj D.obj)
          (Iso.refl D.unit)) _ ≪≫
        (N.monoidal.tensorInterchange D.mul D.unit).symm) ≪≫
    (α_ _ _ _).symm

/-- A unit at the second input, passed by a product through structure cells. -/
def unitSecondSlide :
    N.monoidal.tensorHom (𝟙 D.obj) (unitSecond D) ≫
        (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≅
      D.mul ≫ unitSecond D :=
  whiskerRightIso (N.monoidal.tensorCompLeft D.obj _ _) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (unitPass D) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso ((α_ _ _ _).symm ≪≫
      whiskerRightIso (rightUnitorInvTensor D.obj D.obj) _ ≪≫
        (N.monoidal.tensorUnit.rightUnitor.inv.naturality D.mul).symm) _ ≪≫ α_ _ _ _

/-- A unit followed by the product is the identity, by `ρ`. -/
def unitSecondMul : unitSecond D ≫ D.mul ≅ 𝟙 D.obj :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ D.rightUnit ≪≫ rightUnitorCounitApp D.obj

/-- The left frame as a unit followed by `(1 ⊗ Δ) ≫ a⁻¹ ≫ (m ⊗ 1)`. -/
def leftFrameSplit :
    leftFrame D ≅ unitSecond D ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫
      (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) :=
  whiskerLeftIso _
      (whiskerRightIso (N.monoidal.tensorCompLeft D.obj D.unit D.comul) _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm

/-- The left frame slides through a product on the left. -/
def frameSlide :
    N.monoidal.tensorHom (𝟙 D.obj) (leftFrame D) ≫
        N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj) ≅
      D.mul ≫ leftFrame D :=
  carryAlong (leftFrameSplit D)
    (carryComp
      (unitSecondSlide D ≪≫ whiskerRightIso
        (carryDefect (unitSecondSlide D) (leftAssoc D).symm (unitSecondMul D)) (unitSecond D))
      (carryComp (comulLinear D) (leftTwice D).symm))

/-- **The left Frobeniusator is the frame sliding through the product.** -/
theorem frobeniusatorLeft_eq_frameSlide (h : D.IsRibbon) :
    D.frobeniusatorLeft =
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (leftFrameIso D (rigidityLaw_of_isRibbon h)).inv ▷
          _ ≫
        (frameSlide D).hom ≫ D.mul ◁ (leftFrameIso D (rigidityLaw_of_isRibbon h)).hom := by
  have hφ := carries_frobeniusatorLeft D (rigidityLaw_of_isRibbon h) (biadjointLaw_of_isRibbon h)
    (pentagonLaw_of_isRibbon h)
  have e : (leftFrameIso D (rigidityLaw_of_isRibbon h)).hom = (leftFrameSplit D).hom ≫
      unitSecond D ◁ D.frobeniusatorLeft ≫ (α_ _ _ _).inv ≫
        (unitSecondMul D).hom ▷ D.comul ≫ (λ_ D.comul).hom := by
    exact frame_regroup (N.monoidal.tensorCompLeft D.obj D.unit D.comul)
      (frobeniusatorLeftIso D (rigidityLaw_of_isRibbon h)) D.rightUnit (rightUnitorCounitApp D.obj)
  have hl : Carries (frameSlide D) (frobeniusatorLeftIso D (rigidityLaw_of_isRibbon h))
      (leftFrameIso D (rigidityLaw_of_isRibbon h)).hom := by
    rw [e]
    exact (carries_carryAlong _ _).comp ((hφ.whiskerLeft _).comp
      ((carries_associator _ _ _).inv.comp
        (((carries_carryDefect _ _ _).whiskerRight _).comp (carries_leftUnitor _))))
  unfold Carries at hl
  refine Eq.trans ?_ (congrArg
    (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (leftFrameIso D (rigidityLaw_of_isRibbon h)).inv ▷ _
        ≫ ·) hl)
  rw [← comp_whiskerRight_assoc, ← tensorMap₂_comp, Iso.inv_hom_id, Category.comp_id,
    tensorMap₂_id, id_whiskerRight, Category.id_comp]
  rfl

end BordismPresentation.MappingClass
