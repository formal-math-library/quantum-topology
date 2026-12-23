/-
The unit and counit of the copants and pants read at the left frame.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.LoopLift
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.FrameLinear
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# `ε` and `ε†` at the left frame

When the copants are written as their left frame, `ε†` opens a unit on the second input, opens a
loop at the cup of that input and reads the associator backwards; `ε` is the reverse.  No
Frobeniusator is left: it is the one in the isomorphism of the frame.

## Main definitions

* `BordismPresentation.loopAtCup`, `loopAtCupClose`: the cells `u ◁ ε†` and `u ◁ ε` read between
  `u` and `(u ≫ Δ) ≫ m`.

## Main results

* `BordismPresentation.epsilonDagger_leftFrame`, `BordismPresentation.epsilon_leftFrame`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation

open Planar MappingClass

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- A loop opened at the cup. -/
abbrev loopAtCup : D.unit ⟶ (D.unit ≫ D.comul) ≫ D.mul :=
  (ρ_ D.unit).inv ≫ D.unit ◁ D.epsilonDagger ≫ (α_ _ _ _).inv

/-- A loop closed at the cup. -/
abbrev loopAtCupClose : (D.unit ≫ D.comul) ≫ D.mul ⟶ D.unit :=
  (α_ _ _ _).hom ≫ D.unit ◁ D.epsilon ≫ (ρ_ D.unit).hom

variable (h : D.IsRibbon)

/-- **`ε†` at the left frame**: a unit opened, a loop at its cup, the associator backwards. -/
theorem epsilonDagger_leftFrame :
    D.epsilonDagger ≫ (leftFrameIso D (rigidityLaw_of_isRibbon h)).inv ▷ D.mul =
      (unitSection D).inv ≫
        (N.monoidal.tensorUnit.rInvApp D.obj ◁
          (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (loopAtCup D) ≫
            (N.monoidal.tensorCompLeft D.obj (D.unit ≫ D.comul) D.mul).hom)) ▷ D.mul ⊗≫
        (N.monoidal.tensorUnit.rInvApp D.obj ≫
            N.monoidal.tensorHom (𝟙 D.obj) (D.unit ≫ D.comul)) ◁
          (Pseudomonoid.assocInv D.mul D.assoc).hom ⊗≫
        𝟙 ((N.monoidal.tensorUnit.rInvApp D.obj ≫
          N.monoidal.tensorHom (𝟙 D.obj) (D.unit ≫ D.comul) ≫
            N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫
              D.mul) := by
  rw [epsilonDagger_eq_loop D h, loopOpen]
  have e : tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (loopAtCup D) ≫
        (N.monoidal.tensorCompLeft D.obj (D.unit ≫ D.comul) D.mul).hom =
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) ((ρ_ D.unit).inv ≫ D.unit ◁ D.epsilonDagger) ≫
        (N.monoidal.tensorCompLeft D.obj D.unit (torus D)).hom ≫
          N.monoidal.tensorHom (𝟙 D.obj) D.unit ◁
            (N.monoidal.tensorCompLeft D.obj D.comul D.mul).hom ≫ (α_ _ _ _).inv ≫
          (N.monoidal.tensorCompLeft D.obj D.unit D.comul).inv ▷ _ := by
    have hα := tensorMap₂_associator_right N.monoidal.toTensorAssociator (X := D.obj) D.unit
      D.comul D.mul
    have hi : tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (α_ D.unit D.comul D.mul).inv =
        (N.monoidal.tensorCompLeft D.obj D.unit (torus D)).hom ≫
          N.monoidal.tensorHom (𝟙 D.obj) D.unit ◁
            (N.monoidal.tensorCompLeft D.obj D.comul D.mul).hom ≫ (α_ _ _ _).inv ≫
          (N.monoidal.tensorCompLeft D.obj D.unit D.comul).inv ▷ _ ≫
          (N.monoidal.tensorCompLeft D.obj (D.unit ≫ D.comul) D.mul).inv := by
      have hid : tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (α_ D.unit D.comul D.mul).hom ≫
          tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (α_ D.unit D.comul D.mul).inv = 𝟙 _ := by
        rw [← tensorMap₂_comp, Iso.hom_inv_id, Category.comp_id, tensorMap₂_id]
      rw [hα] at hid
      generalize tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (α_ D.unit D.comul D.mul).inv = z
        at hid ⊢
      let I := N.monoidal.tensorCompLeft D.obj (D.unit ≫ D.comul) D.mul ≪≫
        whiskerRightIso (N.monoidal.tensorCompLeft D.obj D.unit D.comul) _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (N.monoidal.tensorCompLeft D.obj D.comul D.mul).symm ≪≫
            (N.monoidal.tensorCompLeft D.obj D.unit (torus D)).symm
      simp only [Category.assoc] at hid
      simpa [I] using (Iso.hom_comp_eq_id I).1 (by simpa [I] using hid)
    rw [loopAtCup, ← Category.assoc (ρ_ _).inv, ← Category.comp_id (𝟙 (𝟙 D.obj)), tensorMap₂_comp,
      Category.comp_id, hi]
    simp
  rw [e]
  have hl' : leftFrameIso D (rigidityLaw_of_isRibbon h) =
      leftFrameSplit D ≪≫
        whiskerLeftIso (unitPath D) (frobeniusatorLeftIso D (rigidityLaw_of_isRibbon h)) ≪≫
          (α_ (unitPath D) D.mul D.comul).symm ≪≫ whiskerRightIso (unitSection D) D.comul ≪≫
            λ_ D.comul :=
    Iso.ext (frame_regroup (N.monoidal.tensorCompLeft D.obj D.unit D.comul)
      (frobeniusatorLeftIso D (rigidityLaw_of_isRibbon h)) D.rightUnit (rightUnitorCounitApp D.obj))
  have hl : (leftFrameIso D (rigidityLaw_of_isRibbon h)).inv =
      ((((λ_ D.comul).inv ≫ (unitSection D).inv ▷ D.comul) ≫ (α_ (unitPath D) D.mul D.comul).hom) ≫
        unitPath D ◁ (frobeniusatorLeftIso D (rigidityLaw_of_isRibbon h)).inv) ≫
      (α_ (N.monoidal.tensorUnit.rInvApp D.obj) _ _).hom ≫
        N.monoidal.tensorUnit.rInvApp D.obj ◁ ((α_ _ _ _).inv ≫
          (N.monoidal.tensorCompLeft D.obj D.unit D.comul).inv ▷ _) :=
    congrArg Iso.inv hl'
  rw [hl]
  simp only [iotaR, Planar.slide, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv]
  generalize unitSection D = U
  generalize frobeniusatorLeftIso D (rigidityLaw_of_isRibbon h) = φ
  generalize Pseudomonoid.assocInv D.mul D.assoc = A
  generalize tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj))
    ((ρ_ D.unit).inv ≫ D.unit ◁ D.epsilonDagger) = x
  generalize N.monoidal.tensorCompLeft D.obj D.unit (torus D) = T
  generalize N.monoidal.tensorCompLeft D.obj D.comul D.mul = C
  generalize N.monoidal.tensorCompLeft D.obj D.unit D.comul = T'
  calc _ = U.inv ⊗≫ (N.monoidal.tensorUnit.rInvApp D.obj ◁ (x ≫ T.hom)) ▷ D.mul ⊗≫
        (unitPath D ◁ C.hom) ▷ D.mul ⊗≫
        (unitPath D ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul) ◁ A.hom ⊗≫
        unitPath D ◁ φ.hom ▷ D.mul ⊗≫ (U.hom ≫ U.inv) ▷ torus D ⊗≫
        unitPath D ◁ φ.inv ▷ D.mul ⊗≫
        (N.monoidal.tensorUnit.rInvApp D.obj ◁ T'.inv ▷
          (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj))) ▷
            D.mul ⊗≫
        𝟙 ((N.monoidal.tensorUnit.rInvApp D.obj ≫
          N.monoidal.tensorHom (𝟙 D.obj) (D.unit ≫ D.comul) ≫
            N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫
              D.mul) := by bicategory
    _ = U.inv ⊗≫ (N.monoidal.tensorUnit.rInvApp D.obj ◁ (x ≫ T.hom)) ▷ D.mul ⊗≫
        (unitPath D ◁ C.hom) ▷ D.mul ⊗≫
        (unitPath D ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul) ◁ A.hom ⊗≫
        unitPath D ◁ (φ.hom ≫ φ.inv) ▷ D.mul ⊗≫
        (N.monoidal.tensorUnit.rInvApp D.obj ◁ T'.inv ▷
          (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj))) ▷
            D.mul ⊗≫
        𝟙 ((N.monoidal.tensorUnit.rInvApp D.obj ≫
          N.monoidal.tensorHom (𝟙 D.obj) (D.unit ≫ D.comul) ≫
            N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫
              D.mul) := by rw [Iso.hom_inv_id]; bicategory
    _ = U.inv ⊗≫ (N.monoidal.tensorUnit.rInvApp D.obj ◁ (x ≫ T.hom)) ▷ D.mul ⊗≫
        (unitPath D ◁ C.hom) ▷ D.mul ⊗≫
        N.monoidal.tensorUnit.rInvApp D.obj ◁
          (((N.monoidal.tensorHom (𝟙 D.obj) D.unit ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul) ◁
              A.hom) ≫
            T'.inv ▷ (N.monoidal.assocInvApp D.obj D.obj D.obj ≫
              N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul)) ⊗≫
        𝟙 ((N.monoidal.tensorUnit.rInvApp D.obj ≫
          N.monoidal.tensorHom (𝟙 D.obj) (D.unit ≫ D.comul) ≫
            N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫
              D.mul) := by rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- **`ε` at the left frame**: the associator, a loop closed at the cup of the second input, the
unit closed. -/
theorem epsilon_leftFrame :
    (leftFrameIso D (rigidityLaw_of_isRibbon h)).hom ▷ D.mul ≫ D.epsilon =
      𝟙 ((N.monoidal.tensorUnit.rInvApp D.obj ≫
          N.monoidal.tensorHom (𝟙 D.obj) (D.unit ≫ D.comul) ≫
            N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫
              D.mul) ⊗≫
        (N.monoidal.tensorUnit.rInvApp D.obj ≫
            N.monoidal.tensorHom (𝟙 D.obj) (D.unit ≫ D.comul)) ◁
          (Pseudomonoid.assocInv D.mul D.assoc).inv ⊗≫
        (N.monoidal.tensorUnit.rInvApp D.obj ◁
          ((N.monoidal.tensorCompLeft D.obj (D.unit ≫ D.comul) D.mul).inv ≫
            tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (loopAtCupClose D))) ▷ D.mul ≫
        (unitSection D).hom := by
  rw [epsilon_eq_loop D h, loopClose]
  have e : (N.monoidal.tensorCompLeft D.obj (D.unit ≫ D.comul) D.mul).inv ≫
        tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (loopAtCupClose D) =
      (N.monoidal.tensorCompLeft D.obj D.unit D.comul).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        N.monoidal.tensorHom (𝟙 D.obj) D.unit ◁
          (N.monoidal.tensorCompLeft D.obj D.comul D.mul).inv ≫
        (N.monoidal.tensorCompLeft D.obj D.unit (torus D)).inv ≫
          tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (D.unit ◁ D.epsilon ≫ (ρ_ D.unit).hom) := by
    rw [loopAtCupClose, ← Category.comp_id (𝟙 (𝟙 D.obj)), tensorMap₂_comp, Category.comp_id,
      tensorMap₂_associator_right N.monoidal.toTensorAssociator (X := D.obj) D.unit D.comul D.mul]
    simp
  rw [e]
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
  rw [hl, hs]
  simp only [iotaR, Planar.slide, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  generalize unitSection D = U
  generalize frobeniusatorLeftIso D (rigidityLaw_of_isRibbon h) = φ
  generalize Pseudomonoid.assocInv D.mul D.assoc = A
  generalize tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj))
    (D.unit ◁ D.epsilon ≫ (ρ_ D.unit).hom) = x
  generalize N.monoidal.tensorCompLeft D.obj D.unit (torus D) = T
  generalize N.monoidal.tensorCompLeft D.obj D.comul D.mul = C
  generalize N.monoidal.tensorCompLeft D.obj D.unit D.comul = T'
  calc _ = 𝟙 ((N.monoidal.tensorUnit.rInvApp D.obj ≫
          N.monoidal.tensorHom (𝟙 D.obj) (D.unit ≫ D.comul) ≫
            N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫
              D.mul) ⊗≫
        (N.monoidal.tensorUnit.rInvApp D.obj ◁ T'.hom ▷
          (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj))) ▷
            D.mul ⊗≫
        unitPath D ◁ φ.hom ▷ D.mul ⊗≫ (U.hom ≫ U.inv) ▷ torus D ⊗≫
        unitPath D ◁ φ.inv ▷ D.mul ⊗≫
        (unitPath D ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul) ◁ A.inv ⊗≫
        (unitPath D ◁ C.inv) ▷ D.mul ⊗≫
        (N.monoidal.tensorUnit.rInvApp D.obj ◁ (T.inv ≫ x)) ▷ D.mul ⊗≫ U.hom := by bicategory
    _ = 𝟙 ((N.monoidal.tensorUnit.rInvApp D.obj ≫
          N.monoidal.tensorHom (𝟙 D.obj) (D.unit ≫ D.comul) ≫
            N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫
              D.mul) ⊗≫
        (N.monoidal.tensorUnit.rInvApp D.obj ◁ T'.hom ▷
          (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj))) ▷
            D.mul ⊗≫
        unitPath D ◁ (φ.hom ≫ φ.inv) ▷ D.mul ⊗≫
        (unitPath D ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul) ◁ A.inv ⊗≫
        (unitPath D ◁ C.inv) ▷ D.mul ⊗≫
        (N.monoidal.tensorUnit.rInvApp D.obj ◁ (T.inv ≫ x)) ▷ D.mul ⊗≫ U.hom := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 ((N.monoidal.tensorUnit.rInvApp D.obj ≫
          N.monoidal.tensorHom (𝟙 D.obj) (D.unit ≫ D.comul) ≫
            N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫
              D.mul) ⊗≫
        N.monoidal.tensorUnit.rInvApp D.obj ◁
          (T'.hom ▷ (N.monoidal.assocInvApp D.obj D.obj D.obj ≫
              N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul) ≫
            (N.monoidal.tensorHom (𝟙 D.obj) D.unit ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul) ◁
              A.inv) ⊗≫
        (unitPath D ◁ C.inv) ▷ D.mul ⊗≫
        (N.monoidal.tensorUnit.rInvApp D.obj ◁ (T.inv ≫ x)) ▷ D.mul ⊗≫ U.hom := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end BordismPresentation
