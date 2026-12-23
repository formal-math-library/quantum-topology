/-
A seam behind a cup and a row of handles, scanned.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Bouquet.Comparison
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MoveSquares.Cells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.StepStable

/-!
# Cells behind a prefix, scanned

The conjugate of a cell behind a prefix is the conjugate of the cell behind the scan of the prefix,
and one in front of a path is read at the state to which the path scans.  A scan which commutes
with a map of colours is given by that map, so a push at the end of a prefix whose scan commutes
with it is a push.

## Main results

* `Push.conjugateCell_appendLeft`, `Push.conjugateCell_appendRight`.
* `Push.scan_eq_of_isCompatible`: a carried scan is given by the map.
* `Push.scanned_push`, `Push.scanned_pull`: cells on tails behind a carried scan.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layers)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Squares

variable {B : Type*} [Bicategory B] {W W' Q R Q₁ R₁ : B} {g : W ⟶ W'}
  {O : W' ⟶ Q} {O' : W' ⟶ R} {F : Q ⟶ R} {C : W ⟶ Q₁} {E : Q₁ ⟶ Q} {M : Q₁ ⟶ R₁} {E' : R₁ ⟶ R}
  {C' : W ⟶ R₁}

/-- A scan carried along a map is given by the map. -/
theorem scan_eq_of_isCompatible (S : g ≫ O ≅ C ≫ E) (S' : g ≫ O' ≅ C' ≫ E') (P : O ≫ F ≅ O')
    (P' : C ≫ M ≅ C') (σ : BicatSquare E E' M F)
    (hS : BicatSquare.IsCompatible (BicatSquare.paste (BicatSquare.idSides g) (λ_ O' ≪≫ P.symm))
      (BicatSquare.paste (λ_ C' ≪≫ P'.symm) σ) S S') :
    S' = whiskerLeftIso g P.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso S F ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso C σ.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso P' E' := by
  simp only [BicatSquare.IsCompatible] at hS
  ext
  dsimp [BicatSquare.paste, whiskerLeftIso, whiskerRightIso] at hS ⊢
  calc S'.hom = 𝟙 _ ⊗≫ (𝟙 W ◁ S'.hom ≫ (α_ (𝟙 W) C' E').inv ≫
          ((λ_ C').hom ≫ P'.inv) ▷ E' ≫ (α_ C M E').hom ≫ C ◁ σ.hom ≫ (α_ C E F).inv) ⊗≫
        C ◁ σ.inv ⊗≫ P'.hom ▷ E' ⊗≫ 𝟙 _ := by
        calc _ = 𝟙 _ ⊗≫ S'.hom ⊗≫ (P'.inv ≫ P'.hom) ▷ E' ⊗≫ 𝟙 _ := by
              rw [Iso.inv_hom_id]; bicategory
          _ = 𝟙 _ ⊗≫ S'.hom ⊗≫ P'.inv ▷ E' ⊗≫ C ◁ (σ.hom ≫ σ.inv) ⊗≫ P'.hom ▷ E' ⊗≫ 𝟙 _ := by
              rw [Iso.hom_inv_id]; bicategory
          _ = _ := by bicategory
    _ = _ := by rw [hS]; bicategory

variable {U : B} {S : g ≫ O ≅ C ≫ E} {S' : g ≫ O' ≅ C' ≫ E'} {P : O ≫ F ≅ O'}
  {P' : C ≫ M ≅ C'} {σ : BicatSquare E E' M F}
  (hS : BicatSquare.IsCompatible (BicatSquare.paste (BicatSquare.idSides g) (λ_ O' ≪≫ P.symm))
    (BicatSquare.paste (λ_ C' ≪≫ P'.symm) σ) S S')
  {t : Q ⟶ U} {t' : R ⟶ U} {t₁ : Q₁ ⟶ U} {t₁' : R₁ ⟶ U} (d : E ≫ t ≅ t₁) (d' : E' ≫ t' ≅ t₁')
include hS

/-- A cell forward on the tails behind a carried scan. -/
theorem scanned_push (τ : t ⟶ F ≫ t') :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso S t ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso C d).inv ≫
        g ◁ (O ◁ τ ≫ (α_ _ _ _).inv ≫ P.hom ▷ t') ≫
          ((α_ _ _ _).symm ≪≫ whiskerRightIso S' t' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso C' d').hom =
      C ◁ (d.inv ≫ passForward σ τ ≫ M ◁ d'.hom) ≫ (α_ _ _ _).inv ≫ P'.hom ▷ t₁' := by
  have key := layer_push_eq S P σ.symm P' (Iso.refl _) τ d d'
  rw [scan_eq_of_isCompatible S S' P P' σ hS]
  simpa [passForward] using key

/-- A cell backward on the tails behind a carried scan. -/
theorem scanned_pull (τ : F ≫ t' ⟶ t) :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso S' t' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso C' d').inv ≫
        g ◁ (P.inv ▷ t' ≫ (α_ _ _ _).hom ≫ O ◁ τ) ≫
          ((α_ _ _ _).symm ≪≫ whiskerRightIso S t ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso C d).hom =
      P'.inv ▷ t₁' ≫ (α_ _ _ _).hom ≫
        C ◁ (M ◁ d'.inv ≫ passBackward σ τ ≫ d.hom) := by
  have key := layer_pull_eq S P σ.symm P' (Iso.refl _) τ d d'
  rw [scan_eq_of_isCompatible S S' P P' σ hS]
  simpa [passBackward] using key

end Squares

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {L L' L'' : List PUnit.{u + 1}}

/-- A cell behind a prefix scans to the conjugate behind the scan of the prefix. -/
theorem conjugateCell_appendLeft (p : Layers RibbonLayer L L') {r r' : Layers RibbonLayer L' L''}
    (m : pathValue D r ⟶ pathValue D r') (t : State L'') {s s' : State L'}
    (e : scanPath r t = s) (e' : scanPath r' t = s') {z : s.value D ⟶ s'.value D}
    (hz : conjugateCell m t ≫ eqToHom (congrArg (fun w => State.value D w) e') =
      eqToHom (congrArg (fun w => State.value D w) e) ≫ z) :
    conjugateCell (p := p.append r) (q := p.append r')
        ((p.evalAppend _ _ r).hom ≫ pathValue D p ◁ m ≫ (p.evalAppend _ _ r').inv) t ≫
        eqToHom (congrArg (fun w => State.value D w)
          ((scanPath_append p r' t).trans (congrArg (scanPath p) e'))) =
      eqToHom (congrArg (fun w => State.value D w)
          ((scanPath_append p r t).trans (congrArg (scanPath p) e))) ≫
        (pathCell D p s).inv ≫ pathValue D p ◁ z ≫ (pathCell D p s').hom := by
  subst e e'
  obtain rfl : conjugateCell m t = z := by simpa using hz
  rw [← cancel_epi (pathCell D (p.append r) t).hom, reassoc_of% (pathCell_append p r t)]
  simp only [conjugateCell, Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
  rw [pathCell_append p r' t]
  simp only [inv_hom_whiskerRight_assoc, whisker_assoc_symm, Category.assoc,
    Bicategory.whiskerLeft_comp, whiskerLeft_hom_inv_assoc]
  erw [Iso.hom_inv_id_assoc]

/-- A cell in front of a path is read at the scan of the path. -/
theorem conjugateCell_appendRight {p p' : Layers RibbonLayer L L'}
    (m : pathValue D p ⟶ pathValue D p') (r : Layers RibbonLayer L' L'') (t : State L'')
    {s : State L'} (e : scanPath r t = s) :
    conjugateCell (p := p.append r) (q := p'.append r)
        ((p.evalAppend _ _ r).hom ≫ m ▷ pathValue D r ≫ (p'.evalAppend _ _ r).inv) t ≫
        eqToHom (congrArg (fun w => State.value D w)
          ((scanPath_append p' r t).trans (congrArg (scanPath p') e))) =
      eqToHom (congrArg (fun w => State.value D w)
          ((scanPath_append p r t).trans (congrArg (scanPath p) e))) ≫ conjugateCell m s := by
  subst e
  rw [← cancel_epi (pathCell D (p.append r) t).hom, reassoc_of% (pathCell_append p r t)]
  simp only [conjugateCell, Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
  rw [pathCell_append p' r t]
  simp only [inv_hom_whiskerRight_assoc, associator_naturality_left_assoc]
  rw [← whisker_exchange_assoc]

end BordismPresentation.Push
