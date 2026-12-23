/-
A scalar sliding along the 1-cells which carry actions.
-/
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Braiding
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Cancel
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Respects
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.LayerSlides

/-!
# Scalars sliding along carried actions

A 1-cell `x` out of the unit object makes of an action `p` of its target on `X` a 1-cell out of
`X`: `x` inserted as the acting factor.  A square carrying `p` to `p'` slides this 1-cell along
its sides.  For the unit constraints as actions this slides endomorphisms of the unit object, the
scalars, along every 1-cell.

## Main definitions

* `BordismPresentation.ScalarSlide.act`: `x` inserted in an action.
* `BordismPresentation.ScalarSlide.pull`: a square pulled along a 1-cell of the acting factor.
* `BordismPresentation.ScalarSlide.slide`: `x` slid along a square.
* `BordismPresentation.ScalarSlide.scalar`, `scalarSlide`: scalars and their slides.

## Main results

* `BordismPresentation.ScalarSlide.slide_comp`, `slide_natural`, `isNatural_slide`.
* `BordismPresentation.ScalarSlide.isCompatible_slide_pull`, `isCompatible_slide_unit`.
* `BordismPresentation.ScalarSlide.isCompatible_scalarSlide_unit`: on endomorphisms of the unit
  object a scalar slides by the braiding.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.BicatSquare Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.ScalarSlide

variable {M : Type u} [Bicategory.{w, v} M] [Canon.SymmetricMonoidalBicategory M]
  {a b X Y Z W : M}

/-- `x` inserted as the acting factor of `p`. -/
abbrev act (x : (unit : M) ⟶ a) (p : tensorObj a X ⟶ Z) : X ⟶ Z :=
  (Canon.SymmetricMonoidalBicategoryData.leftUnitor X).inv ≫ tensorHom x (𝟙 X) ≫ p

variable {p : tensorObj a X ⟶ Z} {p' : tensorObj a Y ⟶ W} {F : X ⟶ Y} {G : Z ⟶ W}

/-- A square of actions pulled along a 1-cell of the acting factor. -/
abbrev pull (y : b ⟶ a) (e : BicatSquare p p' (tensorHom (𝟙 a) F) G) :
    BicatSquare (tensorHom y (𝟙 X) ≫ p) (tensorHom y (𝟙 Y) ≫ p') (tensorHom (𝟙 b) F) G :=
  BicatSquare.paste (interchange y F).symm e

/-- `x` slid along a square of actions. -/
abbrev slide (x : (unit : M) ⟶ a) (e : BicatSquare p p' (tensorHom (𝟙 a) F) G) :
    BicatSquare (act x p) (act x p') F G :=
  BicatSquare.paste (leftUnitorNat F).mate (pull x e)

/-- `x` changed inside an action. -/
abbrev actMap {x x' : (unit : M) ⟶ a} (η : x ⟶ x') (p : tensorObj a X ⟶ Z) :
    act x p ⟶ act x' p :=
  (Canon.SymmetricMonoidalBicategoryData.leftUnitor X).inv ◁
    tensorHom₂ η (𝟙 (𝟙 X)) ▷ p

/-- The action changed inside. -/
abbrev actIso (x : (unit : M) ⟶ a) {p q : tensorObj a X ⟶ Z} (κ : p ≅ q) : act x p ≅ act x q :=
  whiskerLeftIso _ (whiskerLeftIso _ κ)

/-- A composite inserted is its first 1-cell inserted in the action changed by the second. -/
abbrev actComp (x : (unit : M) ⟶ b) (y : b ⟶ a) (p : tensorObj a X ⟶ Z) :
    act x (tensorHom y (𝟙 X) ≫ p) ≅ act (x ≫ y) p :=
  whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorRight x y X) p)

/-- A cell between two squares of actions is carried between their slides. -/
theorem isNatural_slide {F₁ : X ⟶ Y} {G₁ : Z ⟶ W} (x : (unit : M) ⟶ a)
    {e : BicatSquare p p' (tensorHom (𝟙 a) F) G} {e₁ : BicatSquare p p' (tensorHom (𝟙 a) F₁) G₁}
    {η : F ⟶ F₁} {θ : G ⟶ G₁} (h : IsNatural e e₁ (tensorHom₂ (𝟙 (𝟙 a)) η) θ) :
    IsNatural (slide x e) (slide x e₁) η θ := by
  have hc : IsNatural (u := tensorHom x (𝟙 X)) (v := tensorHom x (𝟙 Y)) (interchange x F).symm
      (interchange x F₁).symm (tensorHom₂ (𝟙 (𝟙 unit)) η) (tensorHom₂ (𝟙 (𝟙 a)) η) := by
    have e := HomFunctor.interchange_natural x η
    simp only [IsNatural, Iso.symm_hom]
    rw [Iso.eq_inv_comp, ← reassoc_of% e, Iso.hom_inv_id, Category.comp_id]
  exact IsNatural.paste
    (mate_natural _ _ η _ (SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_natural η))
    (hc.paste h)

/-- Slides compose. -/
theorem slide_comp {Y' W' : M} {F' : Y ⟶ Y'} {G' : W ⟶ W'} {p'' : tensorObj a Y' ⟶ W'}
    (x : (unit : M) ⟶ a) (e : BicatSquare p p' (tensorHom (𝟙 a) F) G)
    (e' : BicatSquare p' p'' (tensorHom (𝟙 a) F') G') :
    slide x (changeSides (compTensorLeft a F F') (Iso.refl _) (BicatSquare.comp e e')) =
      BicatSquare.comp (slide x e) (slide x e') := by
  have hc : IsNatural (u := tensorHom x (𝟙 X)) (v := tensorHom x (𝟙 Y'))
      (BicatSquare.comp (v := tensorHom x (𝟙 Y)) (interchange x F).symm (interchange x F').symm)
      (interchange x (F ≫ F')).symm (compTensorLeft unit F F').hom
      (compTensorLeft a F F').hom := by
    have h := interchange_comp x F F'
    simp only [IsNatural, Iso.symm_hom]
    rw [Iso.comp_inv_eq, Category.assoc, h]
    generalize interchange x F = I
    generalize interchange x F' = J
    simp [BicatSquare.comp, whiskerLeftIso, whiskerRightIso]
  rw [slide, pull, SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_comp',
    mate_changeSides, mate_comp, ← hc.changeSides_eq, paste_changeSides, paste_changeSides,
    changeSides_refl, comp_paste, comp_paste]

/-- Compatible squares of actions have compatible slides. -/
theorem isCompatible_slide {q : tensorObj a X ⟶ Z} {q' : tensorObj a Y ⟶ W}
    (x : (unit : M) ⟶ a) {e : BicatSquare p p' (tensorHom (𝟙 a) F) G}
    {f : BicatSquare q q' (tensorHom (𝟙 a) F) G} {κ : p ≅ q} {κ' : p' ≅ q'}
    (h : IsCompatible e f κ κ') :
    IsCompatible (slide x e) (slide x f) (actIso x κ) (actIso x κ') :=
  (h.pasteLeft _).pasteLeft _

/-- Pulling along a composite is pulling twice. -/
theorem isCompatible_pull_pull {c : M} (y₁ : c ⟶ b) (y₂ : b ⟶ a)
    (e : BicatSquare p p' (tensorHom (𝟙 a) F) G) :
    IsCompatible (pull y₁ (pull y₂ e)) (pull (y₁ ≫ y₂) e)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorRight y₁ y₂ X) p)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorRight y₁ y₂ Y) p') := by
  have hc : IsCompatible
      (BicatSquare.paste (u := tensorHom y₁ (𝟙 X)) (v := tensorHom y₁ (𝟙 Y))
        (u' := tensorHom y₂ (𝟙 X)) (v' := tensorHom y₂ (𝟙 Y))
        (interchange y₁ F).symm (interchange y₂ F).symm)
      (interchange (y₁ ≫ y₂) F).symm (compTensorRight y₁ y₂ X) (compTensorRight y₁ y₂ Y) := by
    have k := IsNatural.isCompatible_symm (isNatural_interchange_comp y₁ y₂ F)
    rwa [comp_symm] at k
  exact (isCompatible_paste_assoc _ _ _).symm.trans (hc.pasteRight e)

/-- Sliding along a pulled square is sliding the composite. -/
theorem isCompatible_slide_pull (x : (unit : M) ⟶ b) (y : b ⟶ a)
    (e : BicatSquare p p' (tensorHom (𝟙 a) F) G) :
    IsCompatible (slide x (pull y e)) (slide (x ≫ y) e) (actComp x y p) (actComp x y p') :=
  (isCompatible_pull_pull x y e).pasteLeft _

/-- Slides are natural in what slides. -/
theorem slide_natural {x x' : (unit : M) ⟶ a} (η : x ⟶ x')
    (e : BicatSquare p p' (tensorHom (𝟙 a) F) G) :
    F ◁ actMap η p' ≫ (slide x' e).hom = (slide x e).hom ≫ actMap η p ▷ G := by
  have h : tensorHom (𝟙 unit) F ◁ tensorHom₂ η (𝟙 (𝟙 Y)) ≫ (interchange x' F).inv =
      (interchange x F).inv ≫ tensorHom₂ η (𝟙 (𝟙 X)) ▷ tensorHom (𝟙 a) F := by
    have k := isNatural_interchange η F
    simp only [IsNatural] at k
    rw [Iso.eq_inv_comp, ← reassoc_of% k, Iso.hom_inv_id, Category.comp_id]
  simp only [slide, pull, actMap]
  generalize (leftUnitorNat F).mate = n
  generalize interchange x F = I, interchange x' F = I' at h ⊢
  generalize tensorHom₂ η (𝟙 (𝟙 X)) = P, tensorHom₂ η (𝟙 (𝟙 Y)) = P' at h ⊢
  dsimp [BicatSquare.paste, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ ((F ≫ (Canon.SymmetricMonoidalBicategoryData.leftUnitor Y).inv) ◁
          (P' ▷ p') ≫
          n.hom ▷ (tensorHom x' (𝟙 Y) ≫ p')) ⊗≫
          (Canon.SymmetricMonoidalBicategoryData.leftUnitor X).inv ◁ I'.inv ▷ p' ⊗≫
          ((Canon.SymmetricMonoidalBicategoryData.leftUnitor X).inv ≫ tensorHom x' (𝟙 X)) ◁
            e.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ n.hom ▷ (tensorHom x (𝟙 Y) ≫ p') ⊗≫
          (Canon.SymmetricMonoidalBicategoryData.leftUnitor X).inv ◁
            (tensorHom (𝟙 unit) F ◁ P' ≫ I'.inv) ▷ p' ⊗≫
          ((Canon.SymmetricMonoidalBicategoryData.leftUnitor X).inv ≫ tensorHom x' (𝟙 X)) ◁
            e.hom ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ n.hom ▷ (tensorHom x (𝟙 Y) ≫ p') ⊗≫
          (Canon.SymmetricMonoidalBicategoryData.leftUnitor X).inv ◁ I.inv ▷ p' ⊗≫
          (Canon.SymmetricMonoidalBicategoryData.leftUnitor X).inv ◁
            (P ▷ (tensorHom (𝟙 a) F ≫ p') ≫
              tensorHom x' (𝟙 X) ◁ e.hom) ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A slide along a square followed by a second one is the slide followed by the second one. -/
theorem isCompatible_slide_paste {Z' W' : M} {k : Z ⟶ Z'} {k' : W ⟶ W'} {G' : Z' ⟶ W'}
    (x : (unit : M) ⟶ a) (e : BicatSquare p p' (tensorHom (𝟙 a) F) G)
    (ι : BicatSquare k k' G G') :
    IsCompatible (slide x (BicatSquare.paste e ι)) (BicatSquare.paste (slide x e) ι)
      (whiskerLeftIso _ (α_ _ p k).symm ≪≫ (α_ _ _ k).symm)
      (whiskerLeftIso _ (α_ _ p' k').symm ≪≫ (α_ _ _ k').symm) :=
  ((isCompatible_paste_assoc _ e ι).symm.pasteLeft _).trans
    (isCompatible_paste_assoc _ _ ι).symm

/-- When an action is the unit constraint after `x`, inserting `x` in it is the identity. -/
abbrev actUnit {p : tensorObj a X ⟶ X} (x : (unit : M) ⟶ a)
    (s : (Canon.SymmetricMonoidalBicategoryData.leftUnitor X).hom ≅ tensorHom x (𝟙 X) ≫ p) :
    act x p ≅ 𝟙 X :=
  whiskerLeftIso _ s.symm ≪≫ (Canon.SymmetricMonoidalBicategoryData.leftUnitor X).counit

/-- When a carried action is the unit constraint after `x`, sliding `x` along it is trivial. -/
theorem isCompatible_slide_unit {p : tensorObj a X ⟶ X} {p' : tensorObj a Y ⟶ Y}
    (x : (unit : M) ⟶ a) (e : Push.Forest.Carries p p' F)
    {s : (Canon.SymmetricMonoidalBicategoryData.leftUnitor X).hom ≅ tensorHom x (𝟙 X) ≫ p}
    {s' : (Canon.SymmetricMonoidalBicategoryData.leftUnitor Y).hom ≅ tensorHom x (𝟙 Y) ≫ p'}
    (h : IsCompatible (leftUnitorNat F) (pull x e) s s') :
    IsCompatible (slide x e) (BicatSquare.id F) (actUnit x s) (actUnit x s') :=
  (h.symm.pasteLeft _).trans (isCompatible_mate_paste _)

/-- A scalar on any object: `Q` inserted in the unit constraint. -/
abbrev scalar (Q : (unit : M) ⟶ unit) (X : M) : X ⟶ X :=
  act Q (Canon.SymmetricMonoidalBicategoryData.leftUnitor X).hom

/-- A scalar slid along a 1-cell. -/
abbrev scalarSlide (Q : (unit : M) ⟶ unit) (F : X ⟶ Y) :
    BicatSquare (scalar Q X) (scalar Q Y) F F :=
  slide Q (leftUnitorNat F)

/-- The slides of a scalar compose. -/
theorem scalarSlide_comp (Q : (unit : M) ⟶ unit) (F : X ⟶ Y) (F' : Y ⟶ Z) :
    scalarSlide Q (F ≫ F') = BicatSquare.comp (scalarSlide Q F) (scalarSlide Q F') := by
  rw [scalarSlide, SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_comp', slide_comp]

/-- A scalar slides trivially along an identity. -/
theorem scalarSlide_id (Q : (unit : M) ⟶ unit) (X : M) :
    scalarSlide Q (𝟙 X) = idSides (scalar Q X) := by
  have hc : changeSides (tensorId unit X).symm (tensorId unit X).symm
      (idSides (tensorHom Q (𝟙 X))) = (interchange Q (𝟙 X)).symm := by
    have h := interchange_id_right Q X
    have h' : (interchange Q (𝟙 X)).hom = tensorHom Q (𝟙 X) ◁ (tensorId unit X).hom ≫
        ((ρ_ (tensorHom Q (𝟙 X))).hom ≫ (λ_ _).inv) ≫
          (tensorId unit X).inv ▷ tensorHom Q (𝟙 X) := by
      rw [← h, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
    refine Iso.ext ?_
    rw [Iso.symm_hom, ← cancel_epi (interchange Q (𝟙 X)).hom, Iso.hom_inv_id, h']
    simp [whiskerLeftIso, whiskerRightIso]
  rw [scalarSlide, slide, pull, SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_id',
    mate_changeSides, mate_idSides, ← hc, paste_changeSides, paste_changeSides, changeSides_refl,
    paste_idSides, paste_idSides]

/-- The scalar of `Q` on the unit object is `Q`. -/
abbrev scalarUnit (Q : (unit : M) ⟶ unit) : scalar Q unit ≅ Q :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerRightIso rightUnitorUnitIso.symm _ ≪≫
      (rightUnitorNat Q).symm) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso Q (whiskerRightIso rightUnitorUnitIso _ ≪≫
      (Canon.SymmetricMonoidalBicategoryData.leftUnitor (unit : M)).counit) ≪≫ ρ_ Q

/-- On endomorphisms of the unit object a scalar slides by the braiding. -/
theorem isCompatible_scalarSlide_unit (Q v : (unit : M) ⟶ unit) :
    IsCompatible (scalarSlide Q v) (SymmetricMonoidalBicategory.endUnitBraiding v Q)
      (scalarUnit Q) (scalarUnit Q) := by
  have hb := (IsNatural.isCompatible_symm
    (SymmetricMonoidalBicategory.isNatural_endUnitBraiding Q v))
  rw [comp_symm, comp_symm] at hb
  have hf : IsCompatible (BicatSquare.paste (unitSquareSnd v) (interchange Q v).symm)
      (BicatSquare.paste (SymmetricMonoidalBicategory.endUnitBraiding v Q) (unitSquareSnd v))
      (rightUnitorNat Q).symm (rightUnitorNat Q).symm := by
    rw [SymmetricMonoidalBicategory.endUnitBraiding_symmetry v Q]
    exact hb.flip
  have hS := isCompatible_changeEnds (rightUnitorUnitIso (B := M)).symm rightUnitorUnitIso.symm
    (leftUnitorNat v).mate
  exact (isCompatible_paste_assoc _ _ _).symm.trans
    ((((hS.pasteRight _).trans hf).pasteRight _).trans
      ((isCompatible_paste_assoc _ _ _).trans
        (((hS.symm.pasteRight _).trans (isCompatible_mate_paste (leftUnitorNat v))).pasteLeft _
          |>.trans (isCompatible_paste_id _))))

end BordismPresentation.ScalarSlide
