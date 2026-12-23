/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.SegmentAbsorb
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.CrossWeights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.WindowStrip
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.CrossNatural
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.Crossing

/-!
# Two segments that cross, glued

Glued twice, the maps of two neighbouring segments are the pair of the maps glued to the rest.  So
an exchange of the strands of the two that gives the braiding of their objects gives the crossing
of the first two objects of the product.  The four flips of a window with the weights on their
outer lines are such an exchange.

## Main definitions

* `FieldTheoryResults.Orbifold.pairStrandsIso`: the strands of two segments before others, bracketed.

## Main results

* `FieldTheoryResults.Orbifold.glueStrands_headCross`: the crossing of the first two objects.
* `FieldTheoryResults.Orbifold.windowCross_pairStrands`: the flips of strips as their exchange.
* `FieldTheoryResults.Orbifold.windowCross_glueStrands`: the turned flips of a window between the maps to
  the pipes are their crossing.
-/

open CategoryTheory MonoidalCategory BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SpecialOrbifoldDatum.CrossingObject (pairProj pairBraiding pairProj_associator
  pairProj_whiskerRight)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The strands of two segments before others, bracketed. -/
def pairStrandsIso (S S' R : C) :
    D.T ⊗ (D.T ⊗ (S ⊗ ((D.Tᘁ : C) ⊗ ((D.Tᘁ : C) ⊗
        (D.T ⊗ (D.T ⊗ (S' ⊗ ((D.Tᘁ : C) ⊗ ((D.Tᘁ : C) ⊗ R))))))))) ≅
      (pipeStrands D S ⊗ pipeStrands D S') ⊗ R :=
  strandsIso D S _ ≪≫ whiskerLeftIso _ (strandsIso D S' R) ≪≫ (α_ _ _ R).symm

/-- **The four flips of a window of strips** exchange the strands of two segments. -/
theorem windowCross_pairStrands (S S' R : C) :
    windowCross (transpose D.T (D.Tᘁ : C) D.vertex) D.vertexBar (dualFlip D D.vertexBar)
        (dualStrandBar D (D.sheetBimodule 1) D.vertex)
        (D.Tᘁ : C) D.T S (D.Tᘁ : C) D.T S' (D.Tᘁ : C) R =
      (D.Tᘁ : C) ◁ ((pairStrandsIso D S S' R).hom ≫ stripCross D S S' ▷ R ≫
        (pairStrandsIso D S' S R).inv) := by
  rw [windowCross_eq_strips]
  refine congrArg ((D.Tᘁ : C) ◁ ·) ?_
  simp only [pairStrandsIso, strandsIso, stripCross, strandCross, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  monoidal

variable [IsIdempotentComplete C] {S S' R W : C} {X Y Z : D.CrossingObject}

/-- Two segments glued to the others are their pair glued to them. -/
theorem glueStrands_glueStrands (π : pipeStrands D S ⟶ X.X) (ρ : pipeStrands D S' ⟶ Y.X)
    (q : R ⟶ Z.X ⊗ W) :
    glueStrands D π (glueStrands D ρ q) =
      (pairStrandsIso D S S' R).hom ≫ (((π ⊗ₘ ρ) ≫ pairProj X Y) ⊗ₘ q) ≫
        (α_ (X ⊗ Y).X Z.X W).inv ≫
          (pairProj (X ⊗ Y) Z ≫ (α_ X Y Z).hom.1) ▷ W := by
  have e : pairProj X Y ▷ Z.X ≫ pairProj (X ⊗ Y) Z ≫ (α_ X Y Z).hom.1 =
      (α_ X.X Y.X Z.X).hom ≫ X.X ◁ pairProj Y Z ≫ pairProj X (Y ⊗ Z) :=
    pairProj_associator X Y Z
  have key : ∀ {P Q : C} (p : X.X ⊗ Y.X ⟶ P) (t : P ⊗ Z.X ⟶ Q) (u : Y.X ⊗ Z.X ⟶ (Y ⊗ Z).X)
      (u' : X.X ⊗ (Y ⊗ Z).X ⟶ Q), p ▷ Z.X ≫ t = (α_ X.X Y.X Z.X).hom ≫ X.X ◁ u ≫ u' →
      (strandsIso D S _).hom ≫
          (π ⊗ₘ ((strandsIso D S' R).hom ≫ (ρ ⊗ₘ q) ≫ (α_ Y.X Z.X W).inv ≫ u ▷ W)) ≫
            (α_ X.X (Y ⊗ Z).X W).inv ≫ u' ▷ W =
        (pairStrandsIso D S S' R).hom ≫ (((π ⊗ₘ ρ) ≫ p) ⊗ₘ q) ≫ (α_ P Z.X W).inv ≫ t ▷ W := by
    intro P Q p t u u' h
    have h' : ((π ⊗ₘ ρ) ≫ p) ⊗ₘ q = ((π ⊗ₘ ρ) ⊗ₘ q) ≫ p ▷ (Z.X ⊗ W) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    have hu : ∀ {M N : C} (f : M ⟶ X.X) (g : N ⟶ (Y.X ⊗ Z.X) ⊗ W),
        f ⊗ₘ (g ≫ u ▷ W) = (f ⊗ₘ g) ≫ X.X ◁ u ▷ W := fun f g => by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    rw [h', Category.assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight, h]
    rw [show (strandsIso D S' R).hom ≫ (ρ ⊗ₘ q) ≫ (α_ Y.X Z.X W).inv ≫ u ▷ W =
      ((strandsIso D S' R).hom ≫ (ρ ⊗ₘ q) ≫ (α_ Y.X Z.X W).inv) ≫ u ▷ W by
      simp only [Category.assoc], hu]
    simp only [Category.assoc, comp_whiskerRight, associator_inv_naturality_middle_assoc]
    simp only [← Category.assoc]
    refine congrArg (fun x => (x ≫ (X.X ◁ u) ▷ W) ≫ u' ▷ W) ?_
    simp only [pairStrandsIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc,
      MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
    monoidal
  exact key _ _ _ _ e

/-- **An exchange of the strands of two segments that gives the braiding of their objects** gives
the crossing of the first two objects after they are glued. -/
theorem glueStrands_headCross {π : pipeStrands D S ⟶ X.X} {ρ : pipeStrands D S' ⟶ Y.X}
    {π' : pipeStrands D S ⟶ X.X} {ρ' : pipeStrands D S' ⟶ Y.X}
    {g : pipeStrands D S ⊗ pipeStrands D S' ⟶ pipeStrands D S' ⊗ pipeStrands D S}
    (h : (π ⊗ₘ ρ) ≫ pairProj X Y ≫ (pairBraiding X Y).hom.1 =
      (g ≫ (ρ' ⊗ₘ π')) ≫ pairProj Y X)
    (q : R ⟶ Z.X ⊗ W) :
    glueStrands D π (glueStrands D ρ q) ≫ (headCross true X Y Z).1 ▷ W =
      (pairStrandsIso D S S' R).hom ≫ g ▷ R ≫ (pairStrandsIso D S' S R).inv ≫
        glueStrands D ρ' (glueStrands D π' q) := by
  have hb : pairProj (X ⊗ Y) Z ≫ (α_ X Y Z).hom.1 ≫ (headCross true X Y Z).1 =
      (pairBraiding X Y).hom.1 ▷ Z.X ≫ pairProj (Y ⊗ X) Z ≫ (α_ Y X Z).hom.1 := by
    rw [← CrossingObject.comp_fst]
    simp only [headCross, cross, cond_true, Iso.hom_inv_id_assoc, CrossingObject.comp_fst]
    exact CrossingObject.pairProj_whiskerRight_assoc (pairBraiding X Y).hom Z _
  have key : ∀ {A A' P P' Q Q' : C} (i : A ≅ (pipeStrands D S ⊗ pipeStrands D S') ⊗ R)
      (j : A' ≅ (pipeStrands D S' ⊗ pipeStrands D S) ⊗ R)
      (a : pipeStrands D S ⊗ pipeStrands D S' ⟶ P) (a' : pipeStrands D S' ⊗ pipeStrands D S ⟶ P')
      (t : P ⊗ Z.X ⟶ Q) (t' : P' ⊗ Z.X ⟶ Q') (b : P ⟶ P') (c : Q ⟶ Q'),
      a ≫ b = g ≫ a' → t ≫ c = b ▷ Z.X ≫ t' →
      (i.hom ≫ (a ⊗ₘ q) ≫ (α_ P Z.X W).inv ≫ t ▷ W) ≫ c ▷ W =
        i.hom ≫ g ▷ R ≫ j.inv ≫ j.hom ≫ (a' ⊗ₘ q) ≫ (α_ P' Z.X W).inv ≫ t' ▷ W := by
    intro A A' P P' Q Q' i j a a' t t' b c h₁ h₂
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight, h₂]
    rw [← tensorHom_id g, tensorHom_comp_tensorHom_assoc, Category.id_comp, ← h₁,
      comp_whiskerRight, ← associator_inv_naturality_left_assoc, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rw [glueStrands_glueStrands, glueStrands_glueStrands]
  refine key _ _ _ _ _ _ (pairBraiding X Y).hom.1 (headCross true X Y Z).1 ?_ ?_
  · exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _))
  · exact (Category.assoc _ _ _).trans hb

/-- Maps of the outer lines of a segment before glued strands. -/
theorem outerLines_glueStrands (a : D.T ⟶ D.T) (b : (D.Tᘁ : C) ⟶ (D.Tᘁ : C))
    (π : pipeStrands D S ⟶ X.X) (q : R ⟶ Z.X ⊗ W) :
    a ▷ _ ≫ D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ b ▷ R ≫ glueStrands D π q =
      glueStrands D ((a ▷ innerPipe D S ⊗ₘ b) ≫ π) q := by
  rw [← strandsIso_glueStrands D (a ▷ innerPipe D S ⊗ₘ b) q]
  simp only [← Category.assoc]
  refine congrArg (· ≫ glueStrands D π q) ?_
  simp only [strandsIso, MonoidalCategory.tensorHom_def, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  monoidal

/-- A map of the first line of a segment before glued strands. -/
theorem firstLine_glueStrands (a : D.T ⟶ D.T) (π : pipeStrands D S ⟶ X.X) (q : R ⟶ Z.X ⊗ W) :
    a ▷ _ ≫ glueStrands D π q = glueStrands D (a ▷ innerPipe D S ▷ (D.Tᘁ : C) ≫ π) q := by
  have e := outerLines_glueStrands D a (𝟙 (D.Tᘁ : C)) π q
  rw [tensorHom_id] at e
  simpa using e

/-- **The turned flips of a window between the maps of two segments to their pipes** are the
crossing of the pipes. -/
theorem windowCross_glueStrands (q : R ⟶ Z.X ⊗ W) :
    (D.Tᘁ : C) ◁ (glueStrands D
          (((outerWeight D).hom ▷ innerPipe D S ⊗ₘ (sheetRatio D).homᘁ) ≫ aroundProj D S)
          (glueStrands D (pipeMap D S') q) ≫
        (headCross true (pipeObject D S) (pipeObject D S') Z).1 ▷ W) =
      windowCross (rightTurn θ D.T (sideVertex D)) D.vertexBar (halfTurn θ D.T D.vertexBar)
          (leftTurn θ D.T (sideVertex D))
          (D.Tᘁ : C) D.T S (D.Tᘁ : C) D.T S' (D.Tᘁ : C) R ≫
        (D.Tᘁ : C) ◁ glueStrands D (pipeMap D S')
          (glueStrands D
            (((outerWeight D).hom ▷ innerPipe D S ⊗ₘ (sheetRatio D).homᘁ) ≫ aroundProj D S)
            q) := by
  have before : glueStrands D
        (((outerWeight D).hom ▷ innerPipe D S ⊗ₘ (sheetRatio D).homᘁ) ≫ aroundProj D S)
        (glueStrands D (pipeMap D S') q) =
      ((outerWeight D).hom ▷ _ ≫ D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ ((sheetRatio D).homᘁ ▷ _ ≫
        (D.Tᘁ : C) ◁ (outerWeight D).hom ▷ _)) ≫
        glueStrands D (aroundProj D S) (glueStrands D (flipProj D S') q) := by
    rw [pipeMap, ← firstLine_glueStrands, ← outerLines_glueStrands, ← whisker_glueStrands]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have after : glueStrands D (pipeMap D S')
        (glueStrands D
          (((outerWeight D).hom ▷ innerPipe D S ⊗ₘ (sheetRatio D).homᘁ) ≫ aroundProj D S) q) =
      ((outerWeight D).hom ▷ _ ≫ D.T ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁
        ((outerWeight D).hom ▷ _ ≫ D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ ((sheetRatio D).homᘁ) ▷ R)) ≫
        glueStrands D (flipProj D S') (glueStrands D (aroundProj D S) q) := by
    rw [pipeMap, ← firstLine_glueStrands, ← outerLines_glueStrands, ← whisker_glueStrands]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [← whisker_glueStrands]
  have flips := windowCross_natural (crossWeights_transpose D) (crossWeights_vertexBar D)
    (crossWeights_dualFlip D) (crossWeights_dualStrandBar D)
      (D.Tᘁ : C) D.T S (D.Tᘁ : C) D.T S' (D.Tᘁ : C) R
  have strip : windowCross (transpose D.T (D.Tᘁ : C) D.vertex) D.vertexBar (dualFlip D D.vertexBar)
      (dualStrandBar D (D.sheetBimodule 1) D.vertex)
        (D.Tᘁ : C) D.T S (D.Tᘁ : C) D.T S' (D.Tᘁ : C) R ≫
        (D.Tᘁ : C) ◁ glueStrands D (flipProj D S') (glueStrands D (aroundProj D S) q) =
      (D.Tᘁ : C) ◁ (glueStrands D (aroundProj D S) (glueStrands D (flipProj D S') q) ≫
        (headCross true (pipeObject D S) (pipeObject D S') Z).1 ▷ W) := by
    rw [glueStrands_headCross D (stripCross_flipProj_pairBraiding D S S') q,
      windowCross_pairStrands, ← MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
  refine Eq.trans ?_
    (congrArg (fun t => windowCross _ _ _ _ _ _ _ _ _ _ _ _ ≫ (D.Tᘁ : C) ◁ t) after.symm)
  rw [before, Category.assoc, MonoidalCategory.whiskerLeft_comp, ← strip]
  exact ((reassoc_of% flips) _).trans
    (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_comp _ _ _).symm)

end FieldTheoryResults.Orbifold

end
