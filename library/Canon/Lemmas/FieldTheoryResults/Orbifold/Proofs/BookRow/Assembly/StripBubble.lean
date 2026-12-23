/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.SegmentWeights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.CrossVertex
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.CrossedTurns
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.Crossing

/-!
# Two strips that cross onto two pipes

The maps to a pipe through a segment, from the strands of the pipe and from the strands crossed
only outside, with the weights of the segment on the last line, still carry the lines to the
crossings of the pipe.  So the four flips of two strips become the braiding of the two pipes.
The flip round a slot in the picture of a letter is the one of two strips up to a quotient of
weights.

## Main definitions

* `FieldTheoryResults.Orbifold.flipProj`, `aroundProj`: the two maps.

## Main results

* `FieldTheoryResults.Orbifold.crossTurnBack_eq_aroundFlip`: the flip round a slot.
* `FieldTheoryResults.Orbifold.stripCross_flipProj_pairBraiding`: the braiding of two pipes.
-/

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SpecialOrbifoldDatum.CrossingObject

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **The flip round a slot of a letter is the flip round a slit**, between the ratio of the
weights of the sheets and its inverse. -/
theorem crossTurnBack_eq_aroundFlip :
    crossTurnBack θ D.T (D.T ◁ θ.inv.app D.T ≫ crossVertex D) =
      D.T ◁ ((sheetRatio D).homᘁ) ≫ aroundFlip D ≫ D.T ◁ ((sheetRatio D).invᘁ) := by
  let T := D.T
  let w := (sheetRatio D).hom
  let wi := (sheetRatio D).inv
  have hX : wi ▷ T ≫ D.vertex ≫ w ▷ T = crossVertex D := by
    simp only [wi, w, T, sheetRatio, crossVertex, SpecialOrbifoldDatum.vertex, Iso.trans_inv,
      Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, comp_whiskerRight, Category.assoc,
      inv_hom_whiskerRight_assoc]
    rw [← comp_whiskerRight_assoc (D.sheetWeight 0).hom (D.sheetWeight 1).hom,
      sheetWeight_comm D 0 1, comp_whiskerRight, Category.assoc, hom_inv_whiskerRight]
    simp
  have ht : transpose T (Tᘁ : C) ((β_ T T).hom ≫ crossVertex D) =
      (wᘁ) ▷ T ≫ transpose T (Tᘁ : C) ((β_ T T).hom ≫ D.vertex) ≫ T ◁ (wiᘁ) := by
    rw [← hX, ← BraidedCategory.braiding_naturality_right_assoc]
    refine (bentLeftTop_pre_snd _ wi).trans ?_
    rw [← Category.assoc (β_ T T).hom]
    exact (congrArg (· ≫ _) (bentLeftTop_post_fst _ w)).trans (Category.assoc _ _ _)
  rw [crossTurnBack_eq_transpose, ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [aroundFlip, Category.assoc]
  rw [show θ.hom.app D.T ≫ θ.inv.app D.T = 𝟙 D.T from θ.hom_inv_id_app D.T,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, ht,
    BraidedCategory.braiding_naturality_right_assoc]

/-- An inverse weight of the first sheet on the turned line passes a flip. -/
theorem sheetWeightInv_transpose_vertexBar :
    ((D.sheetWeight 0).invᘁ) ▷ D.T ≫ transpose D.T (D.Tᘁ : C) D.vertexBar =
      transpose D.T (D.Tᘁ : C) D.vertexBar ≫ D.T ◁ ((D.sheetWeight 0).invᘁ) := by
  let g := (D.sheetWeight 0).inv
  have e : D.T ◁ g ≫ D.vertexBar = D.vertexBar ≫ g ▷ D.T := by
    rw [← cancel_epi (D.T ◁ (D.sheetWeight 0).hom), reassoc_of% sheetFirst_vertexBar D,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight]
    simp [g]
  exact (bentLeftTop_post_fst _ g).symm.trans
    ((congrArg bentLeftTop e.symm).trans (bentLeftTop_pre_snd _ g))

/-- An inverse weight of the second sheet on the turned line passes the other flip. -/
theorem sheetWeightInv_transpose_vertex :
    ((D.sheetWeight 1).invᘁ) ▷ D.T ≫ transpose D.T (D.Tᘁ : C) D.vertex =
      transpose D.T (D.Tᘁ : C) D.vertex ≫ D.T ◁ ((D.sheetWeight 1).invᘁ) := by
  let g := (D.sheetWeight 1).inv
  have e : D.T ◁ g ≫ D.vertex = D.vertex ≫ g ▷ D.T := by
    rw [← cancel_epi (D.T ◁ (D.sheetWeight 1).hom), reassoc_of% sheetSecond_vertex_snd D,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight]
    simp [g]
  exact (bentLeftTop_post_fst _ g).symm.trans
    ((congrArg bentLeftTop e.symm).trans (bentLeftTop_pre_snd _ g))

variable [IsIdempotentComplete C] (S S' : C)

/-- **The map from the strands of a pipe to the pipe through a segment**, with the weight of the
segment. -/
def flipProj : pipeStrands D S ⟶ (pipeObject D S).X :=
  onTail D.T (D.T ⊗ S) (dualFlip D D.vertex) ≫
    (D.T ⊗ innerPipe D S) ◁ ((D.sheetWeight 0).invᘁ) ≫ segmentProj D S

/-- **The map from the strands crossed only outside to the pipe**, with the weight of the
second sheet on the last line. -/
def aroundProj : pipeStrands D S ⟶ (pipeObject D S).X :=
  slitFlipAround D S ≫ (D.T ⊗ innerPipe D S) ◁ ((D.sheetWeight 1).invᘁ) ≫ segmentProj D S

/-- It carries the line of the first sheet to the crossing of the pipe. -/
theorem flipProj_sigma :
    flipProj D S ▷ D.T ≫ (pipeObject D S).sigma 0 =
      pipeCross D S 0 ≫ D.T ◁ flipProj D S := by
  have w : ((D.T ⊗ innerPipe D S) ◁ ((D.sheetWeight 0).invᘁ)) ▷ D.T ≫ segmentCross D S 0 =
      segmentCross D S 0 ≫ D.T ◁ ((D.T ⊗ innerPipe D S) ◁ ((D.sheetWeight 0).invᘁ)) := by
    simp only [segmentCross, Matrix.cons_val_zero]
    rw [whiskerRight_snd_crossPair, crossPair_whiskerLeft_snd,
      sheetWeightInv_transpose_vertexBar]
  rw [flipProj, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    segmentProj_sigma, reassoc_of% w, reassoc_of% segment_flip_cross,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]

/-- It carries the line of the second sheet to the crossing of the pipe. -/
theorem aroundProj_sigma :
    aroundProj D S ▷ D.T ≫ (pipeObject D S).sigma 1 =
      innerCross D (innerPipe D S) ≫ D.T ◁ aroundProj D S := by
  have w : ((D.T ⊗ innerPipe D S) ◁ ((D.sheetWeight 1).invᘁ)) ▷ D.T ≫ segmentCross D S 1 =
      segmentCross D S 1 ≫ D.T ◁ ((D.T ⊗ innerPipe D S) ◁ ((D.sheetWeight 1).invᘁ)) := by
    simp only [segmentCross, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [whiskerRight_snd_crossPair, crossPair_whiskerLeft_snd,
      sheetWeightInv_transpose_vertex]
  rw [aroundProj, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    segmentProj_sigma, reassoc_of% w, reassoc_of% slitFlipAround_cross,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]

/-- **The four flips of two strips are the braiding of their pipes.** -/
theorem stripCross_flipProj_pairBraiding :
    (aroundProj D S ⊗ₘ flipProj D S') ≫ pairProj (pipeObject D S) (pipeObject D S') ≫
        (pairBraiding (pipeObject D S) (pipeObject D S')).hom.1 =
      (stripCross D S S' ≫ (flipProj D S' ⊗ₘ aroundProj D S)) ≫
        pairProj (pipeObject D S') (pipeObject D S) := by
  let X := pipeObject D S
  let Y := pipeObject D S'
  have h : contraction Y.bimodule.actRight X.bimodule.actLeft ≫ pairProj Y X = pairProj Y X := by
    rw [← pairProj_incl, Category.assoc, pairIncl_proj, Category.comp_id]
  refine (congrArg ((aroundProj D S ⊗ₘ flipProj D S') ≫ ·)
    (pairProj_pairBraiding X Y)).trans ?_
  refine (Category.assoc ..).symm.trans ?_
  refine (congrArg (· ≫ pairProj Y X) (tensorHom_bubbleBraiding_of_intertwine X Y
    (aroundProj_sigma D S) (flipProj_sigma D S') (stripCross_intertwine D S S'))).trans ?_
  exact (Category.assoc ..).trans (congrArg (_ ≫ ·) h)

end FieldTheoryResults.Orbifold

end
