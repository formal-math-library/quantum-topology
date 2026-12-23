/-
Two pipes that cross, on their strands.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleIso
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.Segment

/-!
# The four flips of two pipes that cross

The braiding of the pipes of two slots is read on their strands when the strands of the front pipe
are crossed only on the outside by a line of the second sheet.  Then only the outer lines of the
two pipes meet by flips, four in all; every other crossing of strands is a braiding.

## Main definitions

* `FieldTheoryResults.Orbifold.stripCross`: the strands of two pipes exchanged by four flips and braidings.

## Main results

* `FieldTheoryResults.Orbifold.tensorHom_bubbleBraiding_of_intertwine`: the bubble braiding through maps.
* `FieldTheoryResults.Orbifold.outerProj_pipeProj_bubbleBraiding`: the bubble braiding of two pipes.
* `FieldTheoryResults.Orbifold.stripCross_pairProj_pairBraiding`: their braiding in `C_A`.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Maps to two objects that carry a crossing of the second and of the first sheet give the
bubble braiding from an exchange of their sources that intertwines the two. -/
theorem tensorHom_bubbleBraiding_of_intertwine {D : SpecialOrbifoldDatum k θ}
    (X Y : D.CrossingObject) {M N : C} {c : M ⊗ D.T ⟶ D.T ⊗ M} {d : N ⊗ D.T ⟶ D.T ⊗ N}
    {π : M ⟶ X.X} {ρ : N ⟶ Y.X} {g : M ⊗ N ⟶ N ⊗ M}
    (hπ : π ▷ D.T ≫ X.sigma 1 = c ≫ D.T ◁ π) (hρ : ρ ▷ D.T ≫ Y.sigma 0 = d ≫ D.T ◁ ρ)
    (h : crossPair c d ≫ D.T ◁ (β_ M N).hom = g ▷ D.T ≫ crossPair d c) :
    (π ⊗ₘ ρ) ≫ bubbleBraiding X Y =
      (g ≫ (ρ ⊗ₘ π)) ≫ contraction Y.bimodule.actRight X.bimodule.actLeft := by
  refine comp_bubbleBraiding_of_intertwine X Y ?_
  rw [mixedPair, mixedPairSwap, reassoc_of% crossPair_natural hπ hρ,
    ← MonoidalCategory.whiskerLeft_comp, braiding_naturality,
    MonoidalCategory.whiskerLeft_comp, reassoc_of% h, comp_whiskerRight, Category.assoc,
    crossPair_natural hρ hπ]

variable (D : SpecialOrbifoldDatum k θ)

/-- Two lines one above the other pass a third by a vertex back. -/
theorem line_line_intertwine : crossPair D.vertexBar D.vertex ≫ D.T ◁ (β_ D.T D.T).hom =
    D.vertexBar ▷ D.T ≫ crossPair D.vertex D.vertexBar := by
  rw [← cancel_mono (α_ D.T D.T D.T).inv]
  simpa [onLast, crossPair] using (vertexBar_pair_last D).symm

/-- A dual line and a line pass a third by a turned vertex. -/
theorem dualLine_line_intertwine :
    crossPair (transpose D.T (D.Tᘁ : C) D.vertex) D.vertex ≫ D.T ◁ (β_ (D.Tᘁ : C) D.T).hom =
      transpose D.T (D.Tᘁ : C) D.vertex ▷ D.T ≫
        crossPair D.vertex (transpose D.T (D.Tᘁ : C) D.vertex) := by
  rw [← transpose_braiding_inv (X := D.T) (S := (D.Tᘁ : C))]
  exact (transpose_slide (vertex_slide_fst D)).symm

/-- A line and a dual line pass a third by a dual line crossed back. -/
theorem line_dualLine_intertwine :
    crossPair D.vertexBar (transpose D.T (D.Tᘁ : C) D.vertexBar) ≫
        D.T ◁ (β_ D.T (D.Tᘁ : C)).hom =
      dualStrandBar D (D.sheetBimodule 1) D.vertex ▷ D.T ≫
        crossPair (transpose D.T (D.Tᘁ : C) D.vertexBar) D.vertexBar := by
  have hs : dblCross D.vertexBar (β_ D.T D.T).hom ≫ D.vertexBar ▷ D.T =
      D.T ◁ D.vertexBar ≫ dblCross D.vertexBar D.vertexBar := by
    simpa [crossLeftwards, vertexAt] using
      slideBar_of_slide (isCrossing_line D 0) (line_slide D 0)
  have e := transpose_slide hs
  rw [transpose_braiding] at e
  have e' : transpose D.T (D.Tᘁ : C) D.vertexBar ▷ D.T ≫
      crossPair D.vertexBar (transpose D.T (D.Tᘁ : C) D.vertexBar) ≫
        D.T ◁ (β_ D.T (D.Tᘁ : C)).hom =
      crossPair (transpose D.T (D.Tᘁ : C) D.vertexBar) D.vertexBar := by
    rw [reassoc_of% e, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have hc : contraction (D.actAt 0) (dualBimodule D (D.sheetBimodule 1)).actLeft ▷ D.T ≫
      crossPair D.vertexBar (transpose D.T (D.Tᘁ : C) D.vertexBar) =
      crossPair D.vertexBar (transpose D.T (D.Tᘁ : C) D.vertexBar) :=
    contraction_whiskerRight_crossPair (contraction_vertexBar D) (isCrossing_dualLine D 1).left
  have hb : dualStrandBar D (D.sheetBimodule 1) D.vertex ≫
      transpose D.T (D.Tᘁ : C) D.vertexBar =
      contraction (D.actAt 0) (dualBimodule D (D.sheetBimodule 1)).actLeft :=
    dualLine_bar_comp D 1
  rw [← e', ← comp_whiskerRight_assoc, hb, reassoc_of% hc]

/-- Two dual lines pass a third by a vertex back turned half round. -/
theorem dualLine_dualLine_intertwine :
    crossPair (transpose D.T (D.Tᘁ : C) D.vertex) (transpose D.T (D.Tᘁ : C) D.vertexBar) ≫
        D.T ◁ (β_ (D.Tᘁ : C) (D.Tᘁ : C)).hom =
      dualFlip D D.vertexBar ▷ D.T ≫
        crossPair (transpose D.T (D.Tᘁ : C) D.vertexBar) (transpose D.T (D.Tᘁ : C) D.vertex) := by
  have e := dualFlip_cross D (vertex_slideBar_fst D)
  rw [show dualFlip D (β_ D.T D.T).hom = (β_ (D.Tᘁ : C) (D.Tᘁ : C)).hom by
    rw [dualFlip, transpose_braiding, transpose_braiding_inv]] at e
  exact e.symm

variable (S S' : C)

/-- A strand passed by the inner strands and the outer lines of the pipe behind it. -/
def strandCross {Z : C} (gV : Z ⊗ D.T ⟶ D.T ⊗ Z)
    (gW : Z ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ Z) : Z ⊗ pipeStrands D S ⟶ pipeStrands D S ⊗ Z :=
  crossPairBar (crossPairBar gV (β_ Z (innerPipe D S)).hom) gW

/-- **The strands of two pipes exchanged**: flips for the outer lines, braidings for the others. -/
def stripCross : pipeStrands D S ⊗ pipeStrands D S' ⟶ pipeStrands D S' ⊗ pipeStrands D S :=
  crossPair (crossPair (strandCross D S' D.vertexBar (dualStrandBar D (D.sheetBimodule 1) D.vertex))
      (strandCross D S' (β_ (innerPipe D S) D.T).hom (β_ (innerPipe D S) (D.Tᘁ : C)).hom))
    (strandCross D S' (transpose D.T (D.Tᘁ : C) D.vertex) (dualFlip D D.vertexBar))

/-- The exchange carries the two crossings of different sheets into each other. -/
theorem stripCross_intertwine :
    crossPair (innerCross D (innerPipe D S)) (pipeCross D S' 0) ≫
        D.T ◁ (β_ (pipeStrands D S) (pipeStrands D S')).hom =
      stripCross D S S' ▷ D.T ≫
        crossPair (pipeCross D S' 0) (innerCross D (innerPipe D S)) := by
  simp only [innerCross, pipeCross, Matrix.cons_val_zero]
  refine intertwine_back_pair (intertwine_back_pair ?_ ?_) ?_
  · exact intertwine_front_pair (intertwine_front_pair (line_line_intertwine D)
      (crossPair_braiding_under _)) (line_dualLine_intertwine D)
  · exact intertwine_front_pair (intertwine_front_pair (crossPair_braiding_over _)
      (crossPair_braiding_over _)) (crossPair_braiding_over _)
  · exact intertwine_front_pair (intertwine_front_pair (dualLine_line_intertwine D)
      (crossPair_braiding_under _)) (dualLine_dualLine_intertwine D)

variable [IsIdempotentComplete C]

/-- **The bubble braiding of two pipes on their strands.** -/
theorem outerProj_pipeProj_bubbleBraiding :
    (outerProj D S ⊗ₘ pipeProj D S') ≫ bubbleBraiding (pipeObject D S) (pipeObject D S') =
      (stripCross D S S' ≫ (pipeProj D S' ⊗ₘ outerProj D S)) ≫
        contraction (pipeObject D S').bimodule.actRight (pipeObject D S).bimodule.actLeft :=
  tensorHom_bubbleBraiding_of_intertwine (pipeObject D S) (pipeObject D S') (outerProj_sigma D S)
    (pipeProj_sigma (D := D) S' 0) (stripCross_intertwine D S S')

/-- **The braiding of two pipes in `C_A`**, the left one in front, on their strands. -/
theorem stripCross_pairProj_pairBraiding :
    (outerProj D S ⊗ₘ pipeProj D S') ≫ pairProj (pipeObject D S) (pipeObject D S') ≫
        (pairBraiding (pipeObject D S) (pipeObject D S')).hom.1 =
      (stripCross D S S' ≫ (pipeProj D S' ⊗ₘ outerProj D S)) ≫
        pairProj (pipeObject D S') (pipeObject D S) := by
  let X := pipeObject D S
  let Y := pipeObject D S'
  have h : contraction Y.bimodule.actRight X.bimodule.actLeft ≫ pairProj Y X = pairProj Y X := by
    rw [← pairProj_incl, Category.assoc, pairIncl_proj, Category.comp_id]
  refine (congrArg ((outerProj D S ⊗ₘ pipeProj D S') ≫ ·) (pairProj_pairBraiding X Y)).trans ?_
  refine (Category.assoc ..).symm.trans ?_
  refine (congrArg (· ≫ pairProj Y X) (outerProj_pipeProj_bubbleBraiding D S S')).trans ?_
  exact (Category.assoc ..).trans (congrArg (_ ≫ ·) h)

end FieldTheoryResults.Orbifold

end
