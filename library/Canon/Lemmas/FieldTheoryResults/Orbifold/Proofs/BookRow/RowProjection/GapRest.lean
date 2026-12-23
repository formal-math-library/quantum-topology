/-
A gap at rest and its flip past a crossing line.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RegionBlock

/-!
# Gaps at rest past a crossing line

At rest a gap consists of a line and a dual line.  A line over the triangles at the bottom crosses
one of the two by a vertex and passes the other, a line over the triangles at the top the mirror
of this.  The crossing back of a dual line flips the gap to the dual line and the line at the ends
of two regions, which both lines cross by vertices, and it carries the one crossing to the other.

## Main definitions

* `FieldTheoryResults.Orbifold.gapRestCross`, `gapFlipCross`: the crossings of a gap at rest and flipped,
  with their inverses `gapRestCrossBar`, `gapFlipCrossBar`.

## Main results

* `FieldTheoryResults.Orbifold.gapContraction_cross`: the contraction of a gap at rest passes a line.
* `FieldTheoryResults.Orbifold.gapFlip_cross`, `gapFlip_crossBar`: the flip passes a line.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The crossings of a gap at rest. -/
def gapRestCross : Fin 2 → ((D.T ⊗ (D.Tᘁ : C)) ⊗ D.T ⟶ D.T ⊗ (D.T ⊗ (D.Tᘁ : C))) :=
  ![crossPair D.vertex (β_ D.T (D.Tᘁ : C)).inv,
    crossPair (β_ D.T D.T).hom (transpose D.T (D.Tᘁ : C) D.vertex)]

/-- The crossings back of a gap at rest. -/
def gapRestCrossBar : Fin 2 → (D.T ⊗ (D.T ⊗ (D.Tᘁ : C)) ⟶ (D.T ⊗ (D.Tᘁ : C)) ⊗ D.T) :=
  ![crossPairBar D.vertexBar (β_ D.T (D.Tᘁ : C)).hom,
    crossPairBar (β_ D.T D.T).inv (dualStrandBar D (D.sheetBimodule 0) D.vertexBar)]

/-- The crossings of a flipped gap. -/
def gapFlipCross : Fin 2 → (((D.Tᘁ : C) ⊗ D.T) ⊗ D.T ⟶ D.T ⊗ ((D.Tᘁ : C) ⊗ D.T)) :=
  ![crossPair (transpose D.T (D.Tᘁ : C) D.vertexBar) D.vertex,
    crossPair (transpose D.T (D.Tᘁ : C) D.vertex) D.vertexBar]

/-- The crossings back of a flipped gap. -/
def gapFlipCrossBar : Fin 2 → (D.T ⊗ ((D.Tᘁ : C) ⊗ D.T) ⟶ ((D.Tᘁ : C) ⊗ D.T) ⊗ D.T) :=
  ![crossPairBar (dualStrandBar D (D.sheetBimodule 1) D.vertex) D.vertexBar,
    crossPairBar (dualStrandBar D (D.sheetBimodule 0) D.vertexBar) D.vertex]

/-- The coaction on the inner side of a dual line passes a line of the other sheet. -/
theorem coLeft_transpose_vertex :
    coLeft (dualBimodule D (D.sheetBimodule 1)).actLeft ▷ D.T ≫ (α_ D.A (D.Tᘁ : C) D.T).hom ≫
        D.A ◁ transpose D.T (D.Tᘁ : C) D.vertex =
      transpose D.T (D.Tᘁ : C) D.vertex ≫
        D.T ◁ coLeft (dualBimodule D (D.sheetBimodule 1)).actLeft ≫
          (α_ D.T D.A (D.Tᘁ : C)).inv ≫ (β_ D.A D.T).inv ▷ (D.Tᘁ : C) ≫
            (α_ D.A D.T (D.Tᘁ : C)).hom := by
  have h : D.vertex ▷ D.A ≫ actFirstRight true (D.actAt 1) D.T =
      actSecondRight (D.actAt 1) D.T ≫ D.vertex := (isCrossing_line D 1).rightOther.symm
  have e := coRight_natural h
  rw [coRight_actFirstRight, coRight_actSecondRight] at e
  have v : D.vertex ≫ coRight (D.actAt 1) ▷ D.T ≫ (α_ D.T D.A D.T).hom =
      (D.T ◁ coRight (D.actAt 1) ≫ (α_ D.T D.T D.A).inv ≫ D.vertex ▷ D.A ≫
        (α_ D.T D.T D.A).hom) ≫ D.T ◁ (crossLeftwards true D.A D.T).hom := by
    rw [← cancel_mono (D.T ◁ (crossLeftwards true D.A D.T).inv ≫ (α_ D.T D.T D.A).inv)]
    simpa using e
  simp only [dualBimodule, sheetBimodule, ← bendOutput_coRight D.isRibbon D.symmetric]
  rw [bendOutput_transpose, v, transpose_whiskerLeft, Category.assoc,
    ← cancel_mono (α_ D.A D.T (D.Tᘁ : C)).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← cancel_mono ((crossLeftwards true D.A D.T).inv ▷ (D.Tᘁ : C)), Category.assoc,
    ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id,
    ← cancel_mono (α_ D.T D.A (D.Tᘁ : C)).hom, ← transpose_bendOutput]
  simp [crossLeftwards]

/-- **The contraction of a gap at rest passes a line of either sheet.** -/
theorem gapContraction_cross (i : Fin 2) :
    contraction (D.actAt 0) (dualBimodule D (D.sheetBimodule 1)).actLeft ▷ D.T ≫
        gapRestCross D i =
      gapRestCross D i ≫
        D.T ◁ contraction (D.actAt 0) (dualBimodule D (D.sheetBimodule 1)).actLeft := by
  let l := (dualBimodule D (D.sheetBimodule 1)).actLeft
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · let c : (D.T ⊗ (D.Tᘁ : C)) ⊗ D.T ⟶ (D.T ⊗ D.T) ⊗ (D.Tᘁ : C) :=
      (α_ D.T (D.Tᘁ : C) D.T).hom ≫ D.T ◁ (β_ D.T (D.Tᘁ : C)).inv ≫
        (α_ D.T D.T (D.Tᘁ : C)).inv
    have below : contraction (D.actAt 0) l ▷ D.T ≫ c =
        c ≫ contraction (actFirstRight false (D.actAt 0) D.T) l := by
      rw [DefectTQFT.contraction_actFirstRight]
      simp [c, crossLeftwards]
    have vert : contraction (actFirstRight false (D.actAt 0) D.T) l ≫ D.vertex ▷ (D.Tᘁ : C) =
        D.vertex ▷ (D.Tᘁ : C) ≫ contraction (actSecondRight (D.actAt 0) D.T) l := by
      simpa using (contraction_natural (g := 𝟙 (D.Tᘁ : C)) (l := l) (l' := l)
        D.vertex_right_first (by simp)).symm
    have e : gapRestCross D 0 = c ≫ D.vertex ▷ (D.Tᘁ : C) ≫ (α_ D.T D.T (D.Tᘁ : C)).hom := by
      simp [gapRestCross, crossPair, c]
    rw [e, reassoc_of% below, reassoc_of% vert, contraction_actSecondRight]
    simp [l]
  · have nat : D.actAt 0 ▷ D.T ≫ (β_ D.T D.T).hom = (α_ D.T D.A D.T).hom ≫
        D.T ◁ (β_ D.A D.T).hom ≫ (α_ D.T D.T D.A).inv ≫ (β_ D.T D.T).hom ▷ D.A ≫
          (α_ D.T D.T D.A).hom ≫ D.T ◁ D.actAt 0 := by
      rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
      simp only [Category.assoc]
    let tv := transpose D.T (D.Tᘁ : C) D.vertex
    simp only [gapRestCross, Matrix.cons_val_one, Matrix.cons_val_zero, crossPair,
      ← coLeft_contraction]
    change _ = _ ≫ D.T ◁ (D.T ◁ coLeft l ≫ (α_ D.T D.A (D.Tᘁ : C)).inv ≫ D.actAt 0 ▷ _)
    calc
      _ = 𝟙 _ ⊗≫ D.T ◁ coLeft l ▷ D.T ⊗≫ (D.actAt 0 ▷ ((D.Tᘁ : C) ⊗ D.T) ≫ D.T ◁ tv) ⊗≫
          (β_ D.T D.T).hom ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ D.T ◁ (coLeft l ▷ D.T ≫ (α_ D.A (D.Tᘁ : C) D.T).hom ≫ D.A ◁ tv) ⊗≫
          (D.actAt 0 ▷ D.T ≫ (β_ D.T D.T).hom) ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ D.T ◁ tv ⊗≫ D.T ◁ D.T ◁ coLeft l ⊗≫
          D.T ◁ ((β_ D.A D.T).inv ≫ (β_ D.A D.T).hom) ▷ (D.Tᘁ : C) ⊗≫
          (β_ D.T D.T).hom ▷ D.A ▷ (D.Tᘁ : C) ⊗≫ D.T ◁ D.actAt 0 ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _ := by
        rw [coLeft_transpose_vertex, nat]; monoidal
      _ = 𝟙 _ ⊗≫ D.T ◁ tv ⊗≫
          ((D.T ⊗ D.T) ◁ coLeft l ≫ (β_ D.T D.T).hom ▷ (D.A ⊗ (D.Tᘁ : C))) ⊗≫
            D.T ◁ D.actAt 0 ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal

/-- The actions of the two sheets on a dual line commute past each other. -/
theorem dualLine_actLeft_comm :
    D.A ◁ (dualBimodule D (D.sheetBimodule 1)).actLeft ≫
        (dualBimodule D (D.sheetBimodule 0)).actLeft =
      (α_ D.A D.A (D.Tᘁ : C)).inv ≫ (β_ D.A D.A).inv ▷ (D.Tᘁ : C) ≫
        (α_ D.A D.A (D.Tᘁ : C)).hom ≫ D.A ◁ (dualBimodule D (D.sheetBimodule 0)).actLeft ≫
          (dualBimodule D (D.sheetBimodule 1)).actLeft := by
  let X := D.T
  let Q := (D.Tᘁ : C)
  let ev := evaluationTwisted θ X
  have two : ∀ r r' : X ⊗ D.A ⟶ X,
      X ◁ (D.A ◁ dualActRight θ r' ≫ dualActRight θ r) ≫ ev =
        𝟙 _ ⊗≫ (r ▷ D.A ≫ r') ▷ Q ⊗≫ ev := fun r r' => by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      dualActRight_evaluationTwisted D.isRibbon]
    calc
      _ = 𝟙 _ ⊗≫ ((X ⊗ D.A) ◁ dualActRight θ r' ≫ r ▷ Q) ⊗≫ ev := by monoidal
      _ = 𝟙 _ ⊗≫ r ▷ (D.A ⊗ Q) ⊗≫ (X ◁ dualActRight θ r' ≫ ev) := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [dualActRight_evaluationTwisted D.isRibbon]; monoidal
  refine evaluationTwisted_hom_ext (X := X) D.isRibbon ?_
  simp only [dualBimodule, sheetBimodule]
  rw [two, show D.actAt 0 ▷ D.A ≫ D.actAt 1 =
    actFirstRight true (D.actAt 1) D.A ≫ D.actAt 0 by
      simpa [crossLeftwards] using D.actAt_rev_comm 1]
  symm
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (β_ D.A D.A).inv ▷ Q ⊗≫
        (X ◁ (D.A ◁ dualActRight θ (D.actAt 0) ≫ dualActRight θ (D.actAt 1)) ≫ ev) := by
      monoidal
    _ = _ := by rw [two]; simp only [actFirstRight, crossLeftwards]; dsimp [X, Q, ev]; monoidal

/-- The left action of the first sheet on the dual line of a gap at rest, past the line. -/
def gapPassAct : D.A ⊗ (D.T ⊗ (D.Tᘁ : C)) ⟶ D.T ⊗ (D.Tᘁ : C) :=
  (α_ D.A D.T (D.Tᘁ : C)).inv ≫ (β_ D.T D.A).inv ▷ (D.Tᘁ : C) ≫
    (α_ D.T D.A (D.Tᘁ : C)).hom ≫ D.T ◁ (dualBimodule D (D.sheetBimodule 0)).actLeft

/-- The contraction of a gap at rest is linear for the action that passes the line. -/
theorem gapContraction_passAct :
    D.A ◁ contraction (D.actAt 0) (dualBimodule D (D.sheetBimodule 1)).actLeft ≫ gapPassAct D =
      gapPassAct D ≫ contraction (D.actAt 0) (dualBimodule D (D.sheetBimodule 1)).actLeft := by
  let X := D.T
  let Q := (D.Tᘁ : C)
  let l := (dualBimodule D (D.sheetBimodule 0)).actLeft
  let l' := (dualBimodule D (D.sheetBimodule 1)).actLeft
  let u := η[D.A] ≫ Δ[D.A]
  let b := (β_ X D.A).inv
  let c := (β_ D.A D.A).inv
  have nat : D.A ◁ D.actAt 0 ≫ b = (α_ D.A X D.A).inv ≫ b ▷ D.A ≫ (α_ X D.A D.A).hom ≫
      X ◁ c ≫ (α_ X D.A D.A).inv ≫ D.actAt 0 ▷ D.A := by
    rw [braiding_inv_naturality_right, BraidedCategory.braiding_tensor_left_inv]
    simp [b, c, X]
  have passes : D.A ◁ u ≫ (α_ D.A D.A D.A).inv ≫ c ▷ D.A ≫ (α_ D.A D.A D.A).hom ≫
      D.A ◁ c ≫ (α_ D.A D.A D.A).inv = (ρ_ D.A).hom ≫ (λ_ D.A).inv ≫ u ▷ D.A := by
    have e := braiding_inv_naturality_right D.A u
    rw [BraidedCategory.braiding_tensor_left_inv, braiding_inv_tensorUnit_left] at e
    simpa [c] using e
  simp only [gapPassAct, contraction, MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ (D.A ⊗ X) ◁ u ▷ Q ⊗≫ (D.A ◁ D.actAt 0) ▷ (D.A ⊗ Q) ⊗≫
        ((D.A ⊗ X) ◁ l' ≫ b ▷ Q) ⊗≫ X ◁ l := by monoidal
    _ = 𝟙 _ ⊗≫ (D.A ⊗ X) ◁ u ▷ Q ⊗≫ (D.A ◁ D.actAt 0 ≫ b) ▷ (D.A ⊗ Q) ⊗≫
        X ◁ (D.A ◁ l' ≫ l) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((D.A ⊗ X) ◁ u ≫ b ▷ (D.A ⊗ D.A)) ▷ Q ⊗≫ X ◁ c ▷ (D.A ⊗ Q) ⊗≫
        (D.actAt 0 ▷ ((D.A ⊗ D.A) ⊗ Q) ≫ X ◁ (c ▷ Q)) ⊗≫ X ◁ (D.A ◁ l ≫ l') := by
      rw [nat, dualLine_actLeft_comm]; monoidal
    _ = 𝟙 _ ⊗≫ b ▷ Q ⊗≫ X ◁ (D.A ◁ u ≫ (α_ D.A D.A D.A).inv ≫ c ▷ D.A ≫
          (α_ D.A D.A D.A).hom ≫ D.A ◁ c ≫ (α_ D.A D.A D.A).inv) ▷ Q ⊗≫
        (D.actAt 0 ▷ (D.A ⊗ (D.A ⊗ Q)) ≫ X ◁ (D.A ◁ l)) ⊗≫ X ◁ l' := by
      rw [← whisker_exchange (g := c ▷ Q), whisker_exchange (f := b)]; monoidal
    _ = 𝟙 _ ⊗≫ b ▷ Q ⊗≫ X ◁ ((u ▷ (D.A ⊗ Q)) ≫ (D.A ⊗ D.A) ◁ l) ⊗≫
        D.actAt 0 ▷ (D.A ⊗ Q) ⊗≫ X ◁ l' := by
      rw [passes, ← whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal


/-- The crossing back of a line and a dual line and then the crossing is the contraction with the
action that passes the line. -/
theorem gapRestBar_cross_snd :
    gapRestCrossBar D 1 ≫ gapRestCross D 1 = contraction (D.actAt 1) (gapPassAct D) := by
  let X := D.T
  let Q := (D.Tᘁ : C)
  let l := (dualBimodule D (D.sheetBimodule 0)).actLeft
  let u := η[D.A] ≫ Δ[D.A]
  let b := (β_ D.T D.T).hom
  let bi := (β_ D.T D.T).inv
  have st : dualStrandBar D (D.sheetBimodule 0) D.vertexBar ≫
      transpose D.T (D.Tᘁ : C) D.vertex = contraction (D.actAt 1) l := by
    simpa [vertexAt, l] using dualLine_bar_comp D 0
  have nat : D.T ◁ D.actAt 1 ≫ b = (α_ D.T D.T D.A).inv ≫ b ▷ D.A ≫ (α_ D.T D.T D.A).hom ≫
      D.T ◁ (β_ D.T D.A).hom ≫ (α_ D.T D.A D.T).inv ≫ D.actAt 1 ▷ D.T := by
    rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
    simp [b]
  have pass : X ◁ u ≫ (α_ X D.A D.A).inv ≫ (β_ X D.A).hom ▷ D.A ≫ (α_ D.A X D.A).hom =
      (ρ_ X).hom ≫ (λ_ X).inv ≫ u ▷ X ≫ (α_ D.A D.A X).hom ≫ D.A ◁ (β_ X D.A).inv := by
    have e := BraidedCategory.braiding_naturality_right X u
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at e
    rw [← cancel_mono (D.A ◁ (β_ X D.A).hom ≫ (α_ D.A D.A X).inv)]
    simpa using e
  calc
    _ = (α_ D.T X Q).inv ≫ bi ▷ Q ≫ (α_ X D.T Q).hom ≫ X ◁ contraction (D.actAt 1) l ≫
        (α_ X D.T Q).inv ≫ b ▷ Q ≫ (α_ D.T X Q).hom := by
      rw [← st]
      simp [gapRestCross, gapRestCrossBar, crossPair, crossPairBar, bi, b, X, Q]
    _ = 𝟙 _ ⊗≫ bi ▷ Q ⊗≫ (X ⊗ D.T) ◁ u ▷ Q ⊗≫ (X ◁ D.actAt 1) ▷ (D.A ⊗ Q) ⊗≫
        ((X ⊗ D.T) ◁ l ≫ b ▷ Q) ⊗≫ 𝟙 _ := by
      simp only [contraction, MonoidalCategory.tensorHom_def, u, l, X, Q, bi, b]; monoidal
    _ = 𝟙 _ ⊗≫ bi ▷ Q ⊗≫ (X ⊗ D.T) ◁ u ▷ Q ⊗≫ (X ◁ D.actAt 1 ≫ b) ▷ (D.A ⊗ Q) ⊗≫
        (D.T ⊗ X) ◁ l ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; dsimp [X, Q]; monoidal
    _ = 𝟙 _ ⊗≫ bi ▷ Q ⊗≫ ((X ⊗ D.T) ◁ u ≫ b ▷ (D.A ⊗ D.A)) ▷ Q ⊗≫
        D.T ◁ (β_ X D.A).hom ▷ (D.A ⊗ Q) ⊗≫ D.actAt 1 ▷ (X ⊗ (D.A ⊗ Q)) ⊗≫
          (D.T ⊗ X) ◁ l ⊗≫ 𝟙 _ := by
      rw [nat]; dsimp [X, Q]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ D.T D.T).inv ≫ (β_ D.T D.T).hom) ▷ Q ⊗≫
        D.T ◁ (X ◁ u ≫ (α_ X D.A D.A).inv ≫ (β_ X D.A).hom ▷ D.A ≫ (α_ D.A X D.A).hom) ▷ Q ⊗≫
        D.actAt 1 ▷ (X ⊗ (D.A ⊗ Q)) ⊗≫ (D.T ⊗ X) ◁ l ⊗≫ 𝟙 _ := by
      rw [whisker_exchange (f := b)]; dsimp [X, Q, b, bi]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ u ▷ (X ⊗ Q) ⊗≫
        ((D.T ⊗ D.A) ◁ ((β_ X D.A).inv ▷ Q) ≫ D.actAt 1 ▷ ((X ⊗ D.A) ⊗ Q)) ⊗≫
        (D.T ⊗ X) ◁ l ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, pass]; dsimp [X, Q]; monoidal
    _ = _ := by
      rw [whisker_exchange]
      simp only [contraction, gapPassAct, MonoidalCategory.tensorHom_def, u, l, X, Q]
      monoidal

/-- The crossings of a gap at rest one after the other. -/
theorem gapRest_cross_bar (i : Fin 2) :
    gapRestCross D i ≫ gapRestCrossBar D i =
      ![contraction (actFirstRight true (D.actAt 1) (D.Tᘁ : C)) D.bimodule.actLeft,
        contraction (actSecondRight (dualBimodule D (D.sheetBimodule 0)).actRight D.T)
          D.bimodule.actLeft] i := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have ts := line_comp_bar D 1
    simp [vertexAt, sheetBimodule] at ts
    simp [gapRestCross, gapRestCrossBar, crossPair, crossPairBar,
      DefectTQFT.contraction_actFirstRight, crossLeftwards, ← comp_whiskerRight_assoc, ts]
  · have ts := dualLine_comp_bar D 0
    simp [vertexAt] at ts
    simp [gapRestCross, gapRestCrossBar, crossPair, crossPairBar, contraction_actSecondRight,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ts]

/-- The contractions at the sides of a gap at rest. -/
theorem gapRestBar_cross (i : Fin 2) :
    gapRestCrossBar D i ≫ gapRestCross D i =
      ![contraction (D.actAt 0) (actFirstLeft D.bimodule.actLeft (D.Tᘁ : C)),
        contraction (D.actAt 1) (gapPassAct D)] i := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have st := line_bar_comp D 1
    simp [vertexAt, sheetBimodule] at st
    simp [gapRestCross, gapRestCrossBar, crossPair, crossPairBar, contraction_actFirstLeft,
      ← comp_whiskerRight_assoc, st]
  · exact gapRestBar_cross_snd D

/-- The crossing back of a gap at rest absorbs the contractions at its sides. -/
theorem gapRestCrossBar_absorb (i : Fin 2) :
    gapRestCrossBar D i ≫ gapRestCross D i ≫ gapRestCrossBar D i = gapRestCrossBar D i := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have h : (D.vertexBar ≫ D.vertex) ≫ D.vertexBar = D.vertexBar := by
      have a := (isCrossingBar_line D 1).above_comp
      have st := line_bar_comp D 1
      simp [vertexAt, sheetBimodule] at a st
      rw [st]; exact a
    have h' := congrArg (· ▷ (D.Tᘁ : C)) h
    simp only [comp_whiskerRight, Category.assoc] at h'
    simp [gapRestCross, gapRestCrossBar, crossPair, crossPairBar, reassoc_of% h']
  · have h : (dualStrandBar D (D.sheetBimodule 0) D.vertexBar ≫
        transpose D.T (D.Tᘁ : C) D.vertex) ≫ dualStrandBar D (D.sheetBimodule 0) D.vertexBar =
        dualStrandBar D (D.sheetBimodule 0) D.vertexBar := by
      have a := (isCrossingBar_dualLine D 0).above_comp
      have st := dualLine_bar_comp D 0
      simp [vertexAt] at a st
      rw [st]; exact a
    have h' := congrArg (D.T ◁ ·) h
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at h'
    simp [gapRestCross, gapRestCrossBar, crossPair, crossPairBar, reassoc_of% h']

/-- **The contraction of a gap at rest passes a line back.** -/
theorem gapContraction_crossBar (i : Fin 2) :
    D.T ◁ contraction (D.actAt 0) (dualBimodule D (D.sheetBimodule 1)).actLeft ≫
        gapRestCrossBar D i =
      gapRestCrossBar D i ≫
        contraction (D.actAt 0) (dualBimodule D (D.sheetBimodule 1)).actLeft ▷ D.T := by
  let e := contraction (D.actAt 0) (dualBimodule D (D.sheetBimodule 1)).actLeft
  have below : e ▷ D.T ≫ gapRestCross D i ≫ gapRestCrossBar D i =
      (gapRestCross D i ≫ gapRestCrossBar D i) ≫ e ▷ D.T := by
    rw [gapRest_cross_bar]
    have hr : ∀ j, e ▷ D.A ≫ actSecondRight (dualBimodule D (D.sheetBimodule j)).actRight D.T =
        actSecondRight (dualBimodule D (D.sheetBimodule j)).actRight D.T ≫ e := fun j => by
      simpa [e, pairBimodule, dualBimodule, sheetBimodule] using
        contraction_actSecondRight_comm (D.sheetBimodule 0) (dualBimodule D (D.sheetBimodule 1))
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · have hv : e ▷ D.A ≫ actFirstRight true (D.actAt 1) (D.Tᘁ : C) =
          actFirstRight true (D.actAt 1) (D.Tᘁ : C) ≫ e := by
        simpa [e] using contraction_actFirstRight_rev D (dualBimodule D (D.sheetBimodule 1)) 0
      exact whiskerRight_comp_contraction D hv
    · exact whiskerRight_comp_contraction D (hr 0)
  have above : (gapRestCrossBar D i ≫ gapRestCross D i) ≫ D.T ◁ e =
      D.T ◁ e ≫ gapRestCrossBar D i ≫ gapRestCross D i := by
    rw [gapRestBar_cross]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · have hl : D.A ◁ e ≫ actFirstLeft D.bimodule.actLeft (D.Tᘁ : C) =
          actFirstLeft D.bimodule.actLeft (D.Tᘁ : C) ≫ e := by
        simpa [e, sheetBimodule] using
          contraction_actFirstLeft_comm (D.sheetBimodule 0) (dualBimodule D (D.sheetBimodule 1))
      exact (whiskerLeft_contraction_comm 0 hl).symm
    · exact (whiskerLeft_contraction_comm 1 (gapContraction_passAct D)).symm
  symm
  calc
    _ = gapRestCrossBar D i ≫ e ▷ D.T ≫ gapRestCross D i ≫ gapRestCrossBar D i := by
      rw [below, Category.assoc, reassoc_of% gapRestCrossBar_absorb D i]
    _ = ((gapRestCrossBar D i ≫ gapRestCross D i) ≫ D.T ◁ e) ≫ gapRestCrossBar D i := by
      rw [reassoc_of% gapContraction_cross D i]; simp [e]
    _ = _ := by
      rw [above]
      simp only [Category.assoc]
      rw [gapRestCrossBar_absorb]


/-- The part crossings of a flipped gap. -/
theorem isPartCrossing_gapFlip (i : Fin 2) :
    IsPartCrossing D
      (pairBimodule (dualBimodule D (D.sheetBimodule i.rev)) (D.sheetBimodule i.rev)) i
      (contraction (dualBimodule D (D.sheetBimodule 1)).actRight D.bimodule.actLeft)
      (gapFlipCross D i) (gapFlipCrossBar D i) := by
  have line := fun j => IsPartCrossing.of_inverse (isCrossing_line D j) (isCrossingBar_line D j)
    (line_comp_bar D j) (line_bar_comp D j)
  have dual := fun j => IsPartCrossing.of_inverse (isCrossing_dualLine D j)
    (isCrossingBar_dualLine D j) (dualLine_comp_bar D j) (dualLine_bar_comp D j)
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simpa [glue, gapFlipCross, gapFlipCrossBar, vertexAt, dualBimodule, sheetBimodule] using
      (dual 1).pair (line 1)
  · simpa [glue, gapFlipCross, gapFlipCrossBar, vertexAt, dualBimodule, sheetBimodule] using
      (dual 0).pair (line 0)

/-- The crossing of a dual line passes a line from a flipped gap to the gap at rest. -/
theorem dualLine_gap_cross (i : Fin 2) :
    transpose D.T (D.Tᘁ : C) D.vertexBar ▷ D.T ≫ gapRestCross D i =
      gapFlipCross D i ≫ D.T ◁ transpose D.T (D.Tᘁ : C) D.vertexBar := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp only [gapRestCross, gapFlipCross, Matrix.cons_val_zero]
    rw [← cancel_epi (α_ (D.Tᘁ : C) D.T D.T).inv, ← cancel_mono (α_ D.T D.T (D.Tᘁ : C)).inv]
    simpa [crossPair, dblCross] using dualLine_slide_fst D
  · simp only [gapRestCross, gapFlipCross, Matrix.cons_val_one, Matrix.cons_val_zero]
    refine rotate_crossPair (X := D.T) (S := (D.Tᘁ : C)) (a := D.vertex) (g := D.vertexBar)
      (b := D.vertexBar) ?_
    rw [← cancel_mono (α_ D.T D.T D.T).inv]
    simpa [onLast, crossPair] using vertexBar_pair_last D

/-- The flip of a gap and back. -/
theorem gapFlip_dualLine :
    dualStrandBar D (D.sheetBimodule 1) D.vertex ≫ transpose D.T (D.Tᘁ : C) D.vertexBar =
        contraction (D.actAt 0) (dualBimodule D (D.sheetBimodule 1)).actLeft ∧
      transpose D.T (D.Tᘁ : C) D.vertexBar ≫ dualStrandBar D (D.sheetBimodule 1) D.vertex =
        contraction (dualBimodule D (D.sheetBimodule 1)).actRight D.bimodule.actLeft :=
  ⟨dualLine_bar_comp D 1, dualLine_comp_bar D 1⟩

/-- **The flip of a gap passes a line of either sheet.** -/
theorem gapFlip_cross (i : Fin 2) :
    dualStrandBar D (D.sheetBimodule 1) D.vertex ▷ D.T ≫ gapFlipCross D i =
      gapRestCross D i ≫ D.T ◁ dualStrandBar D (D.sheetBimodule 1) D.vertex := by
  let f := dualStrandBar D (D.sheetBimodule 1) D.vertex
  let g := transpose D.T (D.Tᘁ : C) D.vertexBar
  obtain ⟨fg, gf⟩ := gapFlip_dualLine D
  have bar : D.IsCrossingBar (dualBimodule D (D.sheetBimodule 1)) 0 f :=
    isCrossingBar_dualLine D 1
  calc
    _ = f ▷ D.T ≫ (gapFlipCross D i ≫ D.T ◁ g) ≫ D.T ◁ f := by
      rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, gf,
        (isPartCrossing_gapFlip D i).above]
    _ = (f ≫ g) ▷ D.T ≫ gapRestCross D i ≫ D.T ◁ f := by
      rw [← dualLine_gap_cross D i]; simp [f, g]
    _ = gapRestCross D i ≫ D.T ◁ (contraction (D.actAt 0)
        (dualBimodule D (D.sheetBimodule 1)).actLeft ≫ f) := by
      rw [fg, reassoc_of% gapContraction_cross D i, ← MonoidalCategory.whiskerLeft_comp]
    _ = _ := by rw [bar.above_comp]

/-- The crossings of a gap at rest are linear on the left. -/
theorem gapRestCross_left (i : Fin 2) :
    actFirstLeft (![actFirstLeft D.bimodule.actLeft (D.Tᘁ : C), gapPassAct D] i) D.T ≫
        gapRestCross D i =
      D.A ◁ gapRestCross D i ≫ actFirstLeft D.bimodule.actLeft (D.T ⊗ (D.Tᘁ : C)) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact crossPair_left (isCrossing_line D 1).left
  · let X := D.T
    let Q := (D.Tᘁ : C)
    let l := (dualBimodule D (D.sheetBimodule 0)).actLeft
    let d := D.bimodule.actLeft
    let tv := transpose D.T (D.Tᘁ : C) D.vertex
    let b := (β_ D.T D.T).hom
    let bi := (β_ D.T D.A).inv
    have hl : actFirstLeft l D.T ≫ tv = D.A ◁ tv ≫ actFirstLeft d Q :=
      (isCrossing_dualLine D 0).left
    have nat : X ◁ d ≫ b = (α_ X D.A D.T).inv ≫ (β_ X D.A).hom ▷ D.T ≫ (α_ D.A X D.T).hom ≫
        D.A ◁ b ≫ (α_ D.A D.T X).inv ≫ d ▷ X := by
      rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
      simp [b, d, X]
    simp only [actFirstLeft, Category.assoc] at hl
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, gapRestCross, crossPair, gapPassAct,
      actFirstLeft]
    calc
      _ = 𝟙 _ ⊗≫ bi ▷ (Q ⊗ D.T) ⊗≫ X ◁ ((α_ D.A Q D.T).inv ≫ l ▷ D.T ≫ tv) ⊗≫ b ▷ Q ⊗≫
          𝟙 _ := by
        dsimp [X, Q, bi, l, tv, b]; monoidal
      _ = 𝟙 _ ⊗≫ (bi ▷ (Q ⊗ D.T) ≫ (X ⊗ D.A) ◁ tv) ⊗≫ (X ◁ d ≫ b) ▷ Q ⊗≫ 𝟙 _ := by
        rw [hl]; dsimp [X, Q, bi, tv, b, d]; monoidal
      _ = 𝟙 _ ⊗≫ D.A ◁ X ◁ tv ⊗≫ ((β_ D.T D.A).inv ≫ (β_ D.T D.A).hom) ▷ (D.T ⊗ Q) ⊗≫
          D.A ◁ b ▷ Q ⊗≫ d ▷ (X ⊗ Q) := by
        rw [← whisker_exchange, nat]; dsimp [X, Q, bi, tv, b, d]; monoidal
      _ = _ := by
        rw [Iso.inv_hom_id]; dsimp [X, Q, tv, b, d]; monoidal

/-- The flip of a gap is linear on the left for either sheet. -/
theorem gapFlip_left (i : Fin 2) :
    D.A ◁ dualStrandBar D (D.sheetBimodule 1) D.vertex ≫
        (pairBimodule (dualBimodule D (D.sheetBimodule i.rev)) (D.sheetBimodule i.rev)).actLeft =
      ![actFirstLeft D.bimodule.actLeft (D.Tᘁ : C), gapPassAct D] i ≫
        dualStrandBar D (D.sheetBimodule 1) D.vertex := by
  let f := dualStrandBar D (D.sheetBimodule 1) D.vertex
  let l := ![actFirstLeft D.bimodule.actLeft (D.Tᘁ : C), gapPassAct D] i
  let P := pairBimodule (dualBimodule D (D.sheetBimodule i.rev)) (D.sheetBimodule i.rev)
  let e := contraction (dualBimodule D (D.sheetBimodule 1)).actRight D.bimodule.actLeft
  have hF := isPartCrossing_gapFlip D i
  have hf : f ▷ D.T ≫ gapFlipCross D i = gapRestCross D i ≫ D.T ◁ f := gapFlip_cross D i
  have h₂ : actFirstLeft l D.T ≫ gapRestCross D i =
      D.A ◁ gapRestCross D i ≫ actFirstLeft D.bimodule.actLeft (D.T ⊗ (D.Tᘁ : C)) :=
    gapRestCross_left D i
  change D.A ◁ f ≫ P.actLeft = l ≫ f
  clear_value l
  have hc : (D.A ◁ f ≫ P.actLeft) ▷ D.T ≫ gapFlipCross D i =
      (l ≫ f) ▷ D.T ≫ gapFlipCross D i := by
    have h₁ := hF.crossing.left
    simp only [actFirstLeft, Category.assoc] at h₁ h₂
    rw [← cancel_epi (α_ D.A (D.T ⊗ (D.Tᘁ : C)) D.T).inv, comp_whiskerRight_assoc,
      comp_whiskerRight_assoc, ← associator_inv_naturality_middle_assoc, h₁, hf, reassoc_of% h₂,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hf, MonoidalCategory.whiskerLeft_comp_assoc,
      associator_inv_naturality_right_assoc, whisker_exchange]
  have hd := congrArg (fun z => z ≫ gapFlipCrossBar D i) hc
  simp only [Category.assoc, hF.comp_bar] at hd
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc] at hd
  have key := eq_of_contraction_below (D := D) P.actRight_one hd
  have fe : f ≫ e = f := (isCrossingBar_dualLine D 1).comp_below
  simp only [Category.assoc] at key
  rw [← hF.left, fe, ← MonoidalCategory.whiskerLeft_comp_assoc, fe] at key
  exact key

/-- **The flip of a gap passes a line back.** -/
theorem gapFlip_crossBar (i : Fin 2) :
    D.T ◁ dualStrandBar D (D.sheetBimodule 1) D.vertex ≫ gapFlipCrossBar D i =
      gapRestCrossBar D i ≫ dualStrandBar D (D.sheetBimodule 1) D.vertex ▷ D.T := by
  let f := dualStrandBar D (D.sheetBimodule 1) D.vertex
  let P := pairBimodule (dualBimodule D (D.sheetBimodule i.rev)) (D.sheetBimodule i.rev)
  let e := contraction (dualBimodule D (D.sheetBimodule 1)).actRight D.bimodule.actLeft
  have hF := isPartCrossing_gapFlip D i
  have bar : D.IsCrossingBar (dualBimodule D (D.sheetBimodule 1)) 0 f :=
    isCrossingBar_dualLine D 1
  have fe : f ≫ e = f := bar.comp_below
  have below : (gapRestCross D i ≫ gapRestCrossBar D i) ≫ f ▷ D.T =
      f ▷ D.T ≫ contraction P.actRight D.bimodule.actLeft := by
    rw [gapRest_cross_bar]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simpa [P, sheetBimodule, pairBimodule] using (contraction_natural (g := 𝟙 D.T)
        (l := D.bimodule.actLeft) (l' := D.bimodule.actLeft) bar.rightOther.symm (by simp)).symm
    · simpa [P, sheetBimodule, pairBimodule, dualBimodule] using
        (contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft)
          (l' := D.bimodule.actLeft) bar.right.symm (by simp)).symm
  have above : (gapRestCrossBar D i ≫ gapRestCross D i) ≫ D.T ◁ f =
      D.T ◁ f ≫ contraction (D.actAt i) P.actLeft := by
    rw [gapRestBar_cross]
    have hn := contraction_natural (f := 𝟙 D.T) (r := D.actAt i) (r' := D.actAt i) (by simp)
      (gapFlip_left D i)
    simp only [id_tensorHom] at hn
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals exact hn.symm
  symm
  calc
    _ = gapRestCrossBar D i ≫ f ▷ D.T ≫ contraction P.actRight D.bimodule.actLeft := by
      rw [← below]
      simp only [Category.assoc]
      rw [reassoc_of% gapRestCrossBar_absorb D i]
    _ = gapRestCrossBar D i ≫ f ▷ D.T ≫ gapFlipCross D i ≫ gapFlipCrossBar D i := by
      rw [hF.comp_bar, ← comp_whiskerRight_assoc, fe]
    _ = ((gapRestCrossBar D i ≫ gapRestCross D i) ≫ D.T ◁ f) ≫ gapFlipCrossBar D i := by
      rw [reassoc_of% gapFlip_cross D i]; simp [f]
    _ = _ := by
      rw [above, Category.assoc, hF.crossingBar.above_comp]

end FieldTheoryResults.Orbifold

end
