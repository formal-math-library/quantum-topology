/-
Flips beside a slot and the crossings of a line.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.LineStrand
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Transpose
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Strands

/-!
# Flips beside a slot pass a crossing line

A flip of two triangles passes a line that crosses them by the pentagon: before and after it the
line crosses the triangles that have the vertex of the line and is braided past the others.
Turning the legs round keeps this.

## Main definitions

* `FieldTheoryResults.Orbifold.dualFlip`: a map of two lines turned half round, on their duals.
* `FieldTheoryResults.Orbifold.aroundFlip`: a map of a line and a dual line with a crossing between them.

## Main results

* `FieldTheoryResults.Orbifold.rotate_crossPair`: turning an identity of three crossings.
* `FieldTheoryResults.Orbifold.dualFlip_vertex_cross`, `dualFlip_vertexBar_cross`, `aroundFlip_cross`:
  the flips past the line.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

section Rotate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B X S : C}

/-- An identity of three crossings with the last line turned round. -/
theorem rotate_crossPair [ExactPairing X S] {g g' : A ⊗ B ⟶ B ⊗ A}
    {a : B ⊗ X ⟶ X ⊗ B} {b : A ⊗ X ⟶ X ⊗ A} {a' : A ⊗ X ⟶ X ⊗ A} {b' : B ⊗ X ⟶ X ⊗ B}
    (h : g ▷ X ≫ crossPair a b = crossPair a' b' ≫ X ◁ g') :
    transpose X S a' ▷ B ≫ crossPair g' (transpose X S b') =
      crossPair (transpose X S a) g ≫ B ◁ transpose X S b := by
  have e := congrArg (transpose X S) h
  rw [transpose_whiskerRight, transpose_whiskerLeft, transpose_crossPair, transpose_crossPair]
    at e
  rw [← cancel_epi (α_ S A B).inv, ← cancel_mono (α_ B A S).inv]
  simpa [crossPair, crossPairBar] using e.symm

/-- A braiding of two strands exchanges their crossings of a line in front. -/
theorem braiding_crossPair [BraidedCategory C] {X Y T : C} (y : Y ⊗ T ⟶ T ⊗ Y) :
    (β_ X Y).hom ▷ T ≫ crossPair y (β_ X T).hom =
      crossPair (β_ X T).hom y ≫ T ◁ (β_ X Y).hom := by
  have e := BraidedCategory.braiding_naturality_right X y
  rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_hom] at e
  rw [← cancel_epi (α_ X Y T).inv, ← cancel_mono (α_ T Y X).inv]
  simpa [crossPair] using e.symm

end Rotate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The region on the first sheet of a vertex back comes from the crossed lines. -/
theorem vertexBar_contraction_first :
    onLast (contraction (D.actAt 0) D.bimodule.actLeft) ≫ D.vertexBar ▷ D.T =
      D.vertexBar ▷ D.T ≫ onLast (β_ D.T D.T).hom ≫
        contraction (D.actAt 0) D.bimodule.actLeft ▷ D.T ≫ onLast (β_ D.T D.T).inv := by
  have e := contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft)
    (l' := D.bimodule.actLeft) (isCrossing_line D 0).rightOther.symm (by simp)
  simp only [tensorHom_id] at e
  simpa [onLast, vertexAt, sheetBimodule, crossLeftwards, contraction_actSecondRight,
    contraction_actFirstRight] using e.symm

/-- **The pentagon of the vertices back.** -/
theorem vertexBar_pentagon_back :
    D.vertexBar ▷ D.T ≫ onLast (β_ D.T D.T).hom ≫ D.vertexBar ▷ D.T =
      onLast D.vertexBar ≫ D.vertexBar ▷ D.T ≫ onLast D.vertexBar := by
  have hl : onLast (β_ D.T D.T).inv ≫ onLast (β_ D.T D.T).hom = 𝟙 _ := by simp [onLast]
  have a : onLast D.vertexBar ≫ D.vertexBar ▷ D.T ≫ onLast D.vertexBar ≫
      contraction (D.actAt 1) D.bimodule.actLeft ▷ D.T =
      onLast D.vertexBar ≫ D.vertexBar ▷ D.T ≫ onLast D.vertexBar := by
    rw [← onLast_contraction D (f := D.vertexBar) ((isCrossing_line D 0).left),
      ← comp_whiskerRight_assoc,
      vertexBar_contraction]
  rw [← a, ← D.vertex_vertexBar, comp_whiskerRight, reassoc_of% vertexBar_pair_last D,
    onLast_comp_assoc, D.vertexBar_vertex, reassoc_of% vertexBar_contraction_first D,
    reassoc_of% hl, ← comp_whiskerRight, contraction_vertexBar]

/-- A map of two lines turned half round, on their duals. -/
def dualFlip (f : D.T ⊗ D.T ⟶ D.T ⊗ D.T) :
    (D.Tᘁ : C) ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ (D.Tᘁ : C) :=
  transpose D.T (D.Tᘁ : C) (transpose D.T (D.Tᘁ : C) f)

variable {g g' f f' a b : D.T ⊗ D.T ⟶ D.T ⊗ D.T}

/-- A map turned half round passes a line when the map does. -/
theorem dualFlip_cross (h : g ▷ D.T ≫ crossPair f b = crossPair a f' ≫ D.T ◁ g') :
    dualFlip D f ▷ D.T ≫
        crossPair (transpose D.T (D.Tᘁ : C) b) (transpose D.T (D.Tᘁ : C) g) =
      crossPair (transpose D.T (D.Tᘁ : C) g') (transpose D.T (D.Tᘁ : C) a) ≫
        D.T ◁ dualFlip D f' :=
  rotate_crossPair (X := D.T) (S := (D.Tᘁ : C)) (rotate_crossPair (X := D.T) (S := (D.Tᘁ : C)) h)

/-- **The flip to the triangles at a slot passes a line of either sheet.** -/
theorem dualFlip_vertex_cross :
    (dualFlip D D.vertex ▷ D.T ≫ crossPair (transpose D.T (D.Tᘁ : C) D.vertexBar)
        (transpose D.T (D.Tᘁ : C) D.vertexBar) =
      crossPair (β_ D.T (D.Tᘁ : C)).inv (transpose D.T (D.Tᘁ : C) D.vertexBar) ≫
        D.T ◁ dualFlip D D.vertex) ∧
    dualFlip D D.vertex ▷ D.T ≫
        crossPair (β_ (D.Tᘁ : C) D.T).hom (transpose D.T (D.Tᘁ : C) D.vertex) =
      crossPair (transpose D.T (D.Tᘁ : C) D.vertex) (transpose D.T (D.Tᘁ : C) D.vertex) ≫
        D.T ◁ dualFlip D D.vertex := by
  constructor
  · rw [← transpose_braiding (X := D.T) (S := (D.Tᘁ : C))]
    refine dualFlip_cross D ?_
    rw [← cancel_mono (α_ D.T D.T D.T).inv]
    simpa [onLast, crossPair] using vertexBar_pair_last D
  · rw [← transpose_braiding_inv (X := D.T) (S := (D.Tᘁ : C))]
    exact dualFlip_cross D (vertex_slideBar_third D)

/-- **The flip back from the triangles at a slot passes a line of either sheet.** -/
theorem dualFlip_vertexBar_cross :
    (dualFlip D D.vertexBar ▷ D.T ≫
        crossPair (β_ D.T (D.Tᘁ : C)).inv (transpose D.T (D.Tᘁ : C) D.vertexBar) =
      crossPair (transpose D.T (D.Tᘁ : C) D.vertexBar)
          (transpose D.T (D.Tᘁ : C) D.vertexBar) ≫
        D.T ◁ dualFlip D D.vertexBar) ∧
    dualFlip D D.vertexBar ▷ D.T ≫ crossPair (transpose D.T (D.Tᘁ : C) D.vertex)
        (transpose D.T (D.Tᘁ : C) D.vertex) =
      crossPair (β_ (D.Tᘁ : C) D.T).hom (transpose D.T (D.Tᘁ : C) D.vertex) ≫
        D.T ◁ dualFlip D D.vertexBar := by
  constructor
  · rw [← transpose_braiding (X := D.T) (S := (D.Tᘁ : C))]
    refine dualFlip_cross D ?_
    rw [← cancel_mono (α_ D.T D.T D.T).inv]
    simpa [onLast, crossPair] using vertexBar_pentagon_back D
  · rw [← transpose_braiding_inv (X := D.T) (S := (D.Tᘁ : C))]
    exact dualFlip_cross D (vertex_slideBar_snd D)

/-- A map of a line and a dual line with a crossing between them. -/
def aroundFlip : D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C) :=
  (β_ D.T (D.Tᘁ : C)).hom ≫ transpose D.T (D.Tᘁ : C) ((β_ D.T D.T).hom ≫ D.vertex)

/-- **The flip round a slit passes a line of the second sheet.** -/
theorem aroundFlip_cross :
    aroundFlip D ▷ D.T ≫ crossPair D.vertexBar (transpose D.T (D.Tᘁ : C) D.vertex) =
      crossPair (β_ D.T D.T).hom (transpose D.T (D.Tᘁ : C) D.vertex) ≫
        D.T ◁ aroundFlip D := by
  let b := (β_ D.T D.T).hom ≫ D.vertex
  have n : onLast D.vertex ≫ (β_ D.T D.T).hom ▷ D.T ≫ onLast (β_ D.T D.T).hom =
      (β_ D.T D.T).hom ▷ D.T ≫ onLast (β_ D.T D.T).hom ≫ D.vertex ▷ D.T := by
    have e := BraidedCategory.braiding_naturality_right D.T D.vertex
    rw [BraidedCategory.braiding_tensor_right_hom, ← cancel_epi (α_ D.T D.T D.T).hom] at e
    simpa [onLast] using e
  have hl : onLast (β_ D.T D.T).hom ≫ onLast (β_ D.T D.T).inv = 𝟙 _ := by simp [onLast]
  have n' : onLast D.vertex ≫ (β_ D.T D.T).hom ▷ D.T = (β_ D.T D.T).hom ▷ D.T ≫
      onLast (β_ D.T D.T).hom ≫ D.vertex ▷ D.T ≫ onLast (β_ D.T D.T).inv := by
    rw [← reassoc_of% n, hl, Category.comp_id]
  have h : (β_ D.T D.T).hom ▷ D.T ≫ crossPair D.vertex b =
      crossPair b D.vertex ≫ D.T ◁ D.vertexBar := by
    rw [← cancel_mono (α_ D.T D.T D.T).inv]
    have e : (β_ D.T D.T).hom ▷ D.T ≫ onLast b ≫ D.vertex ▷ D.T =
        onLast D.vertex ≫ b ▷ D.T ≫ onLast D.vertexBar := by
      simp only [b]
      rw [comp_whiskerRight, Category.assoc, reassoc_of% n', pentagon_vertexBar, ← onLast_comp,
        Category.assoc]
    simpa [onLast, crossPair] using e
  have r := rotate_crossPair (X := D.T) (S := (D.Tᘁ : C)) h
  rw [aroundFlip, comp_whiskerRight_assoc, r,
    reassoc_of% braiding_crossPair (X := D.T) (transpose D.T (D.Tᘁ : C) D.vertex),
    ← MonoidalCategory.whiskerLeft_comp]

end FieldTheoryResults.Orbifold

end
