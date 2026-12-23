/-
Contractions that slide through the weighted vertices.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Slides
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.CrossingInverse
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Nested

/-!
# Contractions beside a vertex

The weighted vertex is a linear crossing of `T`, seen as a bimodule through its second sheet, onto
the first sheet, and the weighted vertex back is one back.  A contraction with a third line
therefore slides through both.

## Main results

* `FieldTheoryResults.Orbifold.isCrossing_vertex`, `isCrossingBar_vertexBar`: the vertices as crossings.
* `FieldTheoryResults.Orbifold.vertex_actFirstRight`: the first sheet of the first incoming line.
* `FieldTheoryResults.Orbifold.whiskerRight_contraction_sheet`, `contraction_whiskerLeft_crossing`:
  contractions with a further line.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The vertex `α` is a linear crossing of the second sheet onto the first. -/
theorem isCrossing_alpha : D.IsCrossing (D.sheetBimodule 1) 0 D.alpha :=
  ⟨D.contraction_alpha, D.alpha_contraction, D.alpha_left, D.alpha_right_second,
    D.alpha_right_third⟩

/-- The weighted vertex is a linear crossing of the second sheet onto the first. -/
theorem isCrossing_vertex : D.IsCrossing (D.sheetBimodule 1) 0 D.vertex := by
  have h := (isCrossing_alpha D).weight D.isLineMap_leftWeight (D.isLineMap_sheetWeight 0)
  rwa [show D.vertex = D.T ◁ D.leftWeight.hom ≫ D.alpha ≫ (D.sheetWeight 0).hom ▷ D.T from by
    rw [SpecialOrbifoldDatum.vertex, reassoc_of% D.sheetWeight_comp 1 D.contraction_alpha]]

/-- The weighted vertex back is a linear crossing back from the first sheet to the second. -/
theorem isCrossingBar_vertexBar : D.IsCrossingBar (D.sheetBimodule 1) 0 D.vertexBar :=
  IsCrossingBar.of_inverse (isCrossing_vertex D) (contraction_vertexBar D)
    (vertexBar_contraction D) D.vertex_vertexBar D.vertexBar_vertex

/-- The first sheet of the first line below the weighted vertex goes to that of the second line
above it. -/
theorem vertex_actFirstRight :
    actFirstRight false (D.actAt 0) D.T ≫ D.vertex =
      D.vertex ▷ D.A ≫ actSecondRight (D.actAt 0) D.T := by
  have h : actFirstRight false (D.actAt 0) D.T ≫ D.alpha =
      D.alpha ▷ D.A ≫ actSecondRight (D.actAt 0) D.T := D.alpha_right_first
  simp only [SpecialOrbifoldDatum.vertex, comp_whiskerRight, Category.assoc]
  rw [actSecondRight_natural_fst, ← reassoc_of% h,
    reassoc_of% actFirstRight_natural_fst false (D.actAt_sheetWeight 1 0) D.T]

variable {D} {X M N : C} {P : BimoduleStructure D.A D.A X} {i : Fin 2}
  {t : X ⊗ D.T ⟶ D.T ⊗ X} {lN : D.A ⊗ N ⟶ N} {r : M ⊗ D.A ⟶ M}

/-- A contraction of the sheet crossed onto is one of the object above the crossing. -/
theorem whiskerRight_contraction_sheet (h : D.IsCrossing P i t) :
    (α_ X D.T N).hom ≫ X ◁ contraction (D.actAt i) lN ≫ (α_ X D.T N).inv ≫ t ▷ N ≫
        (α_ D.T X N).hom =
      t ▷ N ≫ (α_ D.T X N).hom ≫ D.T ◁ contraction P.actRight lN := by
  have e := contraction_natural (g := 𝟙 N) (l := lN) (l' := lN) h.right.symm (by simp)
  simp only [tensorHom_id, contraction_actSecondRight, Category.assoc] at e
  rw [← reassoc_of% e]
  simp

/-- A contraction of the other sheet passes the crossing. -/
theorem whiskerRight_contraction_rev (h : D.IsCrossing P i t) :
    t ▷ N ≫ contraction (actFirstRight (decide (i = 0)) (D.actAt i.rev) X) lN =
      (α_ X D.T N).hom ≫ X ◁ contraction (D.actAt i.rev) lN ≫ (α_ X D.T N).inv ≫ t ▷ N := by
  have e := contraction_natural (g := 𝟙 N) (l := lN) (l' := lN) h.rightOther.symm (by simp)
  simp only [tensorHom_id, contraction_actSecondRight, Category.assoc] at e
  exact e

/-- A contraction with the object below a crossing is one with the line above it. -/
theorem contraction_whiskerLeft_crossing (h : D.IsCrossing P i t) :
    contraction r P.actLeft ▷ D.T ≫ (α_ M X D.T).hom ≫ M ◁ t =
      (α_ M X D.T).hom ≫ M ◁ t ≫ (α_ M D.T X).inv ≫
        contraction r D.bimodule.actLeft ▷ X ≫ (α_ M D.T X).hom := by
  have hl : P.actLeft ▷ D.T ≫ t =
      (α_ D.A X D.T).hom ≫ D.A ◁ t ≫ actFirstLeft D.bimodule.actLeft X := by
    have e := h.left
    simp only [actFirstLeft, Category.assoc] at e ⊢
    rw [← e, Iso.hom_inv_id_assoc]
  rw [DefectTQFT.whiskerLeft_contraction r (l' := actFirstLeft D.bimodule.actLeft X) hl,
    contraction_actFirstLeft]

end FieldTheoryResults.Orbifold

end
