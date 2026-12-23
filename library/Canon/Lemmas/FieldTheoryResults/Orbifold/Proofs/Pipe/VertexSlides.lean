/-
The weighted vertices as crossings of the line label past each other.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Pentagon
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Slides
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleCrossing
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BackSlide

/-!
# The line label slides past the vertex

The weighted vertices `ᾱ` and `α` are crossings of `T` onto the second and the first sheet.
By the pentagon they slide past the vertex, forwards and backwards, where the braiding takes
the place of a crossing for the strand that stays on its sheet.

## Main results

* `FieldTheoryResults.Orbifold.vertex_slide_fst`, `vertex_slide_snd`, `vertex_slide_third`: the slides.
* `FieldTheoryResults.Orbifold.vertex_slideBar_fst`, `vertex_slideBar_snd`, `vertex_slideBar_third`: the
  slides of the crossings back.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An endomorphism of two of three lines acting on the last two. -/
def onLast {T : C} (f : T ⊗ T ⟶ T ⊗ T) : (T ⊗ T) ⊗ T ⟶ (T ⊗ T) ⊗ T :=
  (α_ T T T).hom ≫ T ◁ f ≫ (α_ T T T).inv

/-- Endomorphisms of the last two lines compose. -/
@[reassoc]
theorem onLast_comp {T : C} (f g : T ⊗ T ⟶ T ⊗ T) : onLast f ≫ onLast g = onLast (f ≫ g) := by
  simp [onLast]

variable [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ)

/-- A left linear map of the last two lines commutes with a contraction of the first two. -/
theorem onLast_contraction {f : D.T ⊗ D.T ⟶ D.T ⊗ D.T}
    (hf : actFirstLeft D.bimodule.actLeft D.T ≫ f =
      D.A ◁ f ≫ actFirstLeft D.bimodule.actLeft D.T) (j : Fin 2) :
    contraction (D.actAt j) D.bimodule.actLeft ▷ D.T ≫ onLast f =
      onLast f ≫ contraction (D.actAt j) D.bimodule.actLeft ▷ D.T := by
  have e := contraction_natural (f := 𝟙 D.T) (r := D.actAt j) (r' := D.actAt j) (by simp) hf.symm
  simp only [id_tensorHom, contraction_actFirstLeft, Category.assoc] at e
  simp only [onLast, Category.assoc]
  rw [← cancel_epi (α_ D.T D.T D.T).inv, ← cancel_mono (α_ D.T D.T D.T).hom]
  simpa using e.symm

/-- The region between the second and third lines moves along the vertex to the second sheet. -/
theorem vertex_contraction_second :
    D.vertex ▷ D.T ≫ onLast (contraction (D.actAt 1) D.bimodule.actLeft) =
      onLast (contraction (D.actAt 0) D.bimodule.actLeft) ≫ D.vertex ▷ D.T := by
  have e := contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft)
    (l' := D.bimodule.actLeft) D.vertex_right_second (by simp)
  simpa [onLast, contraction_actSecondRight] using e

/-- The region on the first sheet of the first line moves along a crossing to the second line. -/
theorem vertex_contraction_first :
    D.vertex ▷ D.T ≫ onLast (contraction (D.actAt 0) D.bimodule.actLeft) =
      onLast (β_ D.T D.T).hom ≫ contraction (D.actAt 0) D.bimodule.actLeft ▷ D.T ≫
        onLast (β_ D.T D.T).inv ≫ D.vertex ▷ D.T := by
  have e := contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft)
    (l' := D.bimodule.actLeft) D.vertex_right_first (by simp)
  simp only [tensorHom_id, contraction_actSecondRight, contraction_actFirstRight,
    crossLeftwards, Category.assoc] at e
  simpa [onLast] using e

/-- The region on the second sheet of the first line comes from the second line. -/
theorem vertex_contraction_third :
    D.vertex ▷ D.T ≫ onLast (β_ D.T D.T).inv ≫
        contraction (D.actAt 1) D.bimodule.actLeft ▷ D.T =
      onLast (contraction (D.actAt 1) D.bimodule.actLeft) ≫ D.vertex ▷ D.T ≫
        onLast (β_ D.T D.T).inv := by
  have e := contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft)
    (l' := D.bimodule.actLeft) D.vertex_right_third (by simp)
  simp only [tensorHom_id, contraction_actSecondRight, contraction_actFirstRight,
    crossLeftwards, Category.assoc] at e
  have h : onLast (β_ D.T D.T).hom ≫ onLast (β_ D.T D.T).inv = 𝟙 _ := by
    simp [onLast]
  have e' : D.vertex ▷ D.T ≫ onLast (β_ D.T D.T).inv ≫
      contraction (D.actAt 1) D.bimodule.actLeft ▷ D.T ≫ onLast (β_ D.T D.T).hom =
      onLast (contraction (D.actAt 1) D.bimodule.actLeft) ≫ D.vertex ▷ D.T := by
    simpa [onLast] using e
  rw [← reassoc_of% e', h, Category.comp_id]

/-- The pentagon on three lines. -/
theorem vertex_pentagon_onLast :
    D.vertex ▷ D.T ≫ onLast (β_ D.T D.T).inv ≫ D.vertex ▷ D.T =
      onLast D.vertex ≫ D.vertex ▷ D.T ≫ onLast D.vertex := by
  simpa [onLast] using vertex_pentagon D

/-- The pentagon with the first vertex of the longer side undone. -/
theorem vertexBar_pentagon :
    onLast D.vertexBar ≫ D.vertex ▷ D.T ≫ onLast (β_ D.T D.T).inv ≫ D.vertex ▷ D.T =
      D.vertex ▷ D.T ≫ onLast D.vertex := by
  rw [vertex_pentagon_onLast, onLast_comp_assoc, D.vertexBar_vertex,
    ← reassoc_of% vertex_contraction_second D, onLast_comp, D.contraction_vertex]

/-- The pentagon with the last vertex of the longer side undone. -/
theorem pentagon_vertexBar :
    D.vertex ▷ D.T ≫ onLast (β_ D.T D.T).inv ≫ D.vertex ▷ D.T ≫ onLast D.vertexBar =
      onLast D.vertex ≫ D.vertex ▷ D.T := by
  rw [reassoc_of% vertex_pentagon_onLast D, onLast_comp, D.vertex_vertexBar,
    vertex_contraction_second, onLast_comp_assoc, D.vertex_contraction]

/-- Two lines cross back from different sheets past a vertex. -/
theorem vertex_mixed :
    onLast D.vertexBar ≫ D.vertex ▷ D.T ≫ onLast (β_ D.T D.T).inv =
      D.vertex ▷ D.T ≫ onLast D.vertex ≫ D.vertexBar ▷ D.T := by
  rw [← reassoc_of% vertexBar_pentagon D, ← comp_whiskerRight, D.vertex_vertexBar,
    vertex_contraction_third, onLast_comp_assoc, D.vertexBar_contraction]

/-- Two lines cross onto different sheets past a vertex. -/
theorem vertexBar_mixed :
    D.vertexBar ▷ D.T ≫ onLast D.vertex ≫ D.vertex ▷ D.T =
      onLast (β_ D.T D.T).inv ≫ D.vertex ▷ D.T ≫ onLast D.vertexBar := by
  rw [← pentagon_vertexBar D, ← comp_whiskerRight_assoc, D.vertexBar_vertex]
  have h : onLast (β_ D.T D.T).inv ≫ onLast (β_ D.T D.T).hom = 𝟙 _ := by
    simp [onLast]
  have e : D.vertex ▷ D.T ≫ onLast D.vertexBar = D.vertex ▷ D.T ≫
      onLast (contraction (D.actAt 0) D.bimodule.actLeft) ≫ onLast D.vertexBar := by
    rw [onLast_comp, contraction_vertexBar]
  conv_rhs => rw [e, reassoc_of% vertex_contraction_first D, reassoc_of% h]

/-- Two vertices back undo a vertex and leave a crossing. -/
theorem vertexBar_pair_first :
    D.vertex ▷ D.T ≫ onLast D.vertexBar ≫ D.vertexBar ▷ D.T =
      onLast (β_ D.T D.T).hom ≫ D.vertexBar ▷ D.T ≫ onLast D.vertex := by
  have h : onLast (β_ D.T D.T).hom ≫ onLast (β_ D.T D.T).inv = 𝟙 _ := by
    simp [onLast]
  have e : D.vertexBar ▷ D.T ≫ onLast D.vertex ≫
      contraction (D.actAt 1) D.bimodule.actLeft ▷ D.T = D.vertexBar ▷ D.T ≫ onLast D.vertex := by
    rw [← onLast_contraction D (vertex_left (D := D)), ← comp_whiskerRight_assoc,
      vertexBar_contraction]
  rw [← e, ← D.vertex_vertexBar, comp_whiskerRight, reassoc_of% vertexBar_mixed D,
    reassoc_of% h]

/-- Two vertices back undo a vertex before a crossing. -/
theorem vertexBar_pair_last :
    D.vertexBar ▷ D.T ≫ onLast D.vertexBar ≫ D.vertex ▷ D.T =
      onLast D.vertex ≫ D.vertexBar ▷ D.T ≫ onLast (β_ D.T D.T).hom := by
  have h : onLast (β_ D.T D.T).inv ≫ onLast (β_ D.T D.T).hom = 𝟙 _ := by
    simp [onLast]
  have e : contraction (D.actAt 0) D.bimodule.actLeft ▷ D.T ≫ onLast D.vertex ≫
      D.vertexBar ▷ D.T = onLast D.vertex ≫ D.vertexBar ▷ D.T := by
    rw [reassoc_of% onLast_contraction D (vertex_left (D := D)), ← comp_whiskerRight,
      contraction_vertexBar]
  rw [← reassoc_of% e, ← D.vertexBar_vertex, comp_whiskerRight_assoc,
    ← reassoc_of% vertex_mixed D, h, Category.comp_id]

/-- The line label slides onto the first sheet. -/
theorem vertex_slide_fst :
    dblCross D.vertex (β_ D.T D.T).inv ≫ D.vertex ▷ D.T =
      D.T ◁ D.vertex ≫ dblCross D.vertex D.vertex := by
  rw [← cancel_epi (α_ D.T D.T D.T).hom]
  simpa [onLast, dblCross] using vertex_pentagon_onLast D

/-- The line label slides between the two sheets, where the lines only cross each other. -/
theorem vertex_slide_snd :
    dblCross D.vertexBar D.vertex ≫ D.vertex ▷ D.T =
      D.T ◁ (β_ D.T D.T).inv ≫ dblCross D.vertex D.vertexBar := by
  rw [← cancel_epi (α_ D.T D.T D.T).hom]
  simpa [onLast, dblCross] using vertexBar_mixed D

/-- The line label slides onto the second sheet. -/
theorem vertex_slide_third :
    dblCross D.vertexBar D.vertexBar ≫ D.vertex ▷ D.T =
      D.T ◁ D.vertex ≫ dblCross D.vertexBar (β_ D.T D.T).hom := by
  rw [← cancel_epi (α_ D.T D.T D.T).hom]
  simpa [onLast, dblCross] using vertexBar_pair_last D

/-- The line label crossing back slides past the vertex, over the line beside it. -/
theorem vertex_slideBar_fst :
    D.vertex ▷ D.T ≫ crossPair D.vertexBar D.vertexBar =
      crossPair D.vertexBar (β_ D.T D.T).hom ≫ D.T ◁ D.vertex := by
  rw [← cancel_mono (α_ D.T D.T D.T).inv]
  simpa [onLast, crossPair] using vertexBar_pair_first D

/-- The line label crossing back slides between the sheets. -/
theorem vertex_slideBar_snd :
    D.vertex ▷ D.T ≫ crossPair D.vertexBar D.vertex =
      crossPair D.vertex D.vertexBar ≫ D.T ◁ (β_ D.T D.T).inv := by
  rw [← cancel_mono (α_ D.T D.T D.T).inv]
  simpa [onLast, crossPair] using (vertex_mixed D).symm

/-- The line label crossing back slides past the vertex, under the line beside it. -/
theorem vertex_slideBar_third :
    D.vertex ▷ D.T ≫ crossPair D.vertex (β_ D.T D.T).inv =
      crossPair D.vertex D.vertex ≫ D.T ◁ D.vertex := by
  rw [← cancel_mono (α_ D.T D.T D.T).inv]
  simpa [onLast, crossPair] using vertex_pentagon_onLast D

end FieldTheoryResults.Orbifold

end
