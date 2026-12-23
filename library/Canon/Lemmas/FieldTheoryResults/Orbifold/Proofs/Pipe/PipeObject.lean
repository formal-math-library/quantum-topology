/-
The pipe around an object of `C`.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.PipeSlides
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.PartSplit

/-!
# The pipe

Around an object `S` of `C` an outer and an inner line label are glued to their duals: the outer
one along both sheets, the inner one along its first sheet.  The lines cross the outer strands
onto both sheets and the inner strands onto the second sheet, and pass `S`.  The image is an
object of `C_A`.

## Main definitions

* `FieldTheoryResults.Orbifold.pipeCross`, `FieldTheoryResults.Orbifold.pipeCrossBar`: the crossings of the strands.
* `FieldTheoryResults.Orbifold.pipeObject`: the object, with `pipeIncl`, `pipeProj`.

## Main results

* `FieldTheoryResults.Orbifold.pipeObject_sigma`, `FieldTheoryResults.Orbifold.pipeObject_sigmaBar`: its crossings.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  (S : C)

/-- The strands inside the outer line of a pipe. -/
abbrev innerPipe : C := (D.T ⊗ S) ⊗ (D.Tᘁ : C)

/-- The strands of a pipe. -/
abbrev pipeStrands : C := (D.T ⊗ innerPipe D S) ⊗ (D.Tᘁ : C)

/-- The bimodule of the inner strands. -/
def innerBimodule : BimoduleStructure D.A D.A (innerPipe D S) :=
  pairBimodule (passBimodule false (D.sheetBimodule 0) S) (dualBimodule D (D.sheetBimodule 0))

/-- The gluing of the inner strands. -/
def innerGlue : innerPipe D S ⟶ innerPipe D S :=
  glue (passBimodule false (D.sheetBimodule 0) S) (dualBimodule D (D.sheetBimodule 0))
    (𝟙 D.T ▷ S) (𝟙 _)

/-- The crossing of the inner strands onto the second sheet. -/
def innerCross : innerPipe D S ⊗ D.T ⟶ D.T ⊗ innerPipe D S :=
  crossPair (crossPair D.vertexBar (β_ S D.T).hom) (transpose D.T (D.Tᘁ : C) D.vertex)

/-- The crossing back of the inner strands from the second sheet. -/
def innerCrossBar : D.T ⊗ innerPipe D S ⟶ innerPipe D S ⊗ D.T :=
  crossPairBar (crossPairBar D.vertex (β_ S D.T).inv)
    (dualStrandBar D (D.sheetBimodule 0) D.vertexBar)

/-- The inner strands are a part. -/
theorem isPartCrossing_inner :
    IsPartCrossing D (innerBimodule D S) 1 (innerGlue D S) (innerCross D S)
      (innerCrossBar D S) :=
  ((IsPartCrossing.of_inverse (isCrossing_line D 0) (isCrossingBar_line D 0) (line_comp_bar D 0)
    (line_bar_comp D 0)).pass S).pair
    (IsPartCrossing.of_inverse (isCrossing_dualLine D 0) (isCrossingBar_dualLine D 0)
      (dualLine_comp_bar D 0) (dualLine_bar_comp D 0))

/-- The bimodule of the strands of a pipe: the outer left and the dual outer left action. -/
def pipeBimodule : BimoduleStructure D.A D.A (pipeStrands D S) :=
  pairBimodule (passBimodule true (D.sheetBimodule 1) (innerPipe D S))
    (dualBimodule D (D.sheetBimodule 1))

/-- The two gluings of a pipe. -/
def pipeGlue : Fin 2 → (pipeStrands D S ⟶ pipeStrands D S) :=
  ![glue (passBimodule true (D.sheetBimodule 1) (innerPipe D S))
      (dualBimodule D (D.sheetBimodule 1)) (𝟙 D.T ▷ innerPipe D S) (𝟙 _),
    glue (pairBimodule (D.sheetBimodule 0) (innerBimodule D S))
      (dualBimodule D (D.sheetBimodule 0))
      (glue (D.sheetBimodule 0) (innerBimodule D S) (𝟙 D.T) (innerGlue D S)) (𝟙 _)]

/-- The crossings of the strands of a pipe. -/
def pipeCross : Fin 2 → (pipeStrands D S ⊗ D.T ⟶ D.T ⊗ pipeStrands D S) :=
  ![crossPair (crossPair D.vertex (β_ D.T (innerPipe D S)).inv)
      (transpose D.T (D.Tᘁ : C) D.vertexBar),
    crossPair (crossPair D.vertexBar (innerCross D S)) (transpose D.T (D.Tᘁ : C) D.vertex)]

/-- The crossings back of the strands of a pipe. -/
def pipeCrossBar : Fin 2 → (D.T ⊗ pipeStrands D S ⟶ pipeStrands D S ⊗ D.T) :=
  ![crossPairBar (crossPairBar D.vertexBar (β_ D.T (innerPipe D S)).hom)
      (dualStrandBar D (D.sheetBimodule 1) D.vertex),
    crossPairBar (crossPairBar D.vertex (innerCrossBar D S))
      (dualStrandBar D (D.sheetBimodule 0) D.vertexBar)]

/-- The strands slide between the sheets. -/
theorem pipe_slide_snd :
    dblCross (pipeCross D S 1) (pipeCross D S 0) ≫ D.vertex ▷ pipeStrands D S =
      pipeStrands D S ◁ D.vertex ≫ dblCross (pipeCross D S 0) (pipeCross D S 1) :=
  slide_pair (slide_pair (vertex_slide_snd D) (slide_cross_braiding (innerCross D S)))
    (dualLine_slide_snd D)

/-- The strands slide onto the first sheet. -/
theorem pipe_slide_fst :
    dblCross (pipeCross D S 0) (β_ D.T (pipeStrands D S)).inv ≫ D.vertex ▷ pipeStrands D S =
      pipeStrands D S ◁ D.vertex ≫ dblCross (pipeCross D S 0) (pipeCross D S 0) := by
  rw [← crossPair_braiding_inv, ← crossPair_braiding_inv D.T (innerPipe D S)]
  exact slide_pair (slide_pair (vertex_slide_fst D)
    (slide_cross true (X := innerPipe D S) D.vertex)) (dualLine_slide_fst D)

/-- The strands slide onto the second sheet. -/
theorem pipe_slide_third :
    dblCross (pipeCross D S 1) (pipeCross D S 1) ≫ D.vertex ▷ pipeStrands D S =
      pipeStrands D S ◁ D.vertex ≫
        dblCross (pipeCross D S 1) (β_ (pipeStrands D S) D.T).hom := by
  rw [← crossPair_braiding, ← crossPair_braiding D.T (innerPipe D S),
    ← crossPair_braiding (D.T ⊗ S) (D.Tᘁ : C), ← crossPair_braiding D.T S]
  exact slide_pair (slide_pair (vertex_slide_third D)
    (slide_pair (slide_pair (vertex_slide_third D) (slide_cross false (X := S) D.vertex))
      (dualLine_slide_third D))) (dualLine_slide_third D)

/-- The strands of a pipe are parts onto both sheets that slide past the vertices. -/
theorem partSlide_pipe : PartSlide D (pipeBimodule D S) (pipeGlue D S 0) (pipeCross D S 0)
    (pipeCrossBar D S 0) (pipeGlue D S 1) (pipeCross D S 1) (pipeCrossBar D S 1) where
  fst := ((IsPartCrossing.of_inverse (isCrossing_line D 1) (isCrossingBar_line D 1)
      (line_comp_bar D 1) (line_bar_comp D 1)).pass (innerPipe D S)).pair
    (IsPartCrossing.of_inverse (isCrossing_dualLine D 1) (isCrossingBar_dualLine D 1)
      (dualLine_comp_bar D 1) (dualLine_bar_comp D 1))
  snd := ((IsPartCrossing.of_inverse (isCrossing_line D 0) (isCrossingBar_line D 0)
      (line_comp_bar D 0) (line_bar_comp D 0)).pair (isPartCrossing_inner D S)).pair
    (IsPartCrossing.of_inverse (isCrossing_dualLine D 0) (isCrossingBar_dualLine D 0)
      (dualLine_comp_bar D 0) (dualLine_bar_comp D 0))
  slide := pipe_slide_snd D S

variable [IsIdempotentComplete C]

/-- The gluings of a pipe split. -/
theorem exists_pipe_splitting :
    ∃ (Z : C) (incl : Z ⟶ pipeStrands D S) (proj : pipeStrands D S ⟶ Z),
      incl ≫ proj = 𝟙 Z ∧ proj ≫ incl = pipeGlue D S 0 ≫ pipeGlue D S 1 := by
  have h := partSlide_pipe D S
  refine IsIdempotentComplete.idempotents_split _ _ ?_
  simp only [Category.assoc]
  rw [← reassoc_of% h.idem_comm, reassoc_of% h.fst.idem, h.snd.idem]

/-- The underlying object of a pipe. -/
def pipeCarrier : C := (exists_pipe_splitting D S).choose

/-- The inclusion of a pipe into its strands. -/
def pipeIncl : pipeCarrier D S ⟶ pipeStrands D S :=
  (exists_pipe_splitting D S).choose_spec.choose

/-- The projection of the strands onto a pipe. -/
def pipeProj : pipeStrands D S ⟶ pipeCarrier D S :=
  (exists_pipe_splitting D S).choose_spec.choose_spec.choose

/-- The inclusion is a section of the projection. -/
theorem pipeIncl_proj : pipeIncl D S ≫ pipeProj D S = 𝟙 _ :=
  (exists_pipe_splitting D S).choose_spec.choose_spec.choose_spec.1

/-- The projection followed by the inclusion is the product of the gluings. -/
theorem pipeProj_incl : pipeProj D S ≫ pipeIncl D S = pipeGlue D S 0 ≫ pipeGlue D S 1 :=
  (exists_pipe_splitting D S).choose_spec.choose_spec.choose_spec.2

/-- The bimodule of a pipe. -/
def pipeCarrierBimodule : BimoduleStructure D.A D.A (pipeCarrier D S) :=
  retractBimodule (pipeBimodule D S) (pipeIncl_proj D S)
    ((partSlide_pipe D S).product_left (pipeProj_incl D S))
    ((partSlide_pipe D S).product_right (pipeProj_incl D S))

/-- The weightless crossings of a pipe. -/
theorem isWeightlessCrossing_pipe :
    D.IsWeightlessCrossing (pipeCarrierBimodule D S)
      ![pipeIncl D S ▷ D.T ≫ pipeCross D S 0 ≫ D.T ◁ pipeProj D S,
        pipeIncl D S ▷ D.T ≫ pipeCross D S 1 ≫ D.T ◁ pipeProj D S]
      ![D.T ◁ pipeIncl D S ≫ pipeCrossBar D S 0 ≫ pipeProj D S ▷ D.T,
        D.T ◁ pipeIncl D S ≫ pipeCrossBar D S 1 ≫ pipeProj D S ▷ D.T] :=
  (partSlide_pipe D S).isWeightlessCrossing (pipeIncl_proj D S) (pipeProj_incl D S)
    (pipe_slide_fst D S) (pipe_slide_third D S)

/-- The pipe around `S` as an object of `C_A`. -/
def pipeObject : D.CrossingObject :=
  weightlessObject (isWeightlessCrossing_pipe D S)

/-- The crossings of a pipe. -/
theorem pipeObject_sigma (i : Fin 2) : (pipeObject D S).sigma i =
    pipeIncl D S ▷ D.T ≫ pipeCross D S i ≫ D.T ◁ pipeProj D S := by
  refine ((isWeightlessCrossing_pipe D S).weighted_tau i).trans ?_
  fin_cases i <;> rfl

/-- The crossings back of a pipe. -/
theorem pipeObject_sigmaBar (i : Fin 2) : (pipeObject D S).sigmaBar i =
    D.T ◁ pipeIncl D S ≫ pipeCrossBar D S i ≫ pipeProj D S ▷ D.T := by
  have h := isWeightlessCrossing_pipe D S
  change (D.sheetWeight i).hom ▷ pipeCarrier D S ≫ h.tauBar i ≫
    pipeCarrier D S ◁ D.leftWeight.hom = _
  simp only [IsWeightlessCrossing.tauBar, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id,
    ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  fin_cases i <;> rfl

end FieldTheoryResults.Orbifold

end
