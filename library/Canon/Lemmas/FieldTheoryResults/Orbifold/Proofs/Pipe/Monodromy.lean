/-
The monodromy of an object of `C_A` and a pipe.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Intertwiner
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Transparent.PipeTrace

/-!
# The braidings with a pipe

Before projecting to the pipe, an object passes the strands in front and behind by the
intertwiners of the strands.  The passage in front absorbs the gluing of the outer strands along
the second sheet and the passage behind those along the first, so the monodromy is theirs.

## Main definitions

* `FieldTheoryResults.Orbifold.pipeBehind`: the passage behind the strands.

## Main results

* `FieldTheoryResults.Orbifold.whiskerLeft_monodromy_pipe`: the monodromy with a pipe.
* `FieldTheoryResults.Orbifold.whiskerLeft_glue_pipeFront`, `pipeBehind_glue`: the absorbed gluings.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  (X : D.CrossingObject) (S : C)

/-- The passage of `X` behind the strands inside the outer line of a pipe. -/
def innerBehind : innerPipe D S ⊗ X.X ⟶ X.X ⊗ innerPipe D S :=
  crossPair (crossPair (X.sigmaBar 0) (β_ S X.X).hom) (D.bendCrossing (X.sigma 0))

/-- The passage of `X` behind the strands of a pipe. -/
def pipeBehind : pipeStrands D S ⊗ X.X ⟶ X.X ⊗ pipeStrands D S :=
  crossPair (crossPair (X.sigmaBar 0) (innerBehind X S)) (D.bendCrossing (X.sigma 0))

/-- In front of a pipe the intertwiner is `pipeFront`. -/
theorem pipe_front :
    crossPair (X.sigma 1) (pipeCross D S 0) ≫ D.T ◁ (β_ X.X (pipeStrands D S)).hom =
      pipeFront X (dualFront X) S ▷ D.T ≫ crossPair (pipeCross D S 0) (X.sigma 1) :=
  intertwine_front_pair (intertwine_front_pair (line_front X)
    (crossPair_braiding_under (X.sigma 1))) (dualLine_front X)

/-- Behind a pipe the intertwiner is `pipeBehind`. -/
theorem pipe_back :
    crossPair (pipeCross D S 1) (X.sigma 0) ≫ D.T ◁ (β_ (pipeStrands D S) X.X).hom =
      pipeBehind X S ▷ D.T ≫ crossPair (X.sigma 0) (pipeCross D S 1) :=
  intertwine_back_pair (intertwine_back_pair (line_back X)
    (intertwine_back_pair (intertwine_back_pair (line_back X)
      (crossPair_braiding_over (X.sigma 0))) (dualLine_back X))) (dualLine_back X)

/-- In front, the contraction left of the strands is absorbed. -/
theorem contraction_pipeFront :
    contraction X.bimodule.actRight (pipeBimodule D S).actLeft ≫ pipeFront X (dualFront X) S =
      pipeFront X (dualFront X) S :=
  contraction_crossPairBar (contraction_crossPairBar (X.below_sigma 1))

/-- In front, the gluing along the second sheet is absorbed. -/
theorem whiskerLeft_glue_pipeFront :
    X.X ◁ pipeGlue D S 0 ≫ pipeFront X (dualFront X) S = pipeFront X (dualFront X) S := by
  simp only [pipeGlue, Matrix.cons_val_zero, glue, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]
  exact contraction_whiskerLeft_crossPairBar
    (crossPairBar_right_fst (X.isCrossing_sigma 1).right (actFirstRight_braiding _))
    (contraction_dualFront X)

/-- The bent crossing is linear on the right. -/
theorem bendCrossing_sigma_right :
    actSecondRight X.bimodule.actRight (D.Tᘁ : C) ≫ D.bendCrossing (X.sigma 0) =
      D.bendCrossing (X.sigma 0) ▷ D.A ≫
        actSecondRight (dualActLeft D.bimodule.actLeft) X.X := by
  refine (D.bendCrossing_right ?_).symm
  rw [← X.below_sigma 0]
  exact (contraction_isBalanced X.bimodule.actRight_mul D.bimodule.mul_actLeft).comp _

/-- Behind, the gluings along the first sheet are absorbed. -/
theorem pipeBehind_glue : pipeBehind X S ≫ X.X ◁ pipeGlue D S 1 = pipeBehind X S := by
  have hg := bendCrossing_sigma_contraction X 0 (slide_first X)
  have hi : innerBehind X S ≫ contraction X.bimodule.actRight (innerBimodule D S).actLeft =
      innerBehind X S :=
    crossPair_contraction (crossPair_contraction (X.sigmaBar_below 0))
  have hri : actSecondRight X.bimodule.actRight (innerPipe D S) ≫ innerBehind X S =
      innerBehind X S ▷ D.A ≫ actSecondRight (innerBimodule D S).actRight X.X :=
    crossPair_right (bendCrossing_sigma_right X)
  have h₁ : innerBehind X S ≫ X.X ◁ innerGlue D S = innerBehind X S := by
    simp only [innerGlue, glue, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact crossPair_whiskerLeft_contraction
      (crossPair_right_fst (X.isCrossingBar_sigmaBar 0).right (actSecondRight_braiding _)) hg
  have h₂ : crossPair (X.sigmaBar 0) (innerBehind X S) ≫
      X.X ◁ glue (D.sheetBimodule 0) (innerBimodule D S) (𝟙 D.T) (innerGlue D S) =
      crossPair (X.sigmaBar 0) (innerBehind X S) := by
    simp only [glue, id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_comp]
    rw [reassoc_of% crossPair_whiskerLeft_snd, h₁]
    exact crossPair_whiskerLeft_contraction (X.isCrossingBar_sigmaBar 0).right hi
  rw [pipeBehind]
  change crossPair _ _ ≫ X.X ◁
      (glue (D.sheetBimodule 0) (innerBimodule D S) (𝟙 D.T) (innerGlue D S) ▷ (D.Tᘁ : C) ≫
        (D.T ⊗ innerPipe D S) ◁ 𝟙 (D.Tᘁ : C) ≫
          contraction (pairBimodule (D.sheetBimodule 0) (innerBimodule D S)).actRight
            (dualBimodule D (D.sheetBimodule 0)).actLeft) = _
  simp only [MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_comp, Category.id_comp]
  rw [reassoc_of% crossPair_whiskerLeft_fst]
  erw [h₂]
  exact crossPair_whiskerLeft_contraction (crossPair_right hri) hg

variable {P : D.CrossingObject} {π : pipeStrands D S ⟶ P.X}
  (h : ∀ i, π ▷ D.T ≫ P.sigma i = pipeCross D S i ≫ D.T ◁ π)

include h

/-- The braiding with an object under the strands of a pipe, on the strands. -/
theorem whiskerLeft_bubbleBraiding_pipe :
    X.X ◁ π ≫ bubbleBraiding X P =
      (pipeFront X (dualFront X) S ≫ π ▷ X.X) ≫
        contraction P.bimodule.actRight X.bimodule.actLeft := by
  refine comp_bubbleBraiding_of_intertwine X P ?_
  have e₁ : (𝟙 X.X ⊗ₘ π) ▷ D.T ≫ crossPair (X.sigma 1) (P.sigma 0) =
      crossPair (X.sigma 1) (pipeCross D S 0) ≫ D.T ◁ (𝟙 X.X ⊗ₘ π) :=
    crossPair_natural (by simp) (h 0)
  have e₂ : (π ⊗ₘ 𝟙 X.X) ▷ D.T ≫ crossPair (P.sigma 0) (X.sigma 1) =
      crossPair (pipeCross D S 0) (X.sigma 1) ≫ D.T ◁ (π ⊗ₘ 𝟙 X.X) :=
    crossPair_natural (h 0) (by simp)
  simp only [id_tensorHom, tensorHom_id] at e₁ e₂
  rw [mixedPair, mixedPairSwap, reassoc_of% e₁, ← MonoidalCategory.whiskerLeft_comp,
    braiding_naturality_right, MonoidalCategory.whiskerLeft_comp, reassoc_of% pipe_front X S,
    comp_whiskerRight, Category.assoc, e₂]

/-- The braiding of an object under the strands of a pipe, on the strands. -/
theorem bubbleBraiding_pipe_whiskerRight :
    π ▷ X.X ≫ bubbleBraiding P X = (pipeBehind X S ≫ X.X ◁ π) ≫
        contraction X.bimodule.actRight P.bimodule.actLeft := by
  refine comp_bubbleBraiding_of_intertwine P X ?_
  have e₁ : (π ⊗ₘ 𝟙 X.X) ▷ D.T ≫ crossPair (P.sigma 1) (X.sigma 0) =
      crossPair (pipeCross D S 1) (X.sigma 0) ≫ D.T ◁ (π ⊗ₘ 𝟙 X.X) :=
    crossPair_natural (h 1) (by simp)
  have e₂ : (𝟙 X.X ⊗ₘ π) ▷ D.T ≫ crossPair (X.sigma 0) (P.sigma 1) =
      crossPair (X.sigma 0) (pipeCross D S 1) ≫ D.T ◁ (𝟙 X.X ⊗ₘ π) :=
    crossPair_natural (by simp) (h 1)
  simp only [id_tensorHom, tensorHom_id] at e₁ e₂
  rw [mixedPair, mixedPairSwap, reassoc_of% e₁, ← MonoidalCategory.whiskerLeft_comp,
    braiding_naturality_left, MonoidalCategory.whiskerLeft_comp, reassoc_of% pipe_back X S,
    comp_whiskerRight, Category.assoc, e₂]

/-- The monodromy with a pipe on its strands: in front and then behind. -/
theorem whiskerLeft_monodromy_pipe :
    X.X ◁ π ≫ bubbleBraiding X P ≫ bubbleBraiding P X =
      pipeFront X (dualFront X) S ≫ (pipeBehind X S ≫ X.X ◁ π) ≫
        contraction X.bimodule.actRight P.bimodule.actLeft := by
  rw [← Category.assoc, whiskerLeft_bubbleBraiding_pipe X S h, Category.assoc,
    contraction_bubbleBraiding, Category.assoc, bubbleBraiding_pipe_whiskerRight X S h]

omit h

variable [IsIdempotentComplete C]

/-- The projection to a pipe is a map of the crossings. -/
theorem pipeProj_sigma (i : Fin 2) : pipeProj D S ▷ D.T ≫ (pipeObject D S).sigma i =
    pipeCross D S i ≫ D.T ◁ pipeProj D S := by
  have h := partSlide_pipe D S
  have hp : pipeGlue D S 0 ≫ pipeGlue D S 1 ≫ pipeProj D S = pipeProj D S := by
    rw [← reassoc_of% pipeProj_incl D S, pipeIncl_proj, Category.comp_id]
  have h₀ : pipeGlue D S 0 ≫ pipeProj D S = pipeProj D S := by
    conv_lhs => rw [← hp, reassoc_of% h.fst.idem, hp]
  have h₁ : pipeGlue D S 1 ≫ pipeProj D S = pipeProj D S := by
    conv_lhs => rw [← hp, reassoc_of% h.idem_comm, reassoc_of% h.snd.idem,
      ← reassoc_of% h.idem_comm, hp]
  refine (congrArg (fun f => pipeProj D S ▷ D.T ≫ f) (pipeObject_sigma D S i)).trans ?_
  change (pipeProj D S ▷ D.T ≫ pipeIncl D S ▷ D.T ≫ pipeCross D S i ≫ D.T ◁ pipeProj D S :
    pipeStrands D S ⊗ D.T ⟶ D.T ⊗ pipeCarrier D S) = pipeCross D S i ≫ D.T ◁ pipeProj D S
  rw [← comp_whiskerRight_assoc, pipeProj_incl, comp_whiskerRight, Category.assoc]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [reassoc_of% h.commute_crossing.2, reassoc_of% h.fst.below,
      ← MonoidalCategory.whiskerLeft_comp, h₁]
  · rw [reassoc_of% h.snd.below, reassoc_of% h.commute_crossing.1,
      ← MonoidalCategory.whiskerLeft_comp, h₀]

end FieldTheoryResults.Orbifold

end
