/-
The flips of a slot, there and back.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.Segment

/-!
# The flips of a slot undone

The two flips of a slot compose to the contraction of its dual lines, which the inclusion of a
pipe absorbs.

## Main results

* `FieldTheoryResults.Orbifold.dualFlip_vertex_vertexBar`: the composite of the flips.
* `FieldTheoryResults.Orbifold.pipeIncl_contraction`: a pipe absorbs it.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory Pivotal DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

omit [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- Maps of the last two strands compose. -/
theorem onTail_comp (A I : C) {U₁ U₂ V₁ V₂ W₁ W₂ : C} (f : U₁ ⊗ U₂ ⟶ V₁ ⊗ V₂)
    (g : V₁ ⊗ V₂ ⟶ W₁ ⊗ W₂) : onTail A I f ≫ onTail A I g = onTail A I (f ≫ g) := by
  simp [onTail]

/-- The flips of a slot to and back are the contraction of the two dual lines. -/
theorem dualFlip_vertex_vertexBar :
    dualFlip D D.vertex ≫ dualFlip D D.vertexBar =
      contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ (D.actAt 0)) := by
  rw [dualFlip, dualFlip, ← rightMate_transpose', ← rightMate_transpose',
    ← CenterInduction.rightMate_comp, D.vertexBar_vertex]
  exact rightMate_contraction _ (dualActLeft_evaluation _) (by
    rw [← bendOutput_coRight D.isRibbon D.symmetric, bendOutput_evaluation])

variable [IsIdempotentComplete C]

/-- The inclusion of a pipe absorbs the contraction of its two dual lines. -/
theorem pipeIncl_contraction (S : C) :
    pipeIncl D S ≫ onTail D.T (D.T ⊗ S)
        (contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ (D.actAt 0))) =
      pipeIncl D S := by
  obtain ⟨-, i₁⟩ := (partSlide_pipe D S).incl_idem (pipeIncl_proj D S) (pipeProj_incl D S)
  let P := pairBimodule (D.sheetBimodule 0) (innerBimodule D S)
  let Q := dualBimodule D (D.sheetBimodule 0)
  have hC : contraction P.actRight Q.actLeft ≫ contraction P.actRight Q.actLeft =
      contraction P.actRight Q.actLeft :=
    contraction_comp D.comul_mul P.actRight_one P.actRight_mul
      (contraction_isBalanced P.actRight_mul Q.mul_actLeft)
  have e : pipeIncl D S ≫ contraction P.actRight Q.actLeft = pipeIncl D S := by
    conv_lhs => rw [← i₁]
    conv_rhs => rw [← i₁]
    simp only [pipeGlue, Matrix.cons_val_one, Matrix.cons_val_fin_one, glue, Category.assoc]
    exact congrArg (fun t => _ ≫ _ ≫ _ ≫ t) hC
  refine Eq.trans ?_ e
  simp only [P, Q, pairBimodule, innerBimodule, dualBimodule, passBimodule, sheetBimodule,
    contraction_actSecondRight, onTail, MonoidalCategory.whiskerLeft_comp]

end FieldTheoryResults.Orbifold

end
