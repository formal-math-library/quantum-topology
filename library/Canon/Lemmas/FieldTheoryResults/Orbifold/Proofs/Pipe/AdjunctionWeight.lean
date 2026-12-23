/-
The endomorphism of the weight on a pipe.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Adjunction
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.KirbyColour

/-!
# The weight on a pipe

The endomorphism of a pipe that corresponds to the weight `ω²` puts the square of `ψ` on the
second sheet of the inner line and of its dual.

## Main definitions

* `FieldTheoryResults.Orbifold.pipeWeight`: the map of the strands.

## Main results

* `FieldTheoryResults.Orbifold.weightEndo_pipe_incl`: the endomorphism on the strands.
* `FieldTheoryResults.Orbifold.weightEndo_pipe`: the endomorphism.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {X : D.CrossingObject} {M : C}

variable (D) in
/-- The square of `ψ` on the second sheet of the inner line of a pipe and of its dual. -/
def pipeWeight (S : C) : pipeStrands D S ⟶ pipeStrands D S :=
  (D.T ◁ ((D.weightAt 1 ▷ S) ▷ (D.Tᘁ : C) ≫ (D.T ⊗ S) ◁ (D.weightAt 1)ᘁ)) ▷ (D.Tᘁ : C)

/-- The weight of an object below a lifted map is the weight of the sheet on both lines. -/
theorem stageLift_weightSq (i : Fin 2) (p : X.X ⟶ M) :
    stageLift i (X.weightSq ≫ p) =
      stageLift i p ≫ (D.weightAt i ▷ M) ▷ (D.Tᘁ : C) ≫ (D.T ⊗ M) ◁ (D.weightAt i)ᘁ := by
  have hs := X.isCrossing_sigma i
  have hb : D.T ◁ actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ≫ X.above i =
      D.weightAt i ▷ X.X ≫ X.above i := by
    rw [weightAt_eq]
    exact ((contraction_isBalanced (D.actAt_mul i) X.bimodule.mul_actLeft).actRightBy_eq _).symm
  have hl : X.sigma i ≫ D.T ◁ actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) =
      X.sigma i ≫ D.weightAt i ▷ X.X := by
    have a : ∀ {f : D.T ⊗ X.X ⟶ D.T ⊗ X.X}, X.above i ≫ f = f ≫ X.above i →
        X.sigma i ≫ f = X.sigma i ≫ f ≫ X.above i := fun {f} hf => by
      rw [← hf, X.sigma_above_assoc]
    have hg := D.isCentralEnd_psi.comp D.isCentralEnd_psi
    rw [a (whiskerLeft_contraction_comm i
        (whiskerLeft_actLeftBy X.bimodule.mul_actLeft hg.mul_left hg.mul_right)).symm, hb,
      ← a (whiskerRight_comp_contraction D ?_).symm]
    rw [weightAt_eq_sheetWeight, comp_whiskerRight, Category.assoc, D.actAt_sheetWeight,
      reassoc_of% D.actAt_sheetWeight]
  have hr : X.sigma i ≫ D.T ◁ actRightBy X.bimodule.actRight (D.psi.hom ≫ D.psi.hom) =
      X.X ◁ D.weightAt i ≫ X.sigma i := by
    rw [weightAt_eq, hs.whiskerLeft_actRightBy]
  have hw : X.sigma i ≫ D.T ◁ (X.weightSq ≫ p) =
      X.X ◁ D.weightAt i ≫ (X.sigma i ≫ D.T ◁ p) ≫ D.weightAt i ▷ M := by
    have c : actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ≫
        actRightBy X.bimodule.actRight (D.psi.hom ≫ D.psi.hom) =
        actRightBy X.bimodule.actRight (D.psi.hom ≫ D.psi.hom) ≫
          actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) :=
      actLeftBy_naturality (actRightBy_actLeft X.bimodule.actLeft_actRight _) _
    rw [weightSq, c]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% hr, reassoc_of% hl, whisker_exchange]
  have hn : ∀ b : X.X ⊗ D.T ⟶ D.T ⊗ M,
      tensorRightHomEquiv X.X D.T (D.Tᘁ : C) (D.T ⊗ M) (X.X ◁ D.weightAt i ≫ b) =
        tensorRightHomEquiv X.X D.T (D.Tᘁ : C) (D.T ⊗ M) b ≫
          (D.T ⊗ M) ◁ (D.weightAt i)ᘁ := by
    intro b
    change (ρ_ X.X).inv ≫ X.X ◁ η_ D.T (D.Tᘁ : C) ≫ (α_ X.X D.T (D.Tᘁ : C)).inv ≫
        (X.X ◁ D.weightAt i ≫ b) ▷ (D.Tᘁ : C) =
      ((ρ_ X.X).inv ≫ X.X ◁ η_ D.T (D.Tᘁ : C) ≫ (α_ X.X D.T (D.Tᘁ : C)).inv ≫
        b ▷ (D.Tᘁ : C)) ≫ (D.T ⊗ M) ◁ (D.weightAt i)ᘁ
    have e := coevaluation_comp_rightAdjointMate (D.weightAt i)
    simp only [Category.assoc, comp_whiskerRight]
    rw [← whisker_exchange, ← associator_inv_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← e, MonoidalCategory.whiskerLeft_comp_assoc,
      associator_inv_naturality_right_assoc]
  rw [stageLift, hw, hn, tensorRightHomEquiv_naturality, stageLift, Category.assoc]

variable [IsIdempotentComplete C] {S : C}

/-- **The endomorphism of the weight on the strands of a pipe.** -/
theorem weightEndo_pipe_incl (S : C) :
    (weightEndo (pipeHomEquiv D S)).1 ≫ pipeIncl D S = pipeIncl D S ≫ pipeWeight D S := by
  let P := pipeObject D S
  have h1 : stageLift 0 (stageLift 1 (pipeHomEquiv D S P (𝟙 P))) = pipeIncl D S := by
    change stageLift 0 (stageLift 1 (stageExtract 1 (stageExtract 0 ((𝟙 P : P ⟶ P).1 ≫
      pipeIncl D S)))) = _
    rw [stageLift_extract_pipe (𝟙 P)]
    exact Category.id_comp _
  change (pipeLift (P.weightSq ≫ pipeHomEquiv D S P (𝟙 P))).1 ≫ pipeIncl D S = _
  rw [pipeLift_incl, stageLift_weightSq]
  conv_rhs => rw [← h1]
  simp only [stageLift, pipeWeight]
  rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, tensorRightHomEquiv_naturality]
  rfl

/-- The endomorphism of the weight on a pipe. -/
theorem weightEndo_pipe (S : C) :
    (weightEndo (pipeHomEquiv D S)).1 = pipeIncl D S ≫ pipeWeight D S ≫ pipeProj D S := by
  exact ((Category.comp_id _).symm.trans
    (congrArg ((weightEndo (pipeHomEquiv D S)).1 ≫ ·) (pipeIncl_proj D S).symm)).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pipeProj D S) (weightEndo_pipe_incl S)).trans (Category.assoc _ _ _)))

end FieldTheoryResults.Orbifold

end
