/-
Symmetry of labels and of their algebras of bimodules over the pair.
-/
import Canon.DefectTQFT.Walls.LabelAlgebra
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Pivotal
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Rigid
import Canon.Lemmas.DefectTQFT.Walls.Labels.Objects
import Canon.Lemmas.DefectTQFT.Walls.Labels.SymmetryCriterion

/-!
# Δ-separable symmetric labels

* `DefectTQFT.Walls.formSymmetric_pair_iff`: a form of bimodules over a pair is symmetric exactly
  when the form underneath is.
* `DefectTQFT.Walls.isDeltaSeparableSymmetric_labelObj`: the algebra of bimodules of a Δ-separable
  symmetric label is Δ-separable symmetric.
* `DefectTQFT.Walls.isDeltaSeparableSymmetric_underlyingAlgebra`: so is the algebra under a
  Δ-separable symmetric algebra of bimodules.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory PivotalCategoryB
open TensorCat (FrobeniusAlgebraOver IsDeltaSeparableSymmetric)

attribute [local instance 2000] RightRigidCategory.rightDual

namespace DefectTQFT.Walls

open BimodulesOverPair

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] [RightRigidCategory E] [PivotalCategoryB E] {A B : E}
  [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A] [IsCommMonObj B]
  (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B) (sA : IsDeltaSeparableSymmetric A)
  (sB : IsDeltaSeparableSymmetric B)

include sA sB in
/-- A form of bimodules over a pair is symmetric exactly when the form underneath, followed by
the counits, is. -/
theorem formSymmetric_pair_iff (P : BimodulesOverPair hA hB)
    (b : P ⊗ P ⟶ 𝟙_ (BimodulesOverPair hA hB)) :
    (letI := pivotalCategory hA hB sA sB; FormSymmetric b) ↔
      FormSymmetric (proj hA hB (underlyingBimod hA hB P) (underlyingBimod hA hB P) ≫
        (b : tensor hA hB (underlyingBimod hA hB P) (underlyingBimod hA hB P) ⟶
          pairUnit A B).hom ≫ pairUnitCounit A B) := by
  let := pivotalCategory hA hB sA sB
  let X : Bimod (Mon.mk A) (Mon.mk B) := underlyingBimod hA hB P
  refine formSymmetric_iff_of_evaluations X (pairDual X) (Iso.refl _) (evalHom hA hB X)
    (evaluationPivotal P) ?_ ?_ b (formMapRight b) (formMapPivotal b)
    (formMapRight_evaluation b) (formMapPivotal_evaluation b)
  · rw [Iso.refl_hom, id_whiskerRight, Category.id_comp]
    exact proj_evalHom_counit hA hB X
  · change proj hA hB X (pairDual X) ≫ ((tensorMap hA hB (pivotalBimodIso sA sB X).hom
      (𝟙 (pairDual X))).hom ≫ (evalHom hA hB (pairDual X)).hom) ≫
        ((ComonObj.counit (X := A) ⊗ₘ ComonObj.counit (X := B)) ≫ (λ_ (𝟙_ E)).hom :
          (pairUnit A B).X ⟶ 𝟙_ E) = _
    rw [Category.assoc, proj_tensorMap_assoc, Bimod.id_hom', tensorHom_id, proj_evalHom_counit,
      Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rfl

include sA sB in
/-- The algebra of bimodules of a Δ-separable symmetric label is Δ-separable symmetric. -/
theorem isDeltaSeparableSymmetric_labelObj (F : FrobeniusAlgebraOver A B)
    (h : IsDeltaSeparableSymmetric F.obj) :
    letI := pivotalCategory hA hB sA sB
    letI := labelFrobeniusObj hA hB F
    IsDeltaSeparableSymmetric (labelObj hA hB F) := by
  let := pivotalCategory hA hB sA sB
  let := labelFrobeniusObj hA hB F
  refine ⟨labelComul_mul hA hB F h.comul_mul, (formSymmetric_pair_iff hA hB sA sB
    (labelObj hA hB F) (μ[labelObj hA hB F] ≫ ε[labelObj hA hB F])).2 ?_⟩
  exact (congrArg FormSymmetric (proj_labelForm (hA := hA) (hB := hB) F)).mpr h.symmetric

omit [RightRigidCategory E] [PivotalCategoryB E] in
/-- The algebra underneath a Δ-separable object is Δ-separable. -/
theorem underlyingAlgebra_comul_mul (Ψ : BimodulesOverPair hA hB) [FrobeniusObj Ψ]
    (h : Δ[Ψ] ≫ μ[Ψ] = 𝟙 Ψ) :
    Δ[(underlyingAlgebra hA hB Ψ).obj] ≫ μ[(underlyingAlgebra hA hB Ψ).obj] =
      𝟙 (underlyingAlgebra hA hB Ψ).obj := by
  let P := underlyingBimod hA hB Ψ
  change ((Δ[Ψ] : P ⟶ tensor hA hB P P).hom ≫ incl hA hB P P) ≫
    proj hA hB P P ≫ (μ[Ψ] : tensor hA hB P P ⟶ P).hom = 𝟙 P.X
  rw [Category.assoc, incl_proj_assoc]
  exact congrArg Bimod.Hom.hom h

include sA sB in
/-- The algebra over the pair under a Δ-separable symmetric algebra of bimodules is Δ-separable
symmetric. -/
theorem isDeltaSeparableSymmetric_underlyingAlgebra (Ψ : BimodulesOverPair hA hB)
    [FrobeniusObj Ψ]
    (h : letI := pivotalCategory hA hB sA sB; IsDeltaSeparableSymmetric Ψ) :
    IsDeltaSeparableSymmetric (underlyingAlgebra hA hB Ψ).obj := by
  let := pivotalCategory hA hB sA sB
  refine ⟨underlyingAlgebra_comul_mul hA hB Ψ h.comul_mul, ?_⟩
  have hs := (formSymmetric_pair_iff hA hB sA sB Ψ (μ[Ψ] ≫ ε[Ψ])).1 h.symmetric
  refine (congrArg FormSymmetric ?_).mp hs
  exact ((congrArg (proj hA hB _ _ ≫ ·) (Category.assoc _ _ _)).trans
    (Category.assoc _ _ _).symm)

end DefectTQFT.Walls
