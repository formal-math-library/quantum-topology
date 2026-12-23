/-
The algebra of a loop around a fragment.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Standard.Expressions

/-!
# The algebra of a loop around a fragment

The windows of a fragment without a loop compose to the field with the unit in the middle, and so
do those with a loop, when the algebra is special.

## Main results

* `DefectTQFT.FRS.baseFragment_eq`, `DefectTQFT.FRS.loopFragment_eq`: the compositions.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj
open DefectTQFT.FrobeniusNetwork
open RibbonDiagramB (obj)

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (A : C) [FrobeniusObj A] {U V : C}

omit [RightRigidCategory C] in
/-- **The algebra of the fragment without a loop.** -/
theorem baseFragment_eq (f : (U ⊗ A) ⊗ V ⟶ A) :
    (𝟙 _ : U ⊗ V ⟶ U ⊗ V) ⊗≫ U ◁ copairing A ▷ V ⊗≫
      U ◁ (A ◁ (A ◁ η[A] ⊗≫ pairing A)) ▷ V ⊗≫ ((α_ U A V).inv ≫ f) ⊗≫ 𝟙 A =
      bareField A f := by
  have hcap : copairing A ≫ A ◁ ((ρ_ A).inv ≫ A ◁ η[A] ≫ pairing A) ≫ (ρ_ A).hom = η[A] := by
    rw [copairing, pairing, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc, Category.assoc,
      ComonObj.comul_counit_assoc, Iso.inv_hom_id, Category.comp_id]
  calc _ = 𝟙 _ ⊗≫ U ◁ (copairing A ≫ A ◁ ((ρ_ A).inv ≫ A ◁ η[A] ≫ pairing A) ≫
        (ρ_ A).hom) ▷ V ⊗≫ ((α_ U A V).inv ≫ f) ⊗≫ 𝟙 A := by monoidal
    _ = _ := by
      rw [hcap, bareField]
      monoidal

omit [RightRigidCategory C] in
/-- The vertex with four legs. -/
theorem fan_three : (fan A 3 : 𝟙_ C ⟶ A ⊗ A ⊗ A ⊗ A) = copairing A ≫ A ◁ (Δ[A] ≫ A ◁ Δ[A]) := by
  show η[A] ≫ Δ[A] ≫ A ◁ (Δ[A] ≫ A ◁ (Δ[A] ≫ A ◁ 𝟙 A)) = _
  simp [copairing]

variable [BraidedCategory C]

/-- The vertex with four legs and three edges above the field multiply. -/
theorem loopJoin_eq (θ : 𝟭 C ≅ 𝟭 C) :
    (𝟙 _ : A ⊗ (A ⊗ A) ⟶ A ⊗ (A ⊗ A)) ⊗≫ A ◁ A ◁ (copairing A ≫ A ◁ (Δ[A] ≫ A ◁ Δ[A])) ▷ A ⊗≫
      A ◁ pairing A ▷ ((A ⊗ A ⊗ A) ⊗ A) ⊗≫ A ◁ A ◁ A ◁ pairing A ⊗≫ pairing A ▷ A ⊗≫ 𝟙 A =
      (α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A] := by
  have h := Standard.eval_join A θ
  simp only [Standard.join, RibbonDiagramB.eval_comp, RibbonDiagramB.eval_tensor,
    RibbonDiagramB.eval_id, RibbonDiagramB.eval_struct, Standard.project_map_whiskerLeft,
    Standard.project_map_whiskerRight, Functor.map_comp,
    RibbonDiagramB.project_map_associator_hom, RibbonDiagramB.project_map_associator_inv,
    RibbonDiagramB.project_map_leftUnitor_inv] at h
  replace h : (A ⊗ A) ◁ (λ_ A).inv ≫
      (𝟙 (A ⊗ A) ⊗ₘ fan A 3 ⊗ₘ 𝟙 A) ≫
        ((α_ A A ((A ⊗ A ⊗ A ⊗ A) ⊗ A)).hom ≫
            A ◁ A ◁ ((α_ A (A ⊗ A ⊗ A) A).hom ≫
              A ◁ ((α_ A (A ⊗ A) A).hom ≫ A ◁ (α_ A A A).hom)) ≫
            A ◁ ((α_ A A (A ⊗ A ⊗ A ⊗ A)).inv ≫ (α_ (A ⊗ A) A (A ⊗ A ⊗ A)).inv) ≫
            (α_ A ((A ⊗ A) ⊗ A) (A ⊗ A ⊗ A)).inv) ≫
          ((𝟙 A ⊗ₘ pairing A ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 A ⊗ₘ pairing A) ≫
            ((A ◁ (λ_ A).hom) ▷ (A ⊗ 𝟙_ C) ≫ (A ⊗ A) ◁ (ρ_ A).hom) ≫
              (pairing A ⊗ₘ 𝟙 A) ≫ (ρ_ (𝟙_ C ⊗ A)).inv =
      μ[A] ▷ A ≫ μ[A] ≫ (λ_ A).inv ≫ (ρ_ (𝟙_ C ⊗ A)).inv := h
  rw [fan_three] at h
  rw [← cancel_mono ((λ_ A).inv ≫ (ρ_ (𝟙_ C ⊗ A)).inv)]
  simp only [Category.assoc]
  rw [← h]
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

/-- **The algebra of the loop.** -/
theorem loopFragment_eq (θ : 𝟭 C ≅ 𝟭 C) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) (f : (U ⊗ A) ⊗ V ⟶ A)
    (hl : A ◁ f ≫ μ[A] =
      ((BimoduleStructure.self A).induce false true U V).actLeft ≫ f)
    (hr : f ▷ A ≫ μ[A] =
      ((BimoduleStructure.self A).induce false true U V).actRight ≫ f) :
    (𝟙 _ : U ⊗ V ⟶ U ⊗ V) ⊗≫ U ◁ copairing A ▷ V ⊗≫ ((β_ U A).hom ⊗ₘ (β_ A V).hom) ⊗≫
      A ◁ U ◁ copairing A ▷ (V ⊗ A) ⊗≫
      A ◁ U ◁ (A ◁ (A ◁ η[A] ⊗≫ pairing A)) ▷ (V ⊗ A) ⊗≫
      A ◁ ((α_ U A V).inv ≫ f) ▷ A ⊗≫ A ◁ A ◁ (copairing A ≫ A ◁ (Δ[A] ≫ A ◁ Δ[A])) ▷ A ⊗≫
      A ◁ pairing A ▷ ((A ⊗ A ⊗ A) ⊗ A) ⊗≫ A ◁ A ◁ A ◁ pairing A ⊗≫ pairing A ▷ A ⊗≫ 𝟙 A =
      bareField A f := by
  calc _ = (loopCross A U V ≫ (α_ A (U ⊗ V) A).hom) ⊗≫
        A ◁ ((𝟙 _ : U ⊗ V ⟶ U ⊗ V) ⊗≫ U ◁ copairing A ▷ V ⊗≫
          U ◁ (A ◁ (A ◁ η[A] ⊗≫ pairing A)) ▷ V ⊗≫ ((α_ U A V).inv ≫ f) ⊗≫ 𝟙 A) ▷ A ⊗≫
        ((𝟙 _ : A ⊗ (A ⊗ A) ⟶ A ⊗ (A ⊗ A)) ⊗≫ A ◁ A ◁ (copairing A ≫ A ◁ (Δ[A] ≫ A ◁ Δ[A])) ▷ A ⊗≫
          A ◁ pairing A ▷ ((A ⊗ A ⊗ A) ⊗ A) ⊗≫ A ◁ A ◁ A ◁ pairing A ⊗≫ pairing A ▷ A ⊗≫
            𝟙 A) := by
        rw [loopCross]
        monoidal
    _ = loopCross A U V ≫ (A ◁ bareField A f) ▷ A ≫ μ[A] ▷ A ≫ μ[A] := by
        rw [baseFragment_eq, loopJoin_eq A θ]
        monoidal
    _ = _ := loop_bareField A hμΔ f hl hr

end DefectTQFT.FRS

end
