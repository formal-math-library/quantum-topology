/-
Indecomposable multifusion categories: linear summands and central idempotents.
-/
import Canon.Lemmas.DefectTQFT.Walls.IndecomposableCriterion
import Canon.Lemmas.TensorCat.Column.CentralSummand
import Canon.Lemmas.TensorCat.ComponentFusion

/-!
# The summands of an indecomposable multifusion category

`TensorCat.IsIndecomposableMultifusion k C` asks that `C` be no product of two monoidal categories
that are both not zero. Kong–Zheng ask this for multitensor categories over `k` only, so with
linear structures on the two summands. The two conditions agree, and both say that the unit object
has no central idempotent besides zero and the identity.

* `Checks.IndecomposableMultifusion.isIndecomposableMultifusion_iff_central`: central idempotents;
* `Checks.IndecomposableMultifusion.isIndecomposableMultifusion_iff`: multitensor summands and
  linear equivalences.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory
open TensorCat TensorCat.ComponentCenter TensorCat.CentralSummand

noncomputable section

namespace Checks.IndecomposableMultifusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A central idempotent of the unit object of a multifusion category splits it into two
multifusion categories, by a monoidal equivalence with linear components; the first summand is
zero only for the idempotent zero, the second only for the identity. -/
theorem exists_summands [IsMultifusion k C] (f : 𝟙_ C ⟶ 𝟙_ C) (hf : f ≫ f = f)
    (hc : ∀ X : C, (λ_ X).inv ≫ f ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ f ≫ (ρ_ X).hom) :
    ∃ (C₁ C₂ : Type u) (_ : Category.{v} C₁) (_ : Category.{v} C₂) (_ : Preadditive C₁)
      (_ : Preadditive C₂) (_ : Linear k C₁) (_ : Linear k C₂) (_ : MonoidalCategory C₁)
      (_ : MonoidalCategory C₂) (F : C ⥤ C₁ × C₂) (_ : F.Monoidal),
      IsMultifusion k C₁ ∧ IsMultifusion k C₂ ∧ F.IsEquivalence ∧
        (F ⋙ CategoryTheory.Prod.fst C₁ C₂).Linear k ∧
        (F ⋙ CategoryTheory.Prod.snd C₁ C₂).Linear k ∧
        ((∀ X : C₁, IsZero X) → f = 0) ∧ ((∀ X : C₂, IsZero X) → f = 𝟙 _) := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  have hml : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have hg : (𝟙 (𝟙_ C) - f) ≫ (𝟙 (𝟙_ C) - f) = 𝟙 (𝟙_ C) - f := by
    simp [Preadditive.sub_comp, Preadditive.comp_sub, hf]
  obtain ⟨U, R, hR₁⟩ : ∃ (U : C) (R : Retract U (𝟙_ C)), R.r ≫ R.i = f := by
    obtain ⟨U, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split (𝟙_ C) f hf
    exact ⟨U, ⟨i, r, hir⟩, hri⟩
  obtain ⟨V, S, hS₁⟩ : ∃ (V : C) (S : Retract V (𝟙_ C)), S.r ≫ S.i = 𝟙 (𝟙_ C) - f := by
    obtain ⟨V, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split (𝟙_ C) _ hg
    exact ⟨V, ⟨i, r, hir⟩, hri⟩
  have hR : IsCentral R := fun X => by rw [act, hR₁, hc]
  have hS : IsCentral S := fun X => by
    rw [act, hS₁]
    have h₁ : X ◁ (𝟙 (𝟙_ C) - f) = X ◁ 𝟙 (𝟙_ C) - X ◁ f := (tensorLeft X).map_sub
    have h₂ : (𝟙 (𝟙_ C) - f) ▷ X = 𝟙 (𝟙_ C) ▷ X - f ▷ X := (tensorRight X).map_sub
    rw [h₁, h₂]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub]
    exact congrArg₂ (· - ·) (by simp) (hc X).symm
  have hsum : R.r ≫ R.i + S.r ≫ S.i = 𝟙 (𝟙_ C) := by
    rw [hR₁, hS₁]
    abel
  have h0 : R.i ≫ S.r = 0 := by
    rw [← cancel_mono S.i, Category.assoc, hS₁, ← hR₁, Preadditive.comp_sub, R.retract_assoc,
      Category.comp_id, sub_self, zero_comp]
  have h0' : S.i ≫ R.r = 0 := by
    rw [← cancel_mono R.i, Category.assoc, hR₁, ← sub_sub_cancel (𝟙 (𝟙_ C)) f, ← hS₁,
      Preadditive.comp_sub, S.retract_assoc, Category.comp_id, sub_self, zero_comp]
  refine ⟨(componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory,
    (componentSubcategory (S.r ≫ S.i) (S.r ≫ S.i)).FullSubcategory,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, (project hR).prod' (project hS), inferInstance,
    isMultifusion_component k R, isMultifusion_component k S,
    isEquivalence_prod hR hS hsum h0 h0', ⟨fun g c => ?_⟩, ⟨fun g c => ?_⟩, fun h => ?_,
    fun h => ?_⟩
  · exact ObjectProperty.hom_ext _ (MonoidalLinear.smul_whiskerRight c g U)
  · exact ObjectProperty.hom_ext _ (MonoidalLinear.smul_whiskerRight c g V)
  · have hU : 𝟙 U = 0 :=
      congrArg InducedCategory.Hom.hom ((h ⟨U, componentSubcategory_retract R⟩).eq_of_src (𝟙 _) 0)
    rw [← hR₁, ← Category.id_comp R.i, hU, zero_comp, comp_zero]
  · have hV : 𝟙 V = 0 :=
      congrArg InducedCategory.Hom.hom ((h ⟨V, componentSubcategory_retract S⟩).eq_of_src (𝟙 _) 0)
    rw [← sub_eq_zero, ← neg_sub, ← hS₁, ← Category.id_comp S.i, hV, zero_comp, comp_zero, neg_zero]

/-- The identity of the unit object of a category that is not zero is not zero. -/
theorem id_unit_ne_zero [MonoidalPreadditive C] (h : ∃ X : C, ¬ IsZero X) : 𝟙 (𝟙_ C) ≠ 0 := by
  obtain ⟨X, hX⟩ := h
  refine fun h₁ => hX ((IsZero.iff_id_eq_zero X).2 ?_)
  rw [← cancel_epi (λ_ X).hom, Category.comp_id, comp_zero, ← Category.id_comp (λ_ X).hom,
    ← id_whiskerRight, h₁, MonoidalPreadditive.zero_whiskerRight, zero_comp]

/-- A multifusion category is indecomposable when the identity of the unit object is not zero and
its central idempotents are zero and the identity. -/
theorem isIndecomposableMultifusion_iff_central :
    IsIndecomposableMultifusion k C ↔ IsMultifusion k C ∧ 𝟙 (𝟙_ C) ≠ 0 ∧
      ∀ f : 𝟙_ C ⟶ 𝟙_ C, f ≫ f = f →
        (∀ X : C, (λ_ X).inv ≫ f ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ f ≫ (ρ_ X).hom) →
        f = 0 ∨ f = 𝟙 _ := by
  refine ⟨fun h => ?_, fun h => DefectTQFT.Walls.isIndecomposableMultifusion_of_central k h.1
    h.2.1 h.2.2⟩
  have := h.1
  have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  refine ⟨h.1, id_unit_ne_zero h.2.1, fun f hf hc => ?_⟩
  obtain ⟨C₁, C₂, _, _, _, _, _, _, _, _, F, _, -, -, hF, -, -, h₁, h₂⟩ := exists_summands k f hf hc
  exact (h.2.2 C₁ C₂ F hF).imp h₁ h₂

/-- The form of the source: a multifusion category is indecomposable when it is neither zero nor
the direct sum, by a linear monoidal equivalence, of two finite multitensor categories that are
both not zero. -/
theorem isIndecomposableMultifusion_iff :
    IsIndecomposableMultifusion k C ↔ IsMultifusion k C ∧ (∃ X : C, ¬ IsZero X) ∧
      ∀ (C₁ C₂ : Type u) [Category.{v} C₁] [Category.{v} C₂] [Preadditive C₁] [Preadditive C₂]
        [Linear k C₁] [Linear k C₂] [MonoidalCategory C₁] [MonoidalCategory C₂]
        [IsMultitensor k C₁] [IsFiniteAbelian k C₁] [IsMultitensor k C₂] [IsFiniteAbelian k C₂]
        (F : C ⥤ C₁ × C₂) [F.Monoidal] [(F ⋙ CategoryTheory.Prod.fst C₁ C₂).Linear k]
        [(F ⋙ CategoryTheory.Prod.snd C₁ C₂).Linear k], F.IsEquivalence →
          (∀ X : C₁, IsZero X) ∨ ∀ X : C₂, IsZero X := by
  refine ⟨fun h => ⟨h.1, h.2.1, fun C₁ C₂ _ _ _ _ _ _ _ _ _ _ _ _ F _ _ _ hF =>
    h.2.2 C₁ C₂ F hF⟩, fun h => ?_⟩
  have := h.1
  have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  refine (isIndecomposableMultifusion_iff_central k).2
    ⟨h.1, id_unit_ne_zero h.2.1, fun f hf hc => ?_⟩
  obtain ⟨C₁, C₂, _, _, _, _, _, _, _, _, F, _, _, _, hF, _, _, h₁, h₂⟩ := exists_summands k f hf hc
  exact (h.2.2 C₁ C₂ F hF).imp h₁ h₂

end Checks.IndecomposableMultifusion
