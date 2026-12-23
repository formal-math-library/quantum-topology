import Canon.Lemmas.DefectTQFT.AGS.KirbySlide

/-!
# Dehn twists from closed twisted loops

Let `φ` be the family of operators of a loop and `K` its closing with the twisted Kirby colour.
If the loop of a family `ψ` crosses that of `φ` once, `K` carries `ψ` to the product of `ψ` and
`φ`, corrected by the twist: this is how a Dehn twist changes a crossing loop.  If the loops do
not meet, `K` commutes with `ψ`; it commutes with `φ` itself.

## Main results

* `DefectTQFT.linked_first_twistElement`, `DefectTQFT.linked_second_twistElement`: the two
  positions of a linked pair.
* `DefectTQFT.unlinked_first_twistElement`, `DefectTQFT.unlinked_second_twistElement`,
  `DefectTQFT.self_twistElement`: what commutes.
-/

open CategoryTheory Limits MonoidalCategory CategoryTheory.BraidedCategory TensorCat AGS

universe w v u

namespace DefectTQFT

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype (TensorCat.SimpleClass C)]
  [HasFiniteBiproducts C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModular k θ) (F : CoendAlgebra C)
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] {W : C}

/-- The component of a twist at an object, as an endomorphism of the object. -/
def twistAt (θ : 𝟭 C ≅ 𝟭 C) (V : C) : V ⟶ V := θ.hom.app V

omit [IsAlgClosed k] [Linear k C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Preadditive C] [RightRigidCategory C] [Fintype (TensorCat.SimpleClass C)]
  [HasFiniteBiproducts C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] [MonoidalCategory C]
  [BraidedCategory C] in
/-- The twist is natural. -/
theorem twistAt_natural {V V' : C} (f : V ⟶ V') : f ≫ twistAt θ V' = twistAt θ V ≫ f :=
  θ.hom.naturality f

omit [IsAlgClosed k] [Linear k C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Preadditive C] [RightRigidCategory C] [Fintype (TensorCat.SimpleClass C)]
  [HasFiniteBiproducts C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The twist on a tensor product. -/
theorem twistAt_tensor (htw : IsTwist θ) (U V : C) :
    twistAt θ (U ⊗ V) = (β_ U V).hom ≫ (β_ V U).hom ≫ (twistAt θ U ⊗ₘ twistAt θ V) :=
  htw U V

/-- A family of operators with a twist on the strand. -/
def twistFamily (θ : 𝟭 C ≅ 𝟭 C) (φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W) (V : C) : V ⊗ W ⟶ V ⊗ W :=
  twistAt θ V ▷ W ≫ φ V

/-- The element of a Dehn twist about a loop: the closing of the twisted Kirby colour. -/
noncomputable def twistElement (k : Type w) [Field k] [Linear k C] (θ : 𝟭 C ≅ 𝟭 C)
    (φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W) : W ⟶ W :=
  kirbyTrace k θ (twistFamily θ φ)

omit [IsAlgClosed k] [Linear k C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Preadditive C] [RightRigidCategory C] [Fintype (TensorCat.SimpleClass C)]
  [HasFiniteBiproducts C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The twisted family on a tensor product. -/
theorem twistFamily_tensor (htw : IsTwist θ) {φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W}
    (hφ : IsActionFamily φ) (U V : C) :
    (α_ U V W).inv ≫ twistFamily θ φ (U ⊗ V) ≫ (α_ U V W).hom =
      twistAt θ U ▷ (V ⊗ W) ≫ ((α_ U V W).inv ≫ ((β_ U V).hom ≫ (β_ V U).hom) ▷ W ≫
        (α_ U V W).hom ≫ U ◁ twistFamily θ φ V) ≫ conjLeft V (φ U) := by
  have hq : (β_ U V).hom ≫ (β_ V U).hom ≫ (twistAt θ U ⊗ₘ twistAt θ V) =
      twistAt θ U ▷ V ≫ ((β_ U V).hom ≫ (β_ V U).hom) ≫ U ◁ twistAt θ V := by
    rw [MonoidalCategory.tensorHom_def, ← braiding_naturality_right_assoc,
      ← braiding_naturality_left_assoc, Category.assoc]
  simp only [twistFamily, twistAt_tensor htw U V, hq, hφ.tensor U V, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [associator_inv_naturality_left_assoc, associator_naturality_middle_assoc]

omit [IsAlgClosed k] [Linear k C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Preadditive C] [RightRigidCategory C] [Fintype (TensorCat.SimpleClass C)]
  [HasFiniteBiproducts C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The twisted family is natural. -/
theorem twistFamily_natural {φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hφ : IsActionFamily φ) {V V' : C}
    (f : V ⟶ V') : f ▷ W ≫ twistFamily θ φ V' = twistFamily θ φ V ≫ f ▷ W := by
  simp only [twistFamily, Category.assoc, ← hφ.natural f]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  congr 2
  exact twistAt_natural f

omit [IsAlgClosed k] [Linear k C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Preadditive C] [Fintype (TensorCat.SimpleClass C)]
  [HasFiniteBiproducts C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- A map on a strand before the closing of another. -/
theorem closeInner_whiskerRight_comp {U V : C} (f : U ⟶ U)
    (G : U ⊗ (V ⊗ W) ⟶ U ⊗ (V ⊗ W)) :
    closeInner θ V (f ▷ (V ⊗ W) ≫ G) = f ▷ W ≫ closeInner θ V G := by
  rw [← conjLeft_whiskerRight V f, closeInner_conjLeft_comp]

include hθ F

/-- The inner closing of the twisted colour, linked once with a strand. -/
theorem twist_sum_closeInner {φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hφ : IsActionFamily φ) (U : C) :
    twistAt θ U ▷ W ≫ (∑ a : TensorCat.SimpleClass C, ribbonScalarDim k θ a.out •
      closeInner θ a.out ((α_ U a.out W).inv ≫
        ((β_ U a.out).hom ≫ (β_ a.out U).hom) ▷ W ≫ (α_ U a.out W).hom ≫
          U ◁ twistFamily θ φ a.out)) ≫ φ U = U ◁ twistElement k θ φ := by
  obtain ⟨act, hact⟩ := exists_action_of_natural F (twistFamily θ φ) (twistFamily_natural hφ)
  rw [twistElement, ← sum_closeInner hact hθ U]
  simp only [twistFamily_tensor hθ.1.2.1 hφ, closeInner_whiskerRight_comp,
    closeInner_comp_conjLeft, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
    Linear.comp_smul]

/-- **A linked loop in the first position.** -/
theorem linked_first_twistElement {φ ψ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hφ : IsActionFamily φ)
    (hψ : IsActionFamily ψ)
    (h : OperatorExchange (fun U V => (β_ U V).hom ≫ (β_ V U).hom) φ ψ) (U : C) :
    twistAt θ U ▷ W ≫ U ◁ twistElement k θ φ ≫ ψ U ≫ φ U = ψ U ≫ U ◁ twistElement k θ φ := by
  conv_rhs => rw [← twist_sum_closeInner hθ F hφ U, ← reassoc_of% hψ.natural (twistAt θ U)]
  congr 1
  have hrw : U ◁ twistElement k θ φ ≫ ψ U = ∑ a : TensorCat.SimpleClass C,
      ribbonScalarDim k θ a.out • closeInner θ a.out (U ◁ twistFamily θ φ a.out ≫
        conjLeft a.out (ψ U)) := by
    simp only [twistElement, kirbyTrace, closeInner_comp_conjLeft, closeInner_whiskerLeft,
      whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp, Linear.smul_comp]
  have hex : ∀ V : C, U ◁ twistFamily θ φ V ≫ conjLeft V (ψ U) = conjLeft V (ψ U) ≫
      (α_ U V W).inv ≫ ((β_ U V).hom ≫ (β_ V U).hom) ▷ W ≫ (α_ U V W).hom ≫
        U ◁ twistFamily θ φ V := by
    intro V
    simp only [twistFamily, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [h U V, conjLeft_naturality_assoc]
    congr 1
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      braiding_naturality_right_assoc, braiding_naturality_left]
    simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc]
  rw [reassoc_of% hrw]
  simp only [hex, closeInner_conjLeft_comp, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul, Category.assoc]

/-- **A linked loop in the second position.** -/
theorem linked_second_twistElement {φ ψ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hψ : IsActionFamily ψ)
    (h : OperatorExchange (fun U V => (β_ U V).hom ≫ (β_ V U).hom) φ ψ) (V : C) :
    twistAt θ V ▷ W ≫ ψ V ≫ φ V ≫ V ◁ twistElement k θ ψ = V ◁ twistElement k θ ψ ≫ φ V := by
  obtain ⟨act, hact⟩ := exists_action_of_natural F (twistFamily θ ψ) (twistFamily_natural hψ)
  have hL : ∀ U : C, closeOuter θ U ((α_ U V W).inv ≫ twistFamily θ ψ (U ⊗ V) ≫ (α_ U V W).hom) =
      twistAt θ V ▷ W ≫ ψ V ≫ closeOuter θ U (conjLeft V (twistFamily θ ψ U) ≫ (α_ U V W).inv ≫
        ((β_ U V).hom ≫ (β_ V U).hom) ▷ W ≫ (α_ U V W).hom) := by
    intro U
    rw [← closeOuter_whiskerLeft_comp, ← closeOuter_whiskerLeft_comp]
    congr 1
    have hq : ((β_ U V).hom ≫ (β_ V U).hom) ≫ (twistAt θ U ⊗ₘ twistAt θ V) =
        U ◁ twistAt θ V ≫ twistAt θ U ▷ V ≫ ((β_ U V).hom ≫ (β_ V U).hom) := by
      rw [whisker_exchange_assoc, MonoidalCategory.tensorHom_def, Category.assoc,
        braiding_naturality_right_assoc, braiding_naturality_left,
        ← braiding_naturality_right_assoc, ← braiding_naturality_left_assoc]
    have hn : ((β_ U V).hom ≫ (β_ V U).hom) ▷ W ≫ ψ (U ⊗ V) =
        ψ (U ⊗ V) ≫ ((β_ U V).hom ≫ (β_ V U).hom) ▷ W := hψ.natural _
    simp only [twistFamily, twistAt_tensor hθ.1.2.1 U V]
    rw [← Category.assoc (β_ U V).hom, hq, comp_whiskerRight_assoc, comp_whiskerRight_assoc, hn,
      hψ.tensor U V, conjLeft_comp, conjLeft_whiskerRight]
    simp only [Category.assoc]
    rw [← associator_inv_naturality_middle_assoc]
    congr 1
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
    simp
  have hR : φ V ≫ V ◁ twistElement k θ ψ = (∑ a : TensorCat.SimpleClass C,
      ribbonScalarDim k θ a.out • closeOuter θ a.out (conjLeft V (twistFamily θ ψ a.out) ≫
        (α_ a.out V W).inv ≫ ((β_ a.out V).hom ≫ (β_ V a.out).hom) ▷ W ≫
          (α_ a.out V W).hom)) ≫ φ V := by
    simp only [twistElement, kirbyTrace, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
      Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp,
      ← closeOuter_conjLeft, ← closeOuter_whiskerLeft_comp, ← closeOuter_comp_whiskerLeft]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 2
    simp only [twistFamily, conjLeft_comp, conjLeft_whiskerRight, Category.assoc]
    rw [whisker_exchange_assoc, h a.out V]
  rw [hR]
  conv_rhs => rw [twistElement, ← sum_closeOuter hact hθ V]
  simp only [hL, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul,
    Category.assoc]

omit hθ F [IsAlgClosed k] [IsFusion k C] [HasFiniteBiproducts C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- **A loop that the first does not meet, in the second position.** -/
theorem unlinked_first_twistElement {φ ψ : ∀ V : C, V ⊗ W ⟶ V ⊗ W}
    (h : OperatorExchange (fun U V => 𝟙 (U ⊗ V)) φ ψ) (U : C) :
    U ◁ twistElement k θ φ ≫ ψ U = ψ U ≫ U ◁ twistElement k θ φ := by
  simp only [twistElement, kirbyTrace, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
    Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp,
    ← closeInner_whiskerLeft, ← closeInner_conjLeft_comp, ← closeInner_comp_conjLeft]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  simp only [twistFamily, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h U a.out, conjLeft_naturality_assoc]
  simp

omit hθ F [IsAlgClosed k] [IsFusion k C] [HasFiniteBiproducts C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- **A loop that the second does not meet, in the first position.** -/
theorem unlinked_second_twistElement {φ ψ : ∀ V : C, V ⊗ W ⟶ V ⊗ W}
    (h : OperatorExchange (fun U V => 𝟙 (U ⊗ V)) φ ψ) (V : C) :
    φ V ≫ V ◁ twistElement k θ ψ = V ◁ twistElement k θ ψ ≫ φ V := by
  simp only [twistElement, kirbyTrace, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
    Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp,
    ← closeOuter_conjLeft, ← closeOuter_whiskerLeft_comp, ← closeOuter_comp_whiskerLeft]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  simp only [twistFamily, conjLeft_comp, conjLeft_whiskerRight, Category.assoc]
  rw [whisker_exchange_assoc, h a.out V]
  simp

/-- **A twist element commutes with its own loop.** -/
theorem self_twistElement {φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hφ : IsActionFamily φ) (U : C) :
    U ◁ twistElement k θ φ ≫ φ U = φ U ≫ U ◁ twistElement k θ φ := by
  obtain ⟨S, hS⟩ : ∃ S : U ⊗ W ⟶ U ⊗ W, S = ∑ a : TensorCat.SimpleClass C,
      ribbonScalarDim k θ a.out • closeInner θ a.out ((α_ U a.out W).inv ≫
        ((β_ U a.out).hom ≫ (β_ a.out U).hom) ▷ W ≫ (α_ U a.out W).hom ≫
          U ◁ twistFamily θ φ a.out) := ⟨_, rfl⟩
  have hmain := twist_sum_closeInner hθ F hφ U
  rw [← hS] at hmain
  suffices hc : S ≫ φ U = φ U ≫ S by
    rw [← hmain]
    simp only [Category.assoc]
    rw [← reassoc_of% hφ.natural (twistAt θ U), reassoc_of% hc]
  rw [hS]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp,
    ← closeInner_conjLeft_comp, ← closeInner_comp_conjLeft]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  generalize a.out = V
  -- braid the two strands of `φ (U ⊗ V)`
  have hVU := hφ.natural (β_ U V).hom
  rw [hφ.tensor U V, hφ.tensor V U] at hVU
  have hA : (β_ U V).hom ▷ W ≫ (α_ V U W).hom ≫ V ◁ φ U ≫ (α_ V U W).inv =
      (α_ U V W).hom ≫ conjLeft V (φ U) ≫ (α_ U V W).inv ≫ (β_ U V).hom ▷ W := by
    simp only [conjLeft, Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight,
      Category.comp_id]
  have hB : conjLeft U (φ V) ≫ (α_ V U W).inv ≫ (β_ V U).hom ▷ W ≫ (α_ U V W).hom =
      (α_ V U W).inv ≫ (β_ V U).hom ▷ W ≫ (α_ U V W).hom ≫ U ◁ φ V := by
    simp [conjLeft]
  have hq : U ◁ φ V ≫ conjLeft V (φ U) ≫ (α_ U V W).inv ≫
      ((β_ U V).hom ≫ (β_ V U).hom) ▷ W ≫ (α_ U V W).hom =
        conjLeft V (φ U) ≫ (α_ U V W).inv ≫ ((β_ U V).hom ≫ (β_ V U).hom) ▷ W ≫
          (α_ U V W).hom ≫ U ◁ φ V := by
    have h1 := congrArg (fun m => (α_ U V W).inv ≫ m ≫ (β_ V U).hom ▷ W ≫ (α_ U V W).hom) hVU
    simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hA, hB] at h1
    simp only [comp_whiskerRight, Category.assoc]
    exact h1.symm
  have hn : ((β_ U V).hom ≫ (β_ V U).hom) ▷ W ≫ φ (U ⊗ V) =
      φ (U ⊗ V) ≫ ((β_ U V).hom ≫ (β_ V U).hom) ▷ W := hφ.natural _
  rw [hφ.tensor U V] at hn
  have hθq : U ◁ twistAt θ V ▷ W ≫ (α_ U V W).inv ≫ ((β_ U V).hom ≫ (β_ V U).hom) ▷ W ≫
      (α_ U V W).hom = (α_ U V W).inv ≫ ((β_ U V).hom ≫ (β_ V U).hom) ▷ W ≫ (α_ U V W).hom ≫
        U ◁ twistAt θ V ▷ W := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      braiding_naturality_right_assoc, braiding_naturality_left]
    simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle]
  simp only [twistFamily, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hn' := congrArg (fun m => (α_ U V W).inv ≫ m ≫ (α_ U V W).hom) hn
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at hn'
  rw [← reassoc_of% hθq, hn', hq, conjLeft_naturality_assoc, reassoc_of% hθq]

end DefectTQFT
