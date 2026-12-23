import Canon.Lemmas.DefectTQFT.AGS.KirbyIntegral

/-!
# A strand slides over a closed strand of the Kirby colour

For a family of maps `V ⊗ W ⟶ V ⊗ W` natural in `V`, closing one of two strands with the Kirby
colour leaves the other strand free of the family.

## Main results

* `DefectTQFT.sum_closeInner`, `DefectTQFT.sum_closeOuter`: the closed inner or outer strand.
-/

open CategoryTheory Limits MonoidalCategory CategoryTheory.BraidedCategory TensorCat AGS

universe w v u

namespace DefectTQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (TensorCat.SimpleClass C)]

/-- The operator of a natural family of the Kirby colour, closed. -/
noncomputable def kirbyTrace (k : Type w) [Field k] [Linear k C] (θ : 𝟭 C ≅ 𝟭 C) {W : C}
    (Φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W) : W ⟶ W :=
  ∑ a : TensorCat.SimpleClass C, ribbonScalarDim k θ a.out • strandTrace θ a.out (Φ a.out)

variable {θ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C} {W : C}
  {Φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} {act : F.X ⊗ W ⟶ W}
  (hact : ∀ (V : C) [HasRightDual V],
    F.ι V ▷ W ≫ act = (α_ (Vᘁ : C) V W).hom ≫ dualEval V (Φ V))

include hact

omit [Preadditive C] [Fintype (TensorCat.SimpleClass C)] in
/-- The action of a product of two legs is the family on the tensor product, transposed twice. -/
theorem leg_mul_leg_comp (U V : C) :
    (F.ι U ⊗ₘ F.ι V) ▷ W ≫ F.mul ▷ W ≫ act =
      legBracket U V W ≫ (legShuffle U V (V ⊗ W)).hom ≫
        dualEval V (dualEval U ((α_ U V W).inv ≫ Φ (U ⊗ V) ≫ (α_ U V W).hom)) := by
  rw [← comp_whiskerRight_assoc, F.mul_ι]
  erw [comp_whiskerRight, Category.assoc, @hact (U ⊗ V) hasRightDualTensor]
  rw [show Φ (U ⊗ V) = (α_ U V W).hom ≫ ((α_ U V W).inv ≫ Φ (U ⊗ V) ≫ (α_ U V W).hom) ≫
    (α_ U V W).inv by simp]
  generalize (α_ U V W).inv ≫ Φ (U ⊗ V) ≫ (α_ U V W).hom = G
  erw [← whiskerLeft_dualEval, dualEval_tensor]
  have key := congrArg (fun m => m ≫ dualEval V (dualEval U G)) (coendBraid_eq_legShuffle U V W)
  simp only [legBracket, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    at key ⊢
  exact key

omit [Preadditive C] [Fintype (TensorCat.SimpleClass C)] in
/-- An element on the right of a leg closes the inner strand. -/
theorem leg_mul_cup (U V : C) :
    F.ι U ▷ W ≫ ((ρ_ F.X).inv ≫ F.X ◁ (twistedCup θ V ≫ F.ι V) ≫ F.mul) ▷ W ≫ act =
      (α_ (Uᘁ : C) U W).hom ≫
        dualEval U (closeInner θ V ((α_ U V W).inv ≫ Φ (U ⊗ V) ≫ (α_ U V W).hom)) := by
  have e : F.ι U ≫ (ρ_ F.X).inv ≫ F.X ◁ (twistedCup θ V ≫ F.ι V) =
      (ρ_ _).inv ≫ _ ◁ twistedCup θ V ≫ (F.ι U ⊗ₘ F.ι V) := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange, MonoidalCategory.tensorHom_def',
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← comp_whiskerRight_assoc, reassoc_of% e, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
    comp_whiskerRight_assoc, leg_mul_leg_comp hact U V]
  generalize (α_ U V W).inv ≫ Φ (U ⊗ V) ≫ (α_ U V W).hom = G
  have bend : (β_ (Uᘁ : C) (Vᘁ : C)).hom ▷ U ⊗≫ (Vᘁ : C) ◁ ε_ U (Uᘁ : C) ⊗≫ 𝟙 (Vᘁ : C) =
      𝟙 _ ⊗≫ (Uᘁ : C) ◁ (β_ U (Vᘁ : C)).inv ⊗≫ ε_ U (Uᘁ : C) ▷ (Vᘁ : C) ⊗≫ 𝟙 (Vᘁ : C) :=
    calc _ = 𝟙 (((Uᘁ : C) ⊗ (Vᘁ : C)) ⊗ U) ⊗≫
          (𝟙 ((Uᘁ : C) ⊗ (Vᘁ : C) ⊗ U) ⊗≫ (β_ (Uᘁ : C) (Vᘁ : C)).hom ▷ U ⊗≫
            (Vᘁ : C) ◁ ε_ U (Uᘁ : C) ⊗≫ 𝟙 (Vᘁ : C)) := by
          monoidal
      _ = _ := by rw [← braiding_inv_comp_evaluation (Vᘁ : C) U]
  simp only [legBracket, legShuffle, closeInner, conjLeft, dualEval_eq, Iso.trans_hom,
    Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, braiding_tensor_left_hom]
  calc _ = 𝟙 _ ⊗≫ ((Uᘁ : C) ⊗ U) ◁ twistedCup θ V ▷ W ⊗≫
        (Uᘁ : C) ◁ (β_ U (Vᘁ : C)).hom ▷ (V ⊗ W) ⊗≫
        ((β_ (Uᘁ : C) (Vᘁ : C)).hom ▷ (U ⊗ (V ⊗ W)) ≫ ((Vᘁ : C) ⊗ (Uᘁ : C)) ◁ G) ⊗≫
        (Vᘁ : C) ◁ ε_ U (Uᘁ : C) ▷ (V ⊗ W) ⊗≫ ε_ V (Vᘁ : C) ▷ W ⊗≫ 𝟙 W := by monoidal
    _ = 𝟙 _ ⊗≫ ((Uᘁ : C) ⊗ U) ◁ twistedCup θ V ▷ W ⊗≫
        (Uᘁ : C) ◁ (β_ U (Vᘁ : C)).hom ▷ (V ⊗ W) ⊗≫ (Uᘁ : C) ◁ (Vᘁ : C) ◁ G ⊗≫
        ((β_ (Uᘁ : C) (Vᘁ : C)).hom ▷ U ⊗≫ (Vᘁ : C) ◁ ε_ U (Uᘁ : C) ⊗≫ 𝟙 (Vᘁ : C)) ▷ (V ⊗ W) ⊗≫
        ε_ V (Vᘁ : C) ▷ W ⊗≫ 𝟙 W := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((Uᘁ : C) ⊗ U) ◁ twistedCup θ V ▷ W ⊗≫
        (Uᘁ : C) ◁ (β_ U (Vᘁ : C)).hom ▷ (V ⊗ W) ⊗≫ (Uᘁ : C) ◁ (Vᘁ : C) ◁ G ⊗≫
        (Uᘁ : C) ◁ (β_ U (Vᘁ : C)).inv ▷ (V ⊗ W) ⊗≫
        (ε_ U (Uᘁ : C) ▷ (((Vᘁ : C) ⊗ V) ⊗ W) ≫ 𝟙_ C ◁ ε_ V (Vᘁ : C) ▷ W) ⊗≫ 𝟙 W := by
      rw [bend]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

omit [Preadditive C] [Fintype (TensorCat.SimpleClass C)] in
/-- An element on the left of a leg closes the outer strand. -/
theorem cup_mul_leg (U V : C) :
    F.ι U ▷ W ≫ ((λ_ F.X).inv ≫ (twistedCup θ V ≫ F.ι V) ▷ F.X ≫ F.mul) ▷ W ≫ act =
      (α_ (Uᘁ : C) U W).hom ≫
        dualEval U (closeOuter θ V ((α_ V U W).inv ≫ Φ (V ⊗ U) ≫ (α_ V U W).hom)) := by
  have e : F.ι U ≫ (λ_ F.X).inv ≫ (twistedCup θ V ≫ F.ι V) ▷ F.X =
      (λ_ _).inv ≫ twistedCup θ V ▷ _ ≫ (F.ι V ⊗ₘ F.ι U) := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange, MonoidalCategory.tensorHom_def,
      comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc, reassoc_of% e, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
    comp_whiskerRight_assoc, leg_mul_leg_comp hact V U]
  generalize (α_ V U W).inv ≫ Φ (V ⊗ U) ≫ (α_ V U W).hom = G
  have hn : twistedCup θ V ▷ (Uᘁ : C) ≫ (β_ ((Vᘁ : C) ⊗ V) (Uᘁ : C)).hom =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ (Uᘁ : C) ◁ twistedCup θ V := by
    rw [braiding_naturality_left, braiding_tensorUnit_left, Category.assoc]
  simp only [legBracket, legShuffle, closeOuter, strandTrace, dualEval_eq, Iso.trans_hom,
    Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc _ = 𝟙 _ ⊗≫ (twistedCup θ V ▷ (Uᘁ : C) ≫ (β_ ((Vᘁ : C) ⊗ V) (Uᘁ : C)).hom) ▷ (U ⊗ W) ⊗≫
        (Uᘁ : C) ◁ (Vᘁ : C) ◁ G ⊗≫ (Uᘁ : C) ◁ ε_ V (Vᘁ : C) ▷ (U ⊗ W) ⊗≫
        ε_ U (Uᘁ : C) ▷ W ⊗≫ 𝟙 W := by monoidal
    _ = _ := by rw [hn]; monoidal

variable [IsAlgClosed k] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] (hθ : IsModular k θ)

omit [IsAlgClosed k] [IsFusion k C] [HasFiniteBiproducts C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The Kirby element acts by the closed family. -/
theorem invariantOperator_kirbyElement :
    invariantOperator act (kirbyElement k θ F) = kirbyTrace k θ Φ := by
  simp only [invariantOperator, kirbyElement, kirbyTrace, strandTrace, sum_whiskerRight,
    MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul, comp_whiskerRight, Category.assoc, hact]

include hθ

/-- **The inner strand of the Kirby colour closes.** -/
theorem sum_closeInner (U : C) :
    ∑ a : TensorCat.SimpleClass C, ribbonScalarDim k θ a.out •
        closeInner θ a.out ((α_ U a.out W).inv ≫ Φ (U ⊗ a.out) ≫ (α_ U a.out W).hom) =
      U ◁ kirbyTrace k θ Φ := by
  obtain ⟨loop, -, hloop, -⟩ := exists_loopPairing F
  obtain ⟨e, he⟩ := exists_counit F
  apply dualEval_injective
  rw [← cancel_epi (α_ (Uᘁ : C) U W).hom]
  have hs := congrArg (fun x => F.ι U ▷ W ≫ x ▷ W ≫ act) (mul_kirbyElement hθ F hloop he)
  have hl : (ρ_ F.X).inv ≫ F.X ◁ kirbyElement k θ F ≫ F.mul = ∑ a : TensorCat.SimpleClass C,
      ribbonScalarDim k θ a.out •
        ((ρ_ F.X).inv ≫ F.X ◁ (twistedCup θ a.out ≫ F.ι a.out) ≫ F.mul) := by
    simp only [kirbyElement, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
      Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
  rw [hl, sum_whiskerRight] at hs
  simp only [MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul, leg_mul_cup hact] at hs
  rw [← comp_whiskerRight_assoc, reassoc_of% (he U), comp_whiskerRight_assoc] at hs
  have hr : (α_ (Uᘁ : C) U W).hom ≫ dualEval U (U ◁ kirbyTrace k θ Φ) =
      ε_ U (Uᘁ : C) ▷ W ≫ kirbyElement k θ F ▷ W ≫ act := by
    rw [← invariantOperator_kirbyElement hact, invariantOperator, dualEval_eq]
    calc _ = 𝟙 _ ⊗≫ (((Uᘁ : C) ⊗ U) ◁ ((λ_ W).inv ≫ kirbyElement k θ F ▷ W ≫ act) ≫
          ε_ U (Uᘁ : C) ▷ W) ⊗≫ 𝟙 W := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  rw [hr, ← hs]
  simp only [dualEval_eq, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
    Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]

/-- **The outer strand of the Kirby colour closes.** -/
theorem sum_closeOuter (U : C) :
    ∑ a : TensorCat.SimpleClass C, ribbonScalarDim k θ a.out •
        closeOuter θ a.out ((α_ a.out U W).inv ≫ Φ (a.out ⊗ U) ≫ (α_ a.out U W).hom) =
      U ◁ kirbyTrace k θ Φ := by
  obtain ⟨loop, -, hloop, -⟩ := exists_loopPairing F
  obtain ⟨e, he⟩ := exists_counit F
  apply dualEval_injective
  rw [← cancel_epi (α_ (Uᘁ : C) U W).hom]
  have hs := congrArg (fun x => F.ι U ▷ W ≫ x ▷ W ≫ act) (kirbyElement_mul hθ F hloop he)
  have hl : (λ_ F.X).inv ≫ kirbyElement k θ F ▷ F.X ≫ F.mul = ∑ a : TensorCat.SimpleClass C,
      ribbonScalarDim k θ a.out •
        ((λ_ F.X).inv ≫ (twistedCup θ a.out ≫ F.ι a.out) ▷ F.X ≫ F.mul) := by
    simp only [kirbyElement, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
  rw [hl, sum_whiskerRight] at hs
  simp only [MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul, cup_mul_leg hact] at hs
  rw [← comp_whiskerRight_assoc, reassoc_of% (he U), comp_whiskerRight_assoc] at hs
  have hr : (α_ (Uᘁ : C) U W).hom ≫ dualEval U (U ◁ kirbyTrace k θ Φ) =
      ε_ U (Uᘁ : C) ▷ W ≫ kirbyElement k θ F ▷ W ≫ act := by
    rw [← invariantOperator_kirbyElement hact, invariantOperator, dualEval_eq]
    calc _ = 𝟙 _ ⊗≫ (((Uᘁ : C) ⊗ U) ◁ ((λ_ W).inv ≫ kirbyElement k θ F ▷ W ≫ act) ≫
          ε_ U (Uᘁ : C) ▷ W) ⊗≫ 𝟙 W := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  rw [hr, ← hs]
  simp only [dualEval_eq, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
    Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]

end DefectTQFT
