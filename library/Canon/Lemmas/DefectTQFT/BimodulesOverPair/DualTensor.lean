/-
The dual of a product of two bimodules over a pair.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Rigid
import Canon.Lemmas.TensorCat.PivotalTrace

/-!
# The dual of a product over a pair

The comparison `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` of bimodules over a pair is induced by that of `E`, and the
mate of a map of bimodules is the mate of the underlying morphism.

* `DefectTQFT.BimodulesOverPair.rightAdjointMate_underlying`: mates.
* `DefectTQFT.BimodulesOverPair.rightDualTensorIso_underlying`,
  `DefectTQFT.BimodulesOverPair.incl_rightAdjointMate`: the comparison.
-/

universe v u

namespace DefectTQFT.BimodulesOverPair

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory PivotalCategoryB

/-- The coevaluation of a product of pairings, in steps. -/
theorem tensor_coevaluation_eq {C : Type u} [Category.{v} C] [MonoidalCategory C] {P P' Q Q' : C}
    [ExactPairing P P'] [ExactPairing Q Q'] :
    η_ (P ⊗ Q) (Q' ⊗ P') =
      η_ P P' ≫ ((ρ_ P).inv ≫ P ◁ η_ Q Q') ▷ P' ≫ (α_ _ _ _).hom ≫
        P ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv := by
  rw [ExactPairing.tensor_coevaluation]
  monoidal

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E] {A B : E} [FrobeniusObj A] [FrobeniusObj B]
  [IsCommMonObj A] [IsCommMonObj B] (X Y : Bimod (Mon.mk A) (Mon.mk B))

/-- The mate of a map of bimodules, as a map of the dual bimodules. -/
def mateHom {X Y : Bimod (Mon.mk A) (Mon.mk B)} (f : X ⟶ Y) : pairDual Y ⟶ pairDual X where
  hom := f.homᘁ
  left_act_hom := by
    refine dual_ext ?_
    change (pairDualLeft Y ≫ f.homᘁ) ▷ X.X ≫ _ = (A ◁ f.homᘁ ≫ pairDualLeft X) ▷ X.X ≫ _
    simp only [comp_whiskerRight, Category.assoc]
    conv_rhs => rw [pairDualLeft, dualCurry_evaluation, ← comp_whiskerRight_assoc (A ◁ f.homᘁ),
      braiding_naturality_right, comp_whiskerRight_assoc, associator_naturality_left_assoc,
      ← whisker_exchange_assoc, rightAdjointMate_comp_evaluation, ← whiskerLeft_comp_assoc,
      bimod_hom_actLeft, whiskerLeft_comp_assoc]
    rw [rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, pairDualLeft,
      dualCurry_evaluation, whisker_exchange_assoc, associator_naturality_right_assoc]
  right_act_hom := by
    refine dual_ext ?_
    change (pairDualRight Y ≫ f.homᘁ) ▷ X.X ≫ _ = (f.homᘁ ▷ B ≫ pairDualRight X) ▷ X.X ≫ _
    simp only [comp_whiskerRight, Category.assoc]
    conv_rhs => rw [pairDualRight, dualCurry_evaluation, associator_naturality_left_assoc,
      ← whisker_exchange_assoc, ← whisker_exchange_assoc, rightAdjointMate_comp_evaluation,
      ← whiskerLeft_comp_assoc (Y.Xᘁ : E) X.actRight, bimod_hom_actRight, whiskerLeft_comp_assoc]
    rw [rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, pairDualRight,
      dualCurry_evaluation, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc (Y.Xᘁ : E) (B ◁ f.hom), braiding_inv_naturality_right,
      whiskerLeft_comp_assoc]

/-- The evaluation `(Yᘁ ⊗ Xᘁ) ⊗ (X ⊗ Y) ⟶ 𝟙` of two duals. -/
abbrev pairEvaluation : ((Y.Xᘁ : E) ⊗ (X.Xᘁ : E)) ⊗ (X.X ⊗ Y.X) ⟶ 𝟙_ E :=
  ε_ (X.X ⊗ Y.X) ((Y.Xᘁ : E) ⊗ (X.Xᘁ : E))

/-- The action of `A` through `Yᘁ` is adjoint to that through `Y`. -/
theorem pairLeftFst_pairing :
    pairLeftFst (pairDual Y) (pairDual X) ▷ (X.X ⊗ Y.X) ≫ pairEvaluation X Y =
      (β_ A ((Y.Xᘁ : E) ⊗ (X.Xᘁ : E))).hom ▷ (X.X ⊗ Y.X) ≫ (α_ _ _ _).hom ≫
        ((Y.Xᘁ : E) ⊗ (X.Xᘁ : E)) ◁ pairLeftSnd X Y ≫ pairEvaluation X Y := by
  have h : A ◁ ε_ X.X (X.Xᘁ : E) ≫ (β_ A (𝟙_ E)).hom =
      (α_ A (X.Xᘁ : E) X.X).inv ≫ (β_ A (X.Xᘁ : E)).hom ▷ X.X ≫ (α_ _ _ _).hom ≫
        (X.Xᘁ : E) ◁ (β_ A X.X).hom ≫ (α_ _ _ _).inv ≫ ε_ X.X (X.Xᘁ : E) ▷ A := by
    rw [braiding_naturality_right, braiding_tensor_right_hom]
    simp only [Category.assoc]
  symm
  calc _ = 𝟙 _ ⊗≫ (β_ A ((Y.Xᘁ : E) ⊗ (X.Xᘁ : E))).hom ▷ (X.X ⊗ Y.X) ⊗≫
        (Y.Xᘁ : E) ◁ (X.Xᘁ : E) ◁ (β_ A X.X).hom ▷ Y.X ⊗≫
          (Y.Xᘁ : E) ◁ (((X.Xᘁ : E) ⊗ X.X) ◁ Y.actLeft ≫ ε_ X.X (X.Xᘁ : E) ▷ Y.X) ⊗≫
            ε_ Y.X (Y.Xᘁ : E) := by
        rw [pairEvaluation, ExactPairing.tensor_evaluation]; simp only [pairLeftSnd]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ A (Y.Xᘁ : E)).hom ▷ ((X.Xᘁ : E) ⊗ X.X ⊗ Y.X) ⊗≫
        (Y.Xᘁ : E) ◁ ((α_ A (X.Xᘁ : E) X.X).inv ≫ (β_ A (X.Xᘁ : E)).hom ▷ X.X ≫
          (α_ _ _ _).hom ≫ (X.Xᘁ : E) ◁ (β_ A X.X).hom ≫ (α_ _ _ _).inv ≫
            ε_ X.X (X.Xᘁ : E) ▷ A) ▷ Y.X ⊗≫
          (Y.Xᘁ : E) ◁ Y.actLeft ⊗≫ ε_ Y.X (Y.Xᘁ : E) := by
        rw [whisker_exchange, braiding_tensor_right_hom]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ A (Y.Xᘁ : E)).hom ▷ (((X.Xᘁ : E) ⊗ X.X) ⊗ Y.X) ≫
        ((Y.Xᘁ : E) ⊗ A) ◁ (ε_ X.X (X.Xᘁ : E) ▷ Y.X)) ⊗≫
          (Y.Xᘁ : E) ◁ Y.actLeft ⊗≫ ε_ Y.X (Y.Xᘁ : E) := by
        rw [← h, braiding_tensorUnit_right]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (Y.Xᘁ : E)) ◁ (ε_ X.X (X.Xᘁ : E) ▷ Y.X) ⊗≫
        ((β_ A (Y.Xᘁ : E)).hom ▷ Y.X ≫ (α_ _ _ _).hom ≫ (Y.Xᘁ : E) ◁ Y.actLeft ≫
          ε_ Y.X (Y.Xᘁ : E)) := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((A ⊗ (Y.Xᘁ : E)) ◁ (ε_ X.X (X.Xᘁ : E) ▷ Y.X) ≫
        pairDualLeft Y ▷ (𝟙_ E ⊗ Y.X)) ⊗≫ ε_ Y.X (Y.Xᘁ : E) := by
        rw [← dualCurry_evaluation ((β_ A (Y.Xᘁ : E)).hom ▷ Y.X ≫ (α_ _ _ _).hom ≫
          (Y.Xᘁ : E) ◁ Y.actLeft ≫ ε_ Y.X (Y.Xᘁ : E))]
        simp only [pairDualLeft]; monoidal
    _ = _ := by
        rw [whisker_exchange, pairEvaluation, ExactPairing.tensor_evaluation]
        simp only [pairLeftFst]; monoidal

/-- The action of `A` through `Xᘁ` is adjoint to that through `X`. -/
theorem pairLeftSnd_pairing :
    pairLeftSnd (pairDual Y) (pairDual X) ▷ (X.X ⊗ Y.X) ≫ pairEvaluation X Y =
      (β_ A ((Y.Xᘁ : E) ⊗ (X.Xᘁ : E))).hom ▷ (X.X ⊗ Y.X) ≫ (α_ _ _ _).hom ≫
        ((Y.Xᘁ : E) ⊗ (X.Xᘁ : E)) ◁ pairLeftFst X Y ≫ pairEvaluation X Y := by
  calc _ = 𝟙 _ ⊗≫ (β_ A (Y.Xᘁ : E)).hom ▷ ((X.Xᘁ : E) ⊗ X.X ⊗ Y.X) ⊗≫
        (Y.Xᘁ : E) ◁ (pairDualLeft X ▷ X.X ≫ ε_ X.X (X.Xᘁ : E)) ▷ Y.X ⊗≫
          ε_ Y.X (Y.Xᘁ : E) := by
        rw [pairEvaluation, ExactPairing.tensor_evaluation]; simp only [pairLeftSnd]; monoidal
    _ = _ := by
        rw [pairDualLeft, dualCurry_evaluation, pairEvaluation, ExactPairing.tensor_evaluation,
          braiding_tensor_right_hom]
        simp only [pairLeftFst]; monoidal

/-- The action of `B` through `Yᘁ` is adjoint to that through `Y`. -/
theorem pairRightFst_pairing :
    pairRightFst (pairDual Y) (pairDual X) ▷ (X.X ⊗ Y.X) ≫ pairEvaluation X Y =
      (α_ _ _ _).hom ≫ ((Y.Xᘁ : E) ⊗ (X.Xᘁ : E)) ◁
        ((β_ (X.X ⊗ Y.X) B).inv ≫ pairRightSnd X Y) ≫ pairEvaluation X Y := by
  have h : (β_ (X.Xᘁ : E) B).hom ▷ X.X ≫ (α_ B (X.Xᘁ : E) X.X).hom ≫
      B ◁ ε_ X.X (X.Xᘁ : E) =
      (α_ (X.Xᘁ : E) B X.X).hom ≫ (X.Xᘁ : E) ◁ (β_ X.X B).inv ≫
        (α_ (X.Xᘁ : E) X.X B).inv ≫ ε_ X.X (X.Xᘁ : E) ▷ B ≫ (β_ (𝟙_ E) B).hom := by
    rw [braiding_naturality_left, braiding_tensor_left_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc]
  calc _ = 𝟙 _ ⊗≫ (Y.Xᘁ : E) ◁ (β_ (X.Xᘁ : E) B).hom ▷ (X.X ⊗ Y.X) ⊗≫
        (pairDualRight Y ▷ (((X.Xᘁ : E) ⊗ X.X) ⊗ Y.X) ≫
          (Y.Xᘁ : E) ◁ (ε_ X.X (X.Xᘁ : E) ▷ Y.X)) ⊗≫ ε_ Y.X (Y.Xᘁ : E) := by
        rw [pairEvaluation, ExactPairing.tensor_evaluation]; simp only [pairRightFst]; monoidal
    _ = 𝟙 _ ⊗≫ (Y.Xᘁ : E) ◁ ((β_ (X.Xᘁ : E) B).hom ▷ X.X ≫ (α_ B (X.Xᘁ : E) X.X).hom ≫
        B ◁ ε_ X.X (X.Xᘁ : E)) ▷ Y.X ⊗≫ (pairDualRight Y ▷ Y.X ≫ ε_ Y.X (Y.Xᘁ : E)) := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Y.Xᘁ : E) ◁ (X.Xᘁ : E) ◁ (β_ X.X B).inv ▷ Y.X ⊗≫
        (Y.Xᘁ : E) ◁ (ε_ X.X (X.Xᘁ : E) ▷ (B ⊗ Y.X) ≫
          𝟙_ E ◁ ((β_ Y.X B).inv ≫ Y.actRight)) ⊗≫ ε_ Y.X (Y.Xᘁ : E) := by
        rw [h, braiding_tensorUnit_left, pairDualRight, dualCurry_evaluation]; monoidal
    _ = _ := by
        rw [← whisker_exchange, pairEvaluation, ExactPairing.tensor_evaluation,
          braiding_tensor_left_inv]
        simp only [pairRightSnd]; monoidal

/-- The action of `B` through `Xᘁ` is adjoint to that through `X`. -/
theorem pairRightSnd_pairing :
    pairRightSnd (pairDual Y) (pairDual X) ▷ (X.X ⊗ Y.X) ≫ pairEvaluation X Y =
      (α_ _ _ _).hom ≫ ((Y.Xᘁ : E) ⊗ (X.Xᘁ : E)) ◁
        ((β_ (X.X ⊗ Y.X) B).inv ≫ pairRightFst X Y) ≫ pairEvaluation X Y := by
  calc _ = 𝟙 _ ⊗≫ (Y.Xᘁ : E) ◁ (pairDualRight X ▷ X.X ≫ ε_ X.X (X.Xᘁ : E)) ▷ Y.X ⊗≫
        ε_ Y.X (Y.Xᘁ : E) := by
        rw [pairEvaluation, ExactPairing.tensor_evaluation]; simp only [pairRightSnd]; monoidal
    _ = 𝟙 _ ⊗≫ (Y.Xᘁ : E) ◁ (X.Xᘁ : E) ◁ (β_ X.X B).inv ▷ Y.X ⊗≫
        (Y.Xᘁ : E) ◁ (X.Xᘁ : E) ◁ X.X ◁ ((β_ Y.X B).inv ≫ (β_ Y.X B).hom) ⊗≫
          (Y.Xᘁ : E) ◁ ((X.Xᘁ : E) ◁ X.actRight ≫ ε_ X.X (X.Xᘁ : E)) ▷ Y.X ⊗≫
            ε_ Y.X (Y.Xᘁ : E) := by
        rw [pairDualRight, dualCurry_evaluation, Iso.inv_hom_id]; monoidal
    _ = _ := by
        rw [pairEvaluation, ExactPairing.tensor_evaluation, braiding_tensor_left_inv]
        simp only [pairRightFst]; monoidal

/-- The idempotent is its own adjoint. -/
theorem pairProjector_pairing :
    pairProjector (pairDual Y) (pairDual X) ▷ (X.X ⊗ Y.X) ≫ pairEvaluation X Y =
      ((Y.Xᘁ : E) ⊗ (X.Xᘁ : E)) ◁ pairProjector X Y ≫ pairEvaluation X Y := by
  simp only [pairProjector, comp_whiskerRight, Category.assoc]
  rw [averageRight_pairing (pairEvaluation X Y) (pairRightFst_pairing X Y)
      (pairRightSnd_pairing X Y), ← whisker_exchange_assoc,
    averageLeft_pairing (pairEvaluation X Y) (pairLeftFst_pairing X Y) (pairLeftSnd_pairing X Y),
    ← whiskerLeft_comp_assoc, averageRight_averageLeft]

omit [BraidedCategory E] [IsCommMonObj A] [IsCommMonObj B] in
/-- The comparison of duals turns the evaluation into the product of the evaluations. -/
theorem rightDualTensorIso_inv_evaluation :
    (rightDualTensorIso X.X Y.X).inv ▷ (X.X ⊗ Y.X) ≫ ε_ (X.X ⊗ Y.X) ((X.X ⊗ Y.X)ᘁ : E) =
      pairEvaluation X Y := by
  rw [← cancel_epi ((rightDualTensorIso X.X Y.X).hom ▷ (X.X ⊗ Y.X)), hom_inv_whiskerRight_assoc]
  exact (rightDualIso_hom_whiskerRight_evaluation _ _).symm

/-- The comparison of duals turns the dual of the idempotent into the idempotent. -/
theorem rightDualTensorIso_inv_pairProjector :
    (rightDualTensorIso X.X Y.X).inv ≫ rightAdjointMate (X := X.X ⊗ Y.X) (pairProjector X Y) =
      pairProjector (pairDual Y) (pairDual X) ≫ (rightDualTensorIso X.X Y.X).inv := by
  refine dual_ext ?_
  simp only [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation]
  rw [← whisker_exchange_assoc, rightDualTensorIso_inv_evaluation, pairProjector_pairing]

/-- The comparison of duals respects the action of `A`. -/
theorem rightDualTensorIso_inv_pairLeft :
    A ◁ (rightDualTensorIso X.X Y.X).inv ≫ pairDualLeft (pairBimod X Y) =
      pairLeftSnd (pairDual Y) (pairDual X) ≫ (rightDualTensorIso X.X Y.X).inv := by
  refine dual_ext ?_
  simp only [comp_whiskerRight, Category.assoc, pairDualLeft, dualCurry_evaluation,
    rightDualTensorIso_inv_evaluation, pairLeftSnd_pairing]
  rw [← comp_whiskerRight_assoc (A ◁ (rightDualTensorIso X.X Y.X).inv), braiding_naturality_right,
    comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    rightDualTensorIso_inv_evaluation]

/-- The comparison of duals respects the action of `B`. -/
theorem rightDualTensorIso_inv_pairRight :
    (rightDualTensorIso X.X Y.X).inv ▷ B ≫ pairDualRight (pairBimod X Y) =
      pairRightFst (pairDual Y) (pairDual X) ≫ (rightDualTensorIso X.X Y.X).inv := by
  refine dual_ext ?_
  simp only [comp_whiskerRight, Category.assoc, pairDualRight, dualCurry_evaluation,
    rightDualTensorIso_inv_evaluation, pairRightFst_pairing]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    rightDualTensorIso_inv_evaluation, MonoidalCategory.whiskerLeft_comp, Category.assoc]

variable [IsIdempotentComplete E] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)

/-- The projection, as a map of bimodules for the outer actions. -/
noncomputable def projHom : pairBimod X Y ⟶ tensor hA hB X Y where
  hom := proj hA hB X Y
  left_act_hom := (proj_actLeft hA hB X Y).symm
  right_act_hom := (proj_actRight hA hB X Y).symm

/-- The comparison from the dual of a product to the product of duals induced by that of `E`. -/
noncomputable def dualTensorHom :
    pairDual (tensor hA hB X Y) ⟶ tensor hA hB (pairDual Y) (pairDual X) where
  hom := (mateHom (projHom X Y hA hB)).hom ≫ (rightDualTensorIso X.X Y.X).hom ≫
    proj hA hB (pairDual Y) (pairDual X)
  left_act_hom := by
    have h := (mateHom (projHom X Y hA hB)).left_act_hom
    have e : pairDualLeft (pairBimod X Y) ≫ (rightDualTensorIso X.X Y.X).hom =
        A ◁ (rightDualTensorIso X.X Y.X).hom ≫ pairLeftSnd (pairDual Y) (pairDual X) := by
      rw [← cancel_epi (A ◁ (rightDualTensorIso X.X Y.X).inv),
        reassoc_of% (rightDualTensorIso_inv_pairLeft X Y), Iso.inv_hom_id,
        whiskerLeft_inv_hom_assoc]
      exact Category.comp_id _
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% h]
    change _ ≫ pairDualLeft (pairBimod X Y) ≫ _ = _
    rw [reassoc_of% e, proj_actLeft, (proj_balanced hA hB (pairDual Y) (pairDual X)).1]
  right_act_hom := by
    have h := (mateHom (projHom X Y hA hB)).right_act_hom
    have e : pairDualRight (pairBimod X Y) ≫ (rightDualTensorIso X.X Y.X).hom =
        (rightDualTensorIso X.X Y.X).hom ▷ B ≫ pairRightFst (pairDual Y) (pairDual X) := by
      rw [← cancel_epi ((rightDualTensorIso X.X Y.X).inv ▷ B),
        reassoc_of% (rightDualTensorIso_inv_pairRight X Y), Iso.inv_hom_id,
        inv_hom_whiskerRight_assoc]
      exact Category.comp_id _
    simp only [comp_whiskerRight, Category.assoc]
    rw [reassoc_of% h]
    change _ ≫ pairDualRight (pairBimod X Y) ≫ _ = _
    rw [reassoc_of% e, proj_actRight, (proj_balanced hA hB (pairDual Y) (pairDual X)).2]

variable (P Q : BimodulesOverPair hA hB)

/-- The mate of a map of bimodules is the mate of the underlying morphism. -/
theorem rightAdjointMate_underlying {P Q : BimodulesOverPair hA hB} (f : P ⟶ Q) :
    (bimod hA hB).map (fᘁ) = mateHom ((bimod hA hB).map f) := by
  let g : pairDual ((bimod hA hB).obj Q) ⟶ pairDual ((bimod hA hB).obj P) := (bimod hA hB).map (fᘁ)
  change g = _
  apply Bimod.hom_ext
  refine dual_ext ?_
  have h := congrArg (fun t => proj hA hB (pairDual ((bimod hA hB).obj Q)) ((bimod hA hB).obj P) ≫
    Bimod.Hom.hom t ≫ (ε[A] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ E)).hom) (rightAdjointMate_comp_evaluation f)
  change proj hA hB (pairDual ((bimod hA hB).obj Q)) ((bimod hA hB).obj P) ≫
    ((tensorMap hA hB g (𝟙 ((bimod hA hB).obj P))).hom ≫
      (evalHom hA hB ((bimod hA hB).obj P)).hom) ≫ _ =
    proj hA hB (pairDual ((bimod hA hB).obj Q)) ((bimod hA hB).obj P) ≫
    ((tensorMap hA hB (𝟙 (pairDual ((bimod hA hB).obj Q))) ((bimod hA hB).map f)).hom ≫
      (evalHom hA hB ((bimod hA hB).obj Q)).hom) ≫ _ at h
  rw [Category.assoc, proj_tensorMap_assoc, Bimod.id_hom', tensorHom_id, Category.assoc,
    proj_tensorMap_assoc, Bimod.id_hom', id_tensorHom, proj_evalHom_counit,
    proj_evalHom_counit] at h
  exact h.trans (rightAdjointMate_comp_evaluation _).symm

/-- Two maps out of a dual agree when their mates agree after the projection. -/
theorem hom_ext_of_coevaluation {T S : Bimod (Mon.mk A) (Mon.mk B)} {φ ψ : pairDual T ⟶ S}
    (h : η_ T.X (T.Xᘁ : E) ≫ T.X ◁ φ.hom ≫ proj hA hB T S =
      η_ T.X (T.Xᘁ : E) ≫ T.X ◁ ψ.hom ≫ proj hA hB T S) : φ = ψ := by
  have hc : ∀ χ : pairDual T ⟶ S, (η_ T.X (T.Xᘁ : E) ≫ T.X ◁ χ.hom) ≫ pairProjector T S =
      η_ T.X (T.Xᘁ : E) ≫ T.X ◁ χ.hom := by
    intro χ
    have n : (𝟙 T : T ⟶ T).hom ⊗ₘ χ.hom = T.X ◁ χ.hom := by
      rw [Bimod.id_hom', id_tensorHom]
    refine comp_pairProjector _ _ hA hB _ ?_ ?_
    · rw [← n, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
        ← pairLeftFst_natural (𝟙 T) χ, ← pairLeftSnd_natural (𝟙 T) χ,
        reassoc_of% (coevaluation_cobalanced_left T)]
    · rw [← n, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
        ← pairRightFst_natural (𝟙 T) χ, ← pairRightSnd_natural (𝟙 T) χ,
        reassoc_of% (coevaluation_cobalanced_right T)]
  have h' := congrArg (· ≫ incl hA hB T S) h
  simp only [Category.assoc, proj_incl] at h'
  have hp : η_ T.X (T.Xᘁ : E) ≫ T.X ◁ φ.hom = η_ T.X (T.Xᘁ : E) ≫ T.X ◁ ψ.hom := by
    rw [← hc φ, ← hc ψ, Category.assoc, Category.assoc, h']
  have key : ∀ χ : pairDual T ⟶ S, χ.hom = (ρ_ (T.Xᘁ : E)).inv ≫
      (T.Xᘁ : E) ◁ (η_ T.X (T.Xᘁ : E) ≫ T.X ◁ χ.hom) ≫ (α_ _ _ _).inv ≫
        ε_ T.X (T.Xᘁ : E) ▷ S.X ≫ (λ_ S.X).hom := by
    intro χ
    symm
    calc _ = 𝟙 _ ⊗≫ (T.Xᘁ : E) ◁ η_ T.X (T.Xᘁ : E) ⊗≫
          (((T.Xᘁ : E) ⊗ T.X) ◁ χ.hom ≫ ε_ T.X (T.Xᘁ : E) ▷ S.X) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((T.Xᘁ : E) ◁ η_ T.X (T.Xᘁ : E) ≫ (α_ _ _ _).inv ≫
          ε_ T.X (T.Xᘁ : E) ▷ (T.Xᘁ : E)) ⊗≫ χ.hom := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation]; monoidal
  exact Bimod.hom_ext _ _ (by rw [key φ, key ψ, hp])

/-- The comparison of duals is the one induced by that of `E`. -/
theorem rightDualTensorIso_underlying :
    (bimod hA hB).map (rightDualTensorIso P Q).hom =
      dualTensorHom ((bimod hA hB).obj P) ((bimod hA hB).obj Q) hA hB := by
  let X : Bimod (Mon.mk A) (Mon.mk B) := (bimod hA hB).obj P
  let Y : Bimod (Mon.mk A) (Mon.mk B) := (bimod hA hB).obj Q
  let φ : pairDual (tensor hA hB X Y) ⟶ tensor hA hB (pairDual Y) (pairDual X) :=
    (bimod hA hB).map (rightDualTensorIso P Q).hom
  change φ = dualTensorHom X Y hA hB
  refine hom_ext_of_coevaluation hA hB ?_
  let t : X ⟶ tensor hA hB X (tensor hA hB Y (pairDual Y)) :=
    (rightUnitIso hA hB X).inv ≫ tensorMap hA hB (𝟙 X) (coevalHom hA hB Y)
  have hM : η_ (P ⊗ Q) ((P ⊗ Q)ᘁ : BimodulesOverPair hA hB) ≫
      (P ⊗ Q) ◁ (rightDualTensorIso P Q).hom =
        η_ P (Pᘁ : BimodulesOverPair hA hB) ≫
          ((ρ_ P).inv ≫ P ◁ η_ Q (Qᘁ : BimodulesOverPair hA hB)) ▷
            (Pᘁ : BimodulesOverPair hA hB) ≫ (α_ _ _ _).hom ≫
              P ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv := by
    have h := coevaluation_comp_whiskerLeft_rightDualIso_inv
      (HasRightDual.exact (X := P ⊗ Q))
      (ExactPairing.tensor (X₁ := P) (Y₁ := (Pᘁ : BimodulesOverPair hA hB)) (X₂ := Q)
        (Y₂ := (Qᘁ : BimodulesOverPair hA hB)))
    rw [← h]
    simp only [rightDualTensorIso, Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
    exact tensor_coevaluation_eq
  have h := congrArg (fun f => pairUnitElement A B ≫ Bimod.Hom.hom f) hM
  change pairUnitElement A B ≫ ((coevalHom hA hB (tensor hA hB X Y)).hom ≫
      (tensorMap hA hB (𝟙 (tensor hA hB X Y)) φ).hom) =
    pairUnitElement A B ≫ ((coevalHom hA hB X).hom ≫
      ((tensorMap hA hB t (𝟙 (pairDual X))).hom ≫
        ((assocIso hA hB X (tensor hA hB Y (pairDual Y)) (pairDual X)).hom.hom ≫
          ((tensorMap hA hB (𝟙 X) (assocIso hA hB Y (pairDual Y) (pairDual X)).hom).hom ≫
            (assocIso hA hB X Y (tensor hA hB (pairDual Y) (pairDual X))).inv.hom)))) at h
  rw [pairUnitElement_coevalHom_assoc, proj_tensorMap, Bimod.id_hom', id_tensorHom,
    pairUnitElement_coevalHom_assoc, proj_tensorMap_assoc, Bimod.id_hom', tensorHom_id] at h
  rw [h]
  have ht : t.hom = (ρ_ X.X).inv ≫ X.X ◁ η_ Y.X (Y.Xᘁ : E) ≫
      X.X ◁ proj hA hB Y (pairDual Y) ≫ proj hA hB X (tensor hA hB Y (pairDual Y)) := by
    change ((ρ_ X.X).inv ≫ X.X ◁ pairUnitElement A B ≫ proj hA hB X (pairUnit A B)) ≫
      (tensorMap hA hB (𝟙 X) (coevalHom hA hB Y)).hom = _
    rw [Category.assoc, Category.assoc, proj_tensorMap, Bimod.id_hom', id_tensorHom,
      ← whiskerLeft_comp_assoc, pairUnitElement_coevalHom, whiskerLeft_comp_assoc]
  rw [ht]
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% (proj_assocIso hA hB X (tensor hA hB Y (pairDual Y)) (pairDual X)),
    proj_tensorMap_assoc, Bimod.id_hom', id_tensorHom,
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc X.X (proj hA hB _ _),
    ← whiskerLeft_comp_assoc X.X (proj hA hB Y (pairDual Y) ▷ _),
    proj_assocIso hA hB Y (pairDual Y) (pairDual X),
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, proj_assocIso_inv]
  symm
  calc η_ (tensor hA hB X Y).X ((tensor hA hB X Y).Xᘁ : E) ≫
        (tensor hA hB X Y).X ◁ ((mateHom (projHom X Y hA hB)).hom ≫
          (rightDualTensorIso X.X Y.X).hom ≫ proj hA hB (pairDual Y) (pairDual X)) ≫
            proj hA hB (tensor hA hB X Y) (tensor hA hB (pairDual Y) (pairDual X))
      = (η_ (X.X ⊗ Y.X) ((X.X ⊗ Y.X)ᘁ : E) ≫ (X.X ⊗ Y.X) ◁ (rightDualTensorIso X.X Y.X).hom) ≫
          proj hA hB X Y ▷ ((Y.Xᘁ : E) ⊗ (X.Xᘁ : E)) ≫
            (tensor hA hB X Y).X ◁ proj hA hB (pairDual Y) (pairDual X) ≫
              proj hA hB (tensor hA hB X Y) (tensor hA hB (pairDual Y) (pairDual X)) := by
        change η_ _ _ ≫ (tensor hA hB X Y).X ◁ (rightAdjointMate (X := X.X ⊗ Y.X)
          (proj hA hB X Y) ≫ _) ≫ _ = _
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [reassoc_of% (coevaluation_comp_rightAdjointMate (X := X.X ⊗ Y.X) (proj hA hB X Y)),
          whisker_exchange_assoc]
    _ = _ := by
        have hE := coevaluation_comp_whiskerLeft_rightDualIso_inv
          (HasRightDual.exact (X := X.X ⊗ Y.X))
          (ExactPairing.tensor (X₁ := X.X) (Y₁ := (X.Xᘁ : E)) (X₂ := Y.X) (Y₂ := (Y.Xᘁ : E)))
        rw [← hE]
        simp only [rightDualTensorIso, Category.assoc, whiskerLeft_inv_hom_assoc]
        rw [ExactPairing.tensor_coevaluation, ← whisker_exchange_assoc]
        monoidal

/-- The mate of the inclusion, followed by the comparison, is the projection. -/
theorem incl_rightAdjointMate :
    rightAdjointMate (X := (tensor hA hB X Y).X) (incl hA hB X Y) ≫
        (dualTensorHom X Y hA hB).hom =
      (rightDualTensorIso X.X Y.X).hom ≫ proj hA hB (pairDual Y) (pairDual X) := by
  change rightAdjointMate (X := (tensor hA hB X Y).X) (incl hA hB X Y) ≫
    rightAdjointMate (X := X.X ⊗ Y.X) (proj hA hB X Y) ≫ _ = _
  have h : rightAdjointMate (X := X.X ⊗ Y.X) (pairProjector X Y) =
      (rightDualTensorIso X.X Y.X).hom ≫ pairProjector (pairDual Y) (pairDual X) ≫
        (rightDualTensorIso X.X Y.X).inv := by
    rw [← rightDualTensorIso_inv_pairProjector, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, ← comp_rightAdjointMate, proj_incl, h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, pairProjector_proj]

end DefectTQFT.BimodulesOverPair
