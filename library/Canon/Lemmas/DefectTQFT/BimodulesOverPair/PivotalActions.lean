/-
The pivotal isomorphisms and the actions on duals of bimodules over a pair.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Averaging
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.DualActions
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.TensorCat.SymmetricFrobenius

/-!
# The pivotal isomorphism as a map of bimodules

For commutative symmetric Frobenius algebras `A` and `B` of a pivotal braided category the
pivotal evaluation of an `A`–`B`-bimodule is balanced, so its pivotal isomorphism is an
isomorphism to the bimodule of the double dual.

* `DefectTQFT.pivotalEvaluation_balanced`: balancedness.
* `DefectTQFT.pivotalBimodIso`: the isomorphism.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory PivotalCategoryB TensorCat

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [RightRigidCategory E]
  [PivotalCategoryB E]

/-- The evaluation `X ⊗ Xᘁ ⟶ 𝟙` of the pivotal structure. -/
abbrev pivotalEvaluation (X : E) : X ⊗ (Xᘁ : E) ⟶ 𝟙_ E :=
  (pivotalIso X).hom ▷ (Xᘁ : E) ≫ ε_ (Xᘁ : E) ((Xᘁ : E)ᘁ : E)

/-- The pivotal evaluation is natural. -/
@[reassoc]
theorem pivotalEvaluation_natural {X Y : E} (f : X ⟶ Y) :
    f ▷ (Yᘁ : E) ≫ pivotalEvaluation Y = X ◁ fᘁ ≫ pivotalEvaluation X := by
  rw [← comp_whiskerRight_assoc, pivotalIso_naturality, comp_whiskerRight_assoc,
    rightAdjointMate_comp_evaluation, whisker_exchange_assoc]

/-- The form of a symmetric algebra, read through the pivotal evaluation. -/
theorem pairingMapPivotal_evaluation (A : E) [MonObj A] (e : A ⟶ 𝟙_ E) :
    A ◁ pairingMapPivotal A e ≫ pivotalEvaluation A = μ[A] ≫ e := by
  let _ := leftDualPairing A
  change A ◁ ((λ_ A).inv ≫ η_ (Aᘁ : E) A ▷ A ≫ (α_ _ _ _).hom ≫ (Aᘁ : E) ◁ (μ[A] ≫ e) ≫
    (ρ_ (Aᘁ : E)).hom) ≫ ε_ (Aᘁ : E) A = _
  calc _ = 𝟙 _ ⊗≫ (A ◁ η_ (Aᘁ : E) A) ▷ A ⊗≫
        ((A ⊗ (Aᘁ : E)) ◁ (μ[A] ≫ e) ≫ ε_ (Aᘁ : E) A ▷ 𝟙_ E) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ η_ (Aᘁ : E) A ≫ (α_ _ _ _).inv ≫ ε_ (Aᘁ : E) A ▷ A) ▷ A ⊗≫
        (μ[A] ≫ e) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation]; monoidal

variable [BraidedCategory E]

section Twist

variable {A : E} [FrobeniusObj A]

omit [PivotalCategoryB E] [BraidedCategory E] in
/-- The morphism of the form to the dual is a split epimorphism. -/
theorem isSplitEpi_pairingMapRight : IsSplitEpi (pairingMapRight A ε[A]) := by
  let ψ : (Aᘁ : E) ⟶ A := (ρ_ (Aᘁ : E)).inv ≫ (Aᘁ : E) ◁ (η[A] ≫ Δ[A]) ≫
    (α_ (Aᘁ : E) A A).inv ≫ ε_ A (Aᘁ : E) ▷ A ≫ (λ_ A).hom
  refine IsSplitEpi.mk' ⟨ψ, dual_ext ?_⟩
  have hr : (λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫
      (ρ_ A).hom = 𝟙 A := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      reassoc_of% (copairing_mul_right (A := A)), ComonObj.comul_counit_assoc, Iso.inv_hom_id]
  rw [comp_whiskerRight_assoc]
  change ψ ▷ A ≫ dualCurry (μ[A] ≫ ε[A]) ▷ A ≫ _ = _
  rw [dualCurry_evaluation, id_whiskerRight, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ (Aᘁ : E) ◁ (η[A] ≫ Δ[A]) ▷ A ⊗≫
        (ε_ A (Aᘁ : E) ▷ (A ⊗ A) ≫ 𝟙_ E ◁ (μ[A] ≫ ε[A])) ⊗≫ 𝟙 _ := by
        simp only [ψ, comp_whiskerRight]; monoidal
    _ = (Aᘁ : E) ◁ ((λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫
        (ρ_ A).hom) ≫ ε_ A (Aᘁ : E) := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hr, MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable [IsCommMonObj A] (sA : IsDeltaSeparableSymmetric A)

include sA in
/-- For a commutative symmetric algebra the braiding turns the evaluation into the pivotal one. -/
theorem braiding_evaluation :
    (β_ A (Aᘁ : E)).hom ≫ ε_ A (Aᘁ : E) = pivotalEvaluation A := by
  have := isSplitEpi_pairingMapRight (A := A)
  have : Epi (A ◁ pairingMapRight A ε[A]) :=
    inferInstanceAs (Epi ((tensorLeft A).map (pairingMapRight A ε[A])))
  rw [← cancel_epi (A ◁ pairingMapRight A ε[A]), braiding_naturality_right_assoc]
  conv_rhs => rw [sA.symmetric, pairingMapPivotal_evaluation]
  change (β_ A A).hom ≫ dualCurry (μ[A] ≫ ε[A]) ▷ A ≫ _ = _
  rw [dualCurry_evaluation, IsCommMonObj.mul_comm_assoc]

include sA in
/-- For a commutative symmetric algebra the braiding turns the pivotal evaluation into the
evaluation. -/
theorem braiding_pivotalEvaluation :
    (β_ (Aᘁ : E) A).hom ≫ pivotalEvaluation A = ε_ A (Aᘁ : E) := by
  have := isSplitEpi_pairingMapRight (A := A)
  have : Epi (pairingMapRight A ε[A] ▷ A) :=
    inferInstanceAs (Epi ((tensorRight A).map (pairingMapRight A ε[A])))
  rw [← cancel_epi (pairingMapRight A ε[A] ▷ A), braiding_naturality_left_assoc]
  conv_lhs => rw [sA.symmetric, pairingMapPivotal_evaluation, IsCommMonObj.mul_comm_assoc]
  change _ = dualCurry (μ[A] ≫ ε[A]) ▷ A ≫ _
  rw [dualCurry_evaluation]

end Twist

variable {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A] [IsCommMonObj B]
  (sA : IsDeltaSeparableSymmetric A) (sB : IsDeltaSeparableSymmetric B)
  (X : Bimod (Mon.mk A) (Mon.mk B))

include sA sB in
/-- The pivotal evaluation is balanced. -/
theorem pivotalEvaluation_balanced :
    IsBalancedOverPair X (pairDual X) (pivotalEvaluation X.X) := by
  constructor
  · let ξ : (X.Xᘁ : E) ⟶ (X.Xᘁ : E) ⊗ (Aᘁ : E) :=
      rightAdjointMate (X := A ⊗ X.X) X.actLeft ≫ (rightDualTensorIso A X.X).hom
    let ρ' : (X.Xᘁ : E) ⊗ A ⟶ (X.Xᘁ : E) := ξ ▷ A ≫ (α_ _ _ _).hom ≫
      (X.Xᘁ : E) ◁ ε_ A (Aᘁ : E) ≫ (ρ_ (X.Xᘁ : E)).hom
    have hξ : ξ ▷ (A ⊗ X.X) ≫ ε_ (A ⊗ X.X) ((X.Xᘁ : E) ⊗ (Aᘁ : E)) =
        (X.Xᘁ : E) ◁ X.actLeft ≫ ε_ X.X (X.Xᘁ : E) := by
      simp only [ξ, rightDualTensorIso, comp_whiskerRight, Category.assoc]
      rw [rightDualIso_hom_whiskerRight_evaluation, rightAdjointMate_comp_evaluation]
    have hd : pairDualLeft X = (β_ A (X.Xᘁ : E)).hom ≫ ρ' := by
      refine dual_ext ?_
      rw [pairDualLeft, dualCurry_evaluation, comp_whiskerRight_assoc, ← hξ,
        ExactPairing.tensor_evaluation]
      simp only [ρ']
      monoidal
    have he : X.actLeft ▷ (X.Xᘁ : E) ≫ pivotalEvaluation X.X = (A ⊗ X.X) ◁ ξ ≫
        (α_ _ _ _).hom ≫ A ◁ ((α_ _ _ _).inv ≫ pivotalEvaluation X.X ▷ (Aᘁ : E) ≫
          (λ_ (Aᘁ : E)).hom) ≫ pivotalEvaluation A := by
      rw [pivotalEvaluation_natural (X := A ⊗ X.X) X.actLeft]
      have h := leftDualPairing_tensor_evaluation A X.X
      simp only [leftDualPairing_evaluation] at h
      rw [show rightAdjointMate (X := A ⊗ X.X) X.actLeft = ξ ≫ (rightDualTensorIso A X.X).inv by
        simp [ξ], whiskerLeft_comp_assoc, h]
      congr 1
      let _ := leftDualPairing A
      let _ := leftDualPairing X.X
      rw [ExactPairing.tensor_evaluation]
      change _ = (α_ _ _ _).hom ≫ A ◁ ((α_ _ _ _).inv ≫ ε_ (X.Xᘁ : E) X.X ▷ (Aᘁ : E) ≫
        (λ_ (Aᘁ : E)).hom) ≫ ε_ (Aᘁ : E) A
      monoidal
    simp only [pairLeftFst, pairLeftSnd, Category.assoc]
    rw [he, hd, ← braiding_evaluation sA]
    calc _ = 𝟙 _ ⊗≫ (A ◁ (X.X ◁ ξ ≫ (α_ _ _ _).inv ≫ pivotalEvaluation X.X ▷ (Aᘁ : E) ≫
          (λ_ (Aᘁ : E)).hom) ≫ (β_ A (Aᘁ : E)).hom) ⊗≫ ε_ A (Aᘁ : E) := by monoidal
      _ = 𝟙 _ ⊗≫ (β_ A (X.X ⊗ (X.Xᘁ : E))).hom ⊗≫ X.X ◁ ξ ▷ A ⊗≫
          (pivotalEvaluation X.X ▷ ((Aᘁ : E) ⊗ A) ≫ 𝟙_ E ◁ ε_ A (Aᘁ : E)) ⊗≫ 𝟙 _ := by
          rw [braiding_naturality_right]; monoidal
      _ = _ := by
          rw [← whisker_exchange, braiding_tensor_right_hom]; simp only [ρ']; monoidal
  · let ξ : (X.Xᘁ : E) ⟶ (Bᘁ : E) ⊗ (X.Xᘁ : E) :=
      rightAdjointMate (X := X.X ⊗ B) X.actRight ≫ (rightDualTensorIso X.X B).hom
    have hξ : ξ ▷ (X.X ⊗ B) ≫ ε_ (X.X ⊗ B) ((Bᘁ : E) ⊗ (X.Xᘁ : E)) =
        (X.Xᘁ : E) ◁ X.actRight ≫ ε_ X.X (X.Xᘁ : E) := by
      simp only [ξ, rightDualTensorIso, comp_whiskerRight, Category.assoc]
      rw [rightDualIso_hom_whiskerRight_evaluation, rightAdjointMate_comp_evaluation]
    have hd : pairDualRight X = (β_ (X.Xᘁ : E) B).hom ≫ B ◁ ξ ≫ (α_ _ _ _).inv ≫
        pivotalEvaluation B ▷ (X.Xᘁ : E) ≫ (λ_ (X.Xᘁ : E)).hom := by
      refine dual_ext ?_
      rw [pairDualRight, dualCurry_evaluation, ← hξ, ExactPairing.tensor_evaluation]
      symm
      calc _ = 𝟙 _ ⊗≫ ((β_ (X.Xᘁ : E) B).hom ≫ B ◁ ξ) ▷ X.X ⊗≫
            (pivotalEvaluation B ▷ ((X.Xᘁ : E) ⊗ X.X) ≫ 𝟙_ E ◁ ε_ X.X (X.Xᘁ : E)) ⊗≫ 𝟙 _ := by
            monoidal
        _ = 𝟙 _ ⊗≫ (ξ ▷ B ≫ (β_ ((Bᘁ : E) ⊗ (X.Xᘁ : E)) B).hom) ▷ X.X ⊗≫
            B ◁ (Bᘁ : E) ◁ ε_ X.X (X.Xᘁ : E) ⊗≫ pivotalEvaluation B := by
            rw [← whisker_exchange, braiding_naturality_left]; monoidal
        _ = 𝟙 _ ⊗≫ ξ ▷ B ▷ X.X ⊗≫ (Bᘁ : E) ◁ ((β_ (X.Xᘁ : E) B).hom ▷ X.X) ⊗≫
            ((β_ (Bᘁ : E) B).hom ▷ ((X.Xᘁ : E) ⊗ X.X) ≫
              (B ⊗ (Bᘁ : E)) ◁ ε_ X.X (X.Xᘁ : E)) ⊗≫ pivotalEvaluation B := by
            rw [braiding_tensor_left_hom]; monoidal
        _ = 𝟙 _ ⊗≫ ξ ▷ (B ⊗ X.X) ⊗≫ (Bᘁ : E) ◁ ((β_ (X.Xᘁ : E) B).hom ▷ X.X ≫
            (α_ _ _ _).hom ≫ B ◁ ε_ X.X (X.Xᘁ : E)) ⊗≫
              ((β_ (Bᘁ : E) B).hom ≫ pivotalEvaluation B) := by
            rw [← whisker_exchange]; monoidal
        _ = 𝟙 _ ⊗≫ ξ ▷ (B ⊗ X.X) ⊗≫ (Bᘁ : E) ◁ ((X.Xᘁ : E) ◁ (β_ X.X B).inv ≫
            (α_ _ _ _).inv ≫ ε_ X.X (X.Xᘁ : E) ▷ B) ⊗≫ ε_ B (Bᘁ : E) := by
            rw [braiding_pivotalEvaluation sB]
            have h : (β_ (X.Xᘁ : E) B).hom ▷ X.X ≫ (α_ B (X.Xᘁ : E) X.X).hom ≫
                B ◁ ε_ X.X (X.Xᘁ : E) =
                (α_ (X.Xᘁ : E) B X.X).hom ≫ (X.Xᘁ : E) ◁ (β_ X.X B).inv ≫
                  (α_ (X.Xᘁ : E) X.X B).inv ≫ ε_ X.X (X.Xᘁ : E) ▷ B ≫ (β_ (𝟙_ E) B).hom := by
              rw [braiding_naturality_left, braiding_tensor_left_hom]
              simp only [Category.assoc, Iso.inv_hom_id_assoc]
              rw [whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc]
            rw [h, braiding_tensorUnit_left]; monoidal
        _ = 𝟙 _ ⊗≫ (ξ ▷ (B ⊗ X.X) ≫ ((Bᘁ : E) ⊗ (X.Xᘁ : E)) ◁ (β_ X.X B).inv) ⊗≫
            (Bᘁ : E) ◁ ε_ X.X (X.Xᘁ : E) ▷ B ⊗≫ ε_ B (Bᘁ : E) := by monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    have he : X.actRight ▷ (X.Xᘁ : E) ≫ pivotalEvaluation X.X = (X.X ⊗ B) ◁ ξ ≫
        (α_ _ _ _).hom ≫ X.X ◁ ((α_ _ _ _).inv ≫ pivotalEvaluation B ▷ (X.Xᘁ : E) ≫
          (λ_ (X.Xᘁ : E)).hom) ≫ pivotalEvaluation X.X := by
      rw [pivotalEvaluation_natural (X := X.X ⊗ B) X.actRight]
      have h := leftDualPairing_tensor_evaluation X.X B
      simp only [leftDualPairing_evaluation] at h
      rw [show rightAdjointMate (X := X.X ⊗ B) X.actRight = ξ ≫ (rightDualTensorIso X.X B).inv by
        simp [ξ], whiskerLeft_comp_assoc, h]
      congr 1
      let _ := leftDualPairing B
      let _ := leftDualPairing X.X
      rw [ExactPairing.tensor_evaluation]
      change _ = (α_ _ _ _).hom ≫ X.X ◁ ((α_ _ _ _).inv ≫ ε_ (Bᘁ : E) B ▷ (X.Xᘁ : E) ≫
        (λ_ (X.Xᘁ : E)).hom) ≫ ε_ (X.Xᘁ : E) X.X
      monoidal
    simp only [pairRightFst, pairRightSnd, Category.assoc]
    rw [he, hd]
    monoidal

/-- The pivotal isomorphism, from a bimodule to the double dual bimodule. -/
def pivotalBimodIso : X ≅ pairDual (pairDual X) :=
  Bimod.isoOfIso (pivotalIso X.X)
    (by
      refine dual_ext ?_
      change (X.actLeft ≫ (pivotalIso X.X).hom) ▷ (X.Xᘁ : E) ≫ _ =
        (A ◁ (pivotalIso X.X).hom ≫ pairDualLeft (pairDual X)) ▷ (X.Xᘁ : E) ≫ _
      simp only [pairDualLeft, comp_whiskerRight, Category.assoc, dualCurry_evaluation]
      rw [← comp_whiskerRight_assoc (A ◁ (pivotalIso X.X).hom), braiding_naturality_right,
        comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc]
      have h := (pivotalEvaluation_balanced sA sB X).1
      simp only [pairLeftFst, pairLeftSnd, Category.assoc, cancel_epi] at h
      exact h)
    (by
      refine dual_ext ?_
      change (X.actRight ≫ (pivotalIso X.X).hom) ▷ (X.Xᘁ : E) ≫ _ =
        ((pivotalIso X.X).hom ▷ B ≫ pairDualRight (pairDual X)) ▷ (X.Xᘁ : E) ≫ _
      simp only [pairDualRight, comp_whiskerRight, Category.assoc, dualCurry_evaluation]
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc]
      have h := (pivotalEvaluation_balanced sA sB X).2
      simp only [pairRightFst, pairRightSnd, Category.assoc, cancel_epi, pairDualRight,
        pivotalEvaluation] at h
      rw [← h, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc])

end DefectTQFT
