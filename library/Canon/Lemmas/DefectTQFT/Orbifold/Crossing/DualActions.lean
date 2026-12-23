/-
The two dual actions on a dual object.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleAverage
import Canon.Lemmas.Pivotal.Ribbon

/-!
# The two dual actions

For a ribbon twist the dual of a right action pairs through the evaluation like the action after
a crossing, the dual of a left action likewise through the twisted evaluation, and the two make a
bimodule of the dual object.

## Main results

* `DefectTQFT.evaluation_hom_ext`, `evaluationTwisted_hom_ext`: maps into a dual agree when their
  pairings do.
* `DefectTQFT.dualActRight_evaluation`, `dualActLeft_evaluationTwisted`.
* `DefectTQFT.dualActRight_mul`, `dualActRight_one`, `dualActLeft_one`,
  `dualActRight_dualActLeft`: the dual object is a bimodule.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {A B X Z : C}

/-- Maps into a dual agree when they pair alike. -/
theorem evaluation_hom_ext {f g : Z ⟶ (Xᘁ : C)}
    (h : f ▷ X ≫ ε_ X (Xᘁ : C) = g ▷ X ≫ ε_ X (Xᘁ : C)) : f = g := by
  have key : ∀ f : Z ⟶ (Xᘁ : C), f = (ρ_ Z).inv ≫ Z ◁ η_ X (Xᘁ : C) ≫ (α_ Z X (Xᘁ : C)).inv ≫
      (f ▷ X ≫ ε_ X (Xᘁ : C)) ▷ (Xᘁ : C) ≫ (λ_ (Xᘁ : C)).hom := fun f => by
    symm
    calc
      _ = 𝟙 Z ⊗≫ (Z ◁ η_ X (Xᘁ : C) ≫ f ▷ (X ⊗ (Xᘁ : C))) ⊗≫
          ε_ X (Xᘁ : C) ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 Z ⊗≫ f ⊗≫ ((Xᘁ : C) ◁ η_ X (Xᘁ : C) ≫ (α_ (Xᘁ : C) X (Xᘁ : C)).inv ≫
          ε_ X (Xᘁ : C) ▷ (Xᘁ : C)) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation]; monoidal
  rw [key f, key g, h]

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Maps into a dual agree when they pair alike through the twisted evaluation. -/
theorem evaluationTwisted_hom_ext (hθ : TensorCat.IsRibbon θ) {f g : Z ⟶ (Xᘁ : C)}
    (h : X ◁ f ≫ evaluationTwisted θ X = X ◁ g ≫ evaluationTwisted θ X) : f = g := by
  have key : ∀ f : Z ⟶ (Xᘁ : C), f = (λ_ Z).inv ≫ TensorCat.coevaluationTwisted θ X ▷ Z ≫
      (α_ (Xᘁ : C) X Z).hom ≫ (Xᘁ : C) ◁ (X ◁ f ≫ evaluationTwisted θ X) ≫
        (ρ_ (Xᘁ : C)).hom := fun f => by
    symm
    calc
      _ = 𝟙 Z ⊗≫ (TensorCat.coevaluationTwisted θ X ▷ Z ≫ ((Xᘁ : C) ⊗ X) ◁ f) ⊗≫
          (Xᘁ : C) ◁ evaluationTwisted θ X ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 Z ⊗≫ f ⊗≫ (TensorCat.coevaluationTwisted θ X ▷ (Xᘁ : C) ≫
          (α_ (Xᘁ : C) X (Xᘁ : C)).hom ≫ (Xᘁ : C) ◁ evaluationTwisted θ X) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [twisted_zigzag' hθ]; monoidal
  rw [key f, key g, h]

/-- The twisted evaluation pairs the dual action with the action. -/
theorem dualActRight_evaluationTwisted (hθ : TensorCat.IsRibbon θ) (r : X ⊗ A ⟶ X) :
    X ◁ dualActRight θ r ≫ evaluationTwisted θ X =
      (α_ X A (Xᘁ : C)).inv ≫ r ▷ (Xᘁ : C) ≫ evaluationTwisted θ X := by
  unfold dualActRight
  calc
    _ = 𝟙 _ ⊗≫ X ◁ TensorCat.coevaluationTwisted θ X ▷ (A ⊗ (Xᘁ : C)) ⊗≫
        (X ⊗ (Xᘁ : C)) ◁ (r ▷ (Xᘁ : C)) ⊗≫
        ((X ⊗ (Xᘁ : C)) ◁ evaluationTwisted θ X ≫ evaluationTwisted θ X ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ TensorCat.coevaluationTwisted θ X ▷ (A ⊗ (Xᘁ : C)) ⊗≫
        ((X ⊗ (Xᘁ : C)) ◁ (r ▷ (Xᘁ : C)) ≫ evaluationTwisted θ X ▷ (X ⊗ (Xᘁ : C))) ⊗≫
          evaluationTwisted θ X ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ TensorCat.coevaluationTwisted θ X ≫ (α_ X (Xᘁ : C) X).inv ≫
          evaluationTwisted θ X ▷ X) ▷ (A ⊗ (Xᘁ : C)) ⊗≫ r ▷ (Xᘁ : C) ≫
          evaluationTwisted θ X := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [twisted_zigzag hθ]; monoidal

/-- The evaluation through the twisted one. -/
theorem evaluation_eq_evaluationTwisted (X : C) :
    ε_ X (Xᘁ : C) =
      (β_ X (Xᘁ : C)).inv ≫ θ.inv.app X ▷ (Xᘁ : C) ≫ evaluationTwisted θ X := by
  simp [evaluationTwisted]

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] in
/-- Maps pass an automorphism of the identity. -/
theorem comp_twist {Y : C} (f : X ⟶ Y) : f ≫ θ.hom.app Y = θ.hom.app X ≫ f :=
  θ.hom.naturality f

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] in
/-- Maps pass the inverse of an automorphism of the identity. -/
theorem comp_twist_inv {Y : C} (f : X ⟶ Y) : f ≫ θ.inv.app Y = θ.inv.app X ≫ f :=
  θ.inv.naturality f

/-- The twist of a product after the inverse twist of the first factor. -/
theorem twistInv_whiskerRight_twist (hθ : TensorCat.IsRibbon θ) (X A : C) :
    θ.inv.app X ▷ A ≫ θ.hom.app (X ⊗ A) =
      (β_ X A).hom ≫ θ.hom.app A ▷ X ≫ (β_ A X).hom := by
  have key : ∀ (a a' : X ⟶ X) (b : A ⟶ A), a' ≫ a = 𝟙 X →
      a' ▷ A ≫ (β_ X A).hom ≫ (β_ A X).hom ≫ (a ⊗ₘ b) =
        (β_ X A).hom ≫ b ▷ X ≫ (β_ A X).hom := fun a a' b h => by
    rw [MonoidalCategory.tensorHom_def, braiding_naturality_left_assoc,
      braiding_naturality_right_assoc, ← comp_whiskerRight_assoc, h, id_whiskerRight,
      Category.id_comp, ← braiding_naturality_left]
  exact (congrArg (θ.inv.app X ▷ A ≫ ·) (hθ.1 X A)).trans (key _ _ _ (θ.inv_hom_id_app X))

/-- The evaluation pairs a dual right action with the action after a twisted crossing. -/
theorem dualActRight_evaluation (hθ : TensorCat.IsRibbon θ) (r : X ⊗ A ⟶ X) :
    dualActRight θ r ▷ X ≫ ε_ X (Xᘁ : C) =
      (α_ A (Xᘁ : C) X).hom ≫ θ.hom.app A ▷ ((Xᘁ : C) ⊗ X) ≫ (β_ A ((Xᘁ : C) ⊗ X)).hom ≫
        (α_ (Xᘁ : C) X A).hom ≫ (Xᘁ : C) ◁ r ≫ ε_ X (Xᘁ : C) := by
  have h1 : r ▷ (Xᘁ : C) ≫ evaluationTwisted θ X =
      θ.hom.app (X ⊗ A) ▷ (Xᘁ : C) ≫ (β_ (X ⊗ A) (Xᘁ : C)).hom ≫
        (Xᘁ : C) ◁ r ≫ ε_ X (Xᘁ : C) := by
    rw [evaluationTwisted, ← comp_whiskerRight_assoc, comp_twist, comp_whiskerRight_assoc]
    dsimp only [Functor.id_obj]
    rw [braiding_naturality_left_assoc]
  have h2 : θ.inv.app X ▷ (A ⊗ (Xᘁ : C)) ≫ (α_ X A (Xᘁ : C)).inv ≫
        θ.hom.app (X ⊗ A) ▷ (Xᘁ : C) =
      (α_ X A (Xᘁ : C)).inv ≫ ((β_ X A).hom ≫ θ.hom.app A ▷ X ≫ (β_ A X).hom) ▷ (Xᘁ : C) := by
    dsimp only [Functor.id_obj]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight,
      twistInv_whiskerRight_twist hθ]
  conv_lhs => rw [evaluation_eq_evaluationTwisted (θ := θ)]
  rw [braiding_inv_naturality_left_assoc, whisker_exchange_assoc]
  dsimp only [Functor.id_obj]
  rw [dualActRight_evaluationTwisted hθ, h1, reassoc_of% h2]
  simp only [comp_whiskerRight, Category.assoc]
  have h3 : (β_ A X).hom ▷ (Xᘁ : C) ≫ (β_ (X ⊗ A) (Xᘁ : C)).hom =
      (β_ (A ⊗ X) (Xᘁ : C)).hom ≫ (Xᘁ : C) ◁ (β_ A X).hom := by
    rw [braiding_naturality_left]
  rw [reassoc_of% h3]
  calc
    _ = ((β_ X (A ⊗ (Xᘁ : C))).inv ≫ (α_ X A (Xᘁ : C)).inv ≫ (β_ X A).hom ▷ (Xᘁ : C)) ≫
        (θ.hom.app A ▷ X) ▷ (Xᘁ : C) ≫ (β_ (A ⊗ X) (Xᘁ : C)).hom ≫
          (Xᘁ : C) ◁ (β_ A X).hom ≫ (Xᘁ : C) ◁ r ≫ ε_ X (Xᘁ : C) := by
      simp only [Category.assoc]
    _ = ((α_ A (Xᘁ : C) X).hom ≫ A ◁ (β_ X (Xᘁ : C)).inv ≫ (α_ A X (Xᘁ : C)).inv) ≫
        (θ.hom.app A ▷ X) ▷ (Xᘁ : C) ≫ (β_ (A ⊗ X) (Xᘁ : C)).hom ≫
          (Xᘁ : C) ◁ (β_ A X).hom ≫ (Xᘁ : C) ◁ r ≫ ε_ X (Xᘁ : C) := by
      congr 1
      rw [BraidedCategory.braiding_tensor_right_inv]
      simp [← comp_whiskerRight]
    _ = _ := by
      simp only [Category.assoc]
      rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
        BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
      simp

/-- The twisted evaluation pairs a dual left action with the action after a crossing back. -/
theorem dualActLeft_evaluationTwisted (hθ : TensorCat.IsRibbon θ) (l : A ⊗ X ⟶ X) :
    X ◁ dualActLeft l ≫ evaluationTwisted θ X =
      (α_ X (Xᘁ : C) A).inv ≫ (β_ A (X ⊗ (Xᘁ : C))).inv ≫ θ.inv.app A ▷ (X ⊗ (Xᘁ : C)) ≫
        (α_ A X (Xᘁ : C)).inv ≫ l ▷ (Xᘁ : C) ≫ evaluationTwisted θ X := by
  have h1 : l ▷ (Xᘁ : C) ≫ evaluationTwisted θ X =
      θ.hom.app (A ⊗ X) ▷ (Xᘁ : C) ≫ (β_ (A ⊗ X) (Xᘁ : C)).hom ≫
        (Xᘁ : C) ◁ l ≫ ε_ X (Xᘁ : C) := by
    rw [evaluationTwisted, ← comp_whiskerRight_assoc, comp_twist, comp_whiskerRight_assoc]
    dsimp only [Functor.id_obj]
    rw [braiding_naturality_left_assoc]
  have h2 : θ.inv.app A ▷ (X ⊗ (Xᘁ : C)) ≫ (α_ A X (Xᘁ : C)).inv ≫
        θ.hom.app (A ⊗ X) ▷ (Xᘁ : C) =
      (α_ A X (Xᘁ : C)).inv ≫ ((β_ A X).hom ≫ θ.hom.app X ▷ A ≫ (β_ X A).hom) ▷ (Xᘁ : C) := by
    dsimp only [Functor.id_obj]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight,
      twistInv_whiskerRight_twist hθ]
  rw [h1, reassoc_of% h2, evaluationTwisted, whisker_exchange_assoc]
  dsimp only [Functor.id_obj]
  rw [braiding_naturality_right_assoc, dualActLeft_evaluation]
  simp only [comp_whiskerRight, Category.assoc]
  have h3 : (β_ X A).hom ▷ (Xᘁ : C) ≫ (β_ (A ⊗ X) (Xᘁ : C)).hom =
      (β_ (X ⊗ A) (Xᘁ : C)).hom ≫ (Xᘁ : C) ◁ (β_ X A).hom := by
    rw [braiding_naturality_left]
  rw [reassoc_of% h3]
  calc
    _ = θ.hom.app X ▷ ((Xᘁ : C) ⊗ A) ≫ (α_ X (Xᘁ : C) A).inv ≫
        (β_ X (Xᘁ : C)).hom ▷ A ≫ (α_ (Xᘁ : C) X A).hom ≫ (Xᘁ : C) ◁ (β_ X A).hom ≫
          (Xᘁ : C) ◁ l ≫ ε_ X (Xᘁ : C) := by
      rw [BraidedCategory.braiding_tensor_right_hom]
      simp
    _ = X ◁ (β_ A (Xᘁ : C)).inv ≫ (α_ X A (Xᘁ : C)).inv ≫
        (θ.hom.app X ▷ A) ▷ (Xᘁ : C) ≫ (β_ (X ⊗ A) (Xᘁ : C)).hom ≫
          (Xᘁ : C) ◁ (β_ X A).hom ≫ (Xᘁ : C) ◁ l ≫ ε_ X (Xᘁ : C) := by
      rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
        BraidedCategory.braiding_tensor_left_hom]
      simp
    _ = ((α_ X (Xᘁ : C) A).inv ≫ (β_ A (X ⊗ (Xᘁ : C))).inv ≫ (α_ A X (Xᘁ : C)).inv ≫
          (β_ A X).hom ▷ (Xᘁ : C)) ≫
        (θ.hom.app X ▷ A) ▷ (Xᘁ : C) ≫ (β_ (X ⊗ A) (Xᘁ : C)).hom ≫
          (Xᘁ : C) ◁ (β_ X A).hom ≫ (Xᘁ : C) ◁ l ≫ ε_ X (Xᘁ : C) := by
      rw [BraidedCategory.braiding_tensor_right_inv]
      simp
    _ = _ := by simp only [Category.assoc]

variable [MonObj A]

omit [BraidedCategory C] in
/-- The unit acts from the right on the dual as the identity. -/
theorem dualActLeft_one {l : A ⊗ X ⟶ X} (one_l : η[A] ▷ X ≫ l = (λ_ X).hom) :
    (Xᘁ : C) ◁ η[A] ≫ dualActLeft l = (ρ_ (Xᘁ : C)).hom := by
  refine evaluation_hom_ext ?_
  rw [comp_whiskerRight_assoc, dualActLeft_evaluation, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, one_l]
  monoidal

/-- The unit acts from the left on the dual as the identity. -/
theorem dualActRight_one (hθ : TensorCat.IsRibbon θ) {r : X ⊗ A ⟶ X}
    (one_r : X ◁ η[A] ≫ r = (ρ_ X).hom) :
    η[A] ▷ (Xᘁ : C) ≫ dualActRight θ r = (λ_ (Xᘁ : C)).hom := by
  refine evaluationTwisted_hom_ext hθ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, dualActRight_evaluationTwisted hθ,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, one_r]
  monoidal

/-- The dual of a right action is an action from the left. -/
theorem dualActRight_mul (hθ : TensorCat.IsRibbon θ) {r : X ⊗ A ⟶ X}
    (mul_r : X ◁ μ[A] ≫ r = (α_ X A A).inv ≫ r ▷ A ≫ r) :
    μ[A] ▷ (Xᘁ : C) ≫ dualActRight θ r =
      (α_ A A (Xᘁ : C)).hom ≫ A ◁ dualActRight θ r ≫ dualActRight θ r := by
  refine evaluationTwisted_hom_ext hθ ?_
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [dualActRight_evaluationTwisted hθ, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, mul_r, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, dualActRight_evaluationTwisted hθ]
  monoidal

omit [MonObj A] in
/-- The two dual actions commute. -/
theorem dualActRight_dualActLeft (hθ : TensorCat.IsRibbon θ) {l : B ⊗ X ⟶ X} {r : X ⊗ A ⟶ X}
    (comm : l ▷ A ≫ r = (α_ B X A).hom ≫ B ◁ r ≫ l) :
    dualActRight θ r ▷ B ≫ dualActLeft l =
      (α_ A (Xᘁ : C) B).hom ≫ A ◁ dualActLeft l ≫ dualActRight θ r := by
  refine evaluation_hom_ext ?_
  simp only [comp_whiskerRight, Category.assoc]
  rw [dualActLeft_evaluation, dualActRight_evaluation hθ, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, dualActRight_evaluation hθ, associator_naturality_middle_assoc]
  have e1 : A ◁ dualActLeft l ▷ X ≫ θ.hom.app A ▷ ((Xᘁ : C) ⊗ X) ≫
        (β_ A ((Xᘁ : C) ⊗ X)).hom =
      θ.hom.app A ▷ (((Xᘁ : C) ⊗ B) ⊗ X) ≫ (β_ A (((Xᘁ : C) ⊗ B) ⊗ X)).hom ≫
        dualActLeft l ▷ X ▷ A := by
    rw [whisker_exchange_assoc]
    dsimp only [Functor.id_obj]
    rw [braiding_naturality_right]
  have e2 : A ◁ ((Xᘁ : C) ◁ l) ≫ θ.hom.app A ▷ ((Xᘁ : C) ⊗ X) ≫
        (β_ A ((Xᘁ : C) ⊗ X)).hom =
      θ.hom.app A ▷ ((Xᘁ : C) ⊗ (B ⊗ X)) ≫ (β_ A ((Xᘁ : C) ⊗ (B ⊗ X))).hom ≫
        ((Xᘁ : C) ◁ l) ▷ A := by
    rw [whisker_exchange_assoc]
    dsimp only [Functor.id_obj]
    rw [braiding_naturality_right]
  have e3 : (β_ A (((Xᘁ : C) ⊗ B) ⊗ X)).hom =
      A ◁ (α_ (Xᘁ : C) B X).hom ≫ (β_ A ((Xᘁ : C) ⊗ (B ⊗ X))).hom ≫
        (α_ (Xᘁ : C) B X).inv ▷ A := by
    rw [← braiding_naturality_right, ← whiskerLeft_comp_assoc, Iso.hom_inv_id]
    simp
  rw [associator_naturality_right_assoc, reassoc_of% e2, reassoc_of% e1, e3,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, dualActLeft_evaluation,
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, comm]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc]
  monoidal

end DefectTQFT
