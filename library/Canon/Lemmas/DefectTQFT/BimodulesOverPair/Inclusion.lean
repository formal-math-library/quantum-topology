/-
The product of bimodules over a pair as the part of the tensor product on which the actions agree.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Cobalanced
import Canon.TensorCat.SurfaceDefects.BimodulesOverPair

/-!
# The inclusion of a product over a pair

The inclusion of a product in the tensor product respects the outer actions and is cobalanced.
Morphisms into `A ⊗ B` and out of it are determined by a form, respectively an element.

* `DefectTQFT.BimodulesOverPair.freeHom g`: the map out of `A ⊗ B` of an element `g`.
* `DefectTQFT.BimodulesOverPair.cofreeHom f`: the map into `A ⊗ B` of a form `f`.
* `DefectTQFT.BimodulesOverPair.pairProjector_actPairUnit`: acting by the second factor carries
  the element `1 ⊗ z` to the idempotent.
* `DefectTQFT.BimodulesOverPair.pairProjector_counit`: the counits recover `z` from it.
-/

universe v u

namespace DefectTQFT.BimodulesOverPair

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)
  (X Y : Bimod (Mon.mk A) (Mon.mk B))

/-- The idempotent fixes the inclusion. -/
@[reassoc]
theorem incl_pairProjector : incl hA hB X Y ≫ pairProjector X Y = incl hA hB X Y := by
  rw [← proj_incl hA hB X Y, incl_proj_assoc]

/-- The inclusion respects the outer action of `A`. -/
theorem incl_actLeft :
    (tensor hA hB X Y).actLeft ≫ incl hA hB X Y = A ◁ incl hA hB X Y ≫ pairLeftFst X Y := by
  change (A ◁ incl hA hB X Y ≫ pairLeftFst X Y ≫ proj hA hB X Y) ≫ incl hA hB X Y = _
  rw [Category.assoc, Category.assoc, proj_incl, ← pairProjector_actLeft, ← whiskerLeft_comp_assoc,
    incl_pairProjector]

/-- The inclusion respects the outer action of `B`. -/
theorem incl_actRight :
    (tensor hA hB X Y).actRight ≫ incl hA hB X Y = incl hA hB X Y ▷ B ≫ pairRightSnd X Y := by
  change (incl hA hB X Y ▷ B ≫ pairRightSnd X Y ≫ proj hA hB X Y) ≫ incl hA hB X Y = _
  rw [Category.assoc, Category.assoc, proj_incl, ← pairProjector_actRight,
    ← comp_whiskerRight_assoc, incl_pairProjector]

/-- After the inclusion the two actions of `B` agree. -/
theorem incl_cobalanced_right :
    incl hA hB X Y ▷ B ≫ pairRightFst X Y = incl hA hB X Y ▷ B ≫ pairRightSnd X Y := by
  rw [← incl_pairProjector, comp_whiskerRight, Category.assoc, Category.assoc,
    pairProjector_cobalanced_right]

/-- The map `a ⊗ b ↦ a · g · b` out of the unit. -/
def freeHom {Z : Bimod (Mon.mk A) (Mon.mk B)} (g : 𝟙_ E ⟶ Z.X) : pairUnit A B ⟶ Z where
  hom := (ρ_ (A ⊗ B)).inv ≫ (A ⊗ B) ◁ g ≫ pairUnitAct Z
  left_act_hom := by
    change (pairUnit A B).actLeft ≫ _ = A ◁ _ ≫ Z.actLeft
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [pairUnitAct_actLeft]
    simp only [pairLeftFst, Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      rightUnitor_inv_naturality_assoc]
    monoidal
  right_act_hom := by
    change (pairUnit A B).actRight ≫ _ = _ ▷ B ≫ Z.actRight
    simp only [comp_whiskerRight, Category.assoc]
    rw [pairUnitAct_actRight, ← (pairUnitAct_balanced Z).2]
    simp only [pairRightFst, Category.assoc]
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc (A ⊗ B) (g ▷ B),
      braiding_naturality_left, whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc, braiding_tensorUnit_left, rightUnitor_inv_naturality_assoc]
    monoidal

/-- The map into the unit that pairs to a form with the counits. -/
noncomputable def cofreeHom {Z : Bimod (Mon.mk A) (Mon.mk B)} (f : Z.X ⟶ 𝟙_ E) :
    Z ⟶ pairUnit A B where
  hom := (leftUnitIso hA hB Z).inv.hom ≫ incl hA hB (pairUnit A B) Z ≫ (A ⊗ B) ◁ f ≫
    (ρ_ (A ⊗ B)).hom
  left_act_hom := by
    change Z.actLeft ≫ _ = A ◁ _ ≫ (pairUnit A B).actLeft
    have h := (leftUnitIso hA hB Z).inv.left_act_hom
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% h, reassoc_of% (incl_actLeft hA hB (pairUnit A B) Z)]
    simp only [pairLeftFst, Category.assoc]
    rw [← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]
    monoidal
  right_act_hom := by
    change Z.actRight ≫ _ = _ ▷ B ≫ (pairUnit A B).actRight
    have h := (leftUnitIso hA hB Z).inv.right_act_hom
    simp only [comp_whiskerRight, Category.assoc]
    rw [reassoc_of% h, reassoc_of% (incl_actRight hA hB (pairUnit A B) Z),
      ← reassoc_of% (incl_cobalanced_right hA hB (pairUnit A B) Z)]
    simp only [pairRightFst, Category.assoc]
    congr 2
    calc _ = 𝟙 _ ⊗≫ (A ⊗ B) ◁ (β_ Z.X B).hom ⊗≫
          ((pairUnit A B).actRight ▷ Z.X ≫ (A ⊗ B) ◁ f) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (A ⊗ B) ◁ ((β_ Z.X B).hom ≫ B ◁ f) ⊗≫ (pairUnit A B).actRight ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by
          rw [← braiding_naturality_left, braiding_tensorUnit_left]; monoidal

omit [IsIdempotentComplete E]

variable {X Y}

/-- Acting by the second factor respects the actions of `A`. -/
theorem actPairUnit_whiskerRight_pairLeftFst :
    A ◁ ((α_ X.X (A ⊗ B) Y.X).inv ≫ actPairUnit X ▷ Y.X) ≫ pairLeftFst X Y =
      (α_ A X.X ((A ⊗ B) ⊗ Y.X)).inv ≫ (β_ A X.X).hom ▷ ((A ⊗ B) ⊗ Y.X) ≫
        (α_ X.X A ((A ⊗ B) ⊗ Y.X)).hom ≫ X.X ◁ pairLeftFst (pairUnit A B) Y ≫
          (α_ X.X (A ⊗ B) Y.X).inv ≫ actPairUnit X ▷ Y.X := by
  have h : A ◁ actPairUnit X ≫ X.actLeft = pairLeftSnd X (pairUnit A B) ≫ actPairUnit X :=
    (actPairUnit_actLeft X).trans (actPairUnit_balanced X).1
  calc _ = 𝟙 _ ⊗≫ (A ◁ actPairUnit X ≫ X.actLeft) ▷ Y.X := by simp only [pairLeftFst]; monoidal
    _ = _ := by rw [h]; simp only [pairLeftSnd, pairLeftFst]; monoidal

omit [IsCommMonObj A] [IsCommMonObj B] in
/-- Acting by the second factor respects the actions of `A` on it. -/
theorem actPairUnit_whiskerRight_pairLeftSnd :
    A ◁ ((α_ X.X (A ⊗ B) Y.X).inv ≫ actPairUnit X ▷ Y.X) ≫ pairLeftSnd X Y =
      (α_ A X.X ((A ⊗ B) ⊗ Y.X)).inv ≫ (β_ A X.X).hom ▷ ((A ⊗ B) ⊗ Y.X) ≫
        (α_ X.X A ((A ⊗ B) ⊗ Y.X)).hom ≫ X.X ◁ pairLeftSnd (pairUnit A B) Y ≫
          (α_ X.X (A ⊗ B) Y.X).inv ≫ actPairUnit X ▷ Y.X := by
  calc _ = 𝟙 _ ⊗≫ (A ◁ actPairUnit X ≫ (β_ A X.X).hom) ▷ Y.X ⊗≫ X.X ◁ Y.actLeft := by
        simp only [pairLeftSnd]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ A (X.X ⊗ (A ⊗ B))).hom ▷ Y.X ⊗≫
        (actPairUnit X ▷ (A ⊗ Y.X) ≫ X.X ◁ Y.actLeft) := by
        rw [braiding_naturality_right]; monoidal
    _ = _ := by
        rw [← whisker_exchange, braiding_tensor_right_hom]; simp only [pairLeftSnd]; monoidal

omit [IsCommMonObj A] [IsCommMonObj B] in
/-- Acting by the second factor respects the actions of `B`. -/
theorem actPairUnit_whiskerRight_pairRightFst :
    ((α_ X.X (A ⊗ B) Y.X).inv ≫ actPairUnit X ▷ Y.X) ▷ B ≫ pairRightFst X Y =
      (α_ X.X ((A ⊗ B) ⊗ Y.X) B).hom ≫ X.X ◁ pairRightFst (pairUnit A B) Y ≫
        (α_ X.X (A ⊗ B) Y.X).inv ≫ actPairUnit X ▷ Y.X := by
  calc _ = 𝟙 _ ⊗≫ (actPairUnit X ▷ (Y.X ⊗ B) ≫ X.X ◁ (β_ Y.X B).hom) ⊗≫
        X.actRight ▷ Y.X := by simp only [pairRightFst]; monoidal
    _ = 𝟙 _ ⊗≫ (X.X ⊗ (A ⊗ B)) ◁ (β_ Y.X B).hom ⊗≫
        (actPairUnit X ▷ B ≫ X.actRight) ▷ Y.X := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [actPairUnit_actRight]; simp only [pairRightFst, pairRightSnd]; monoidal

omit [IsCommMonObj A] [IsCommMonObj B] in
/-- Acting by the second factor respects the actions of `B` on it. -/
theorem actPairUnit_whiskerRight_pairRightSnd :
    ((α_ X.X (A ⊗ B) Y.X).inv ≫ actPairUnit X ▷ Y.X) ▷ B ≫ pairRightSnd X Y =
      (α_ X.X ((A ⊗ B) ⊗ Y.X) B).hom ≫ X.X ◁ pairRightSnd (pairUnit A B) Y ≫
        (α_ X.X (A ⊗ B) Y.X).inv ≫ actPairUnit X ▷ Y.X := by
  calc _ = 𝟙 _ ⊗≫ (actPairUnit X ▷ (Y.X ⊗ B) ≫ X.X ◁ Y.actRight) := by
        simp only [pairRightSnd]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [pairRightSnd]; monoidal

variable (X Y)

/-- Acting by the second factor carries `x ⊗ (1 ⊗ y)`, averaged, to the idempotent. -/
theorem pairProjector_actPairUnit :
    X.X ◁ ((λ_ Y.X).inv ≫ pairUnitElement A B ▷ Y.X ≫ pairProjector (pairUnit A B) Y) ≫
      (α_ X.X (A ⊗ B) Y.X).inv ≫ actPairUnit X ▷ Y.X = pairProjector X Y := by
  let φ : X.X ⊗ ((A ⊗ B) ⊗ Y.X) ⟶ X.X ⊗ Y.X :=
    (α_ X.X (A ⊗ B) Y.X).inv ≫ actPairUnit X ▷ Y.X
  have hL : X.X ◁ averageLeft (pairLeftFst (pairUnit A B) Y) (pairLeftSnd (pairUnit A B) Y) ≫ φ =
      φ ≫ averageLeft (pairLeftFst X Y) (pairLeftSnd X Y) := by
    symm
    calc _ = 𝟙 _ ⊗≫ ((η[A] ≫ Δ[A]) ▷ (X.X ⊗ ((A ⊗ B) ⊗ Y.X))) ⊗≫
          A ◁ (A ◁ φ ≫ pairLeftSnd X Y) ≫ pairLeftFst X Y := by
          simp only [averageLeft]
          rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
            associator_naturality_right_assoc]
          monoidal
      _ = 𝟙 _ ⊗≫ ((η[A] ≫ Δ[A]) ▷ (X.X ⊗ ((A ⊗ B) ⊗ Y.X))) ⊗≫
          (A ◁ (β_ A X.X).hom) ▷ ((A ⊗ B) ⊗ Y.X) ⊗≫
            A ◁ X.X ◁ pairLeftSnd (pairUnit A B) Y ⊗≫ (A ◁ φ ≫ pairLeftFst X Y) := by
          rw [actPairUnit_whiskerRight_pairLeftSnd]; monoidal
      _ = 𝟙 _ ⊗≫ ((η[A] ≫ Δ[A]) ▷ (X.X ⊗ ((A ⊗ B) ⊗ Y.X))) ⊗≫
          (A ◁ (β_ A X.X).hom) ▷ ((A ⊗ B) ⊗ Y.X) ⊗≫
            ((A ⊗ X.X) ◁ pairLeftSnd (pairUnit A B) Y ≫ (β_ A X.X).hom ▷ ((A ⊗ B) ⊗ Y.X)) ⊗≫
              X.X ◁ pairLeftFst (pairUnit A B) Y ≫ φ := by
          rw [actPairUnit_whiskerRight_pairLeftFst]; monoidal
      _ = 𝟙 _ ⊗≫ ((η[A] ≫ Δ[A]) ▷ X.X ≫ (β_ (A ⊗ A) X.X).hom) ▷ ((A ⊗ B) ⊗ Y.X) ⊗≫
            X.X ◁ A ◁ pairLeftSnd (pairUnit A B) Y ⊗≫
              X.X ◁ pairLeftFst (pairUnit A B) Y ≫ φ := by
          rw [whisker_exchange, braiding_tensor_left_hom]; monoidal
      _ = _ := by
          rw [braiding_naturality_left, braiding_tensorUnit_left]
          simp only [averageLeft]
          monoidal
  have hR : X.X ◁ averageRight (pairRightFst (pairUnit A B) Y) (pairRightSnd (pairUnit A B) Y) ≫
      φ = φ ≫ averageRight (pairRightFst X Y) (pairRightSnd X Y) := by
    symm
    calc _ = 𝟙 _ ⊗≫ (X.X ⊗ ((A ⊗ B) ⊗ Y.X)) ◁ (η[B] ≫ Δ[B]) ⊗≫
          (φ ▷ B ≫ pairRightFst X Y) ▷ B ≫ pairRightSnd X Y := by
          simp only [averageRight]
          rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
            associator_inv_naturality_left_assoc]
          monoidal
      _ = 𝟙 _ ⊗≫ (X.X ⊗ ((A ⊗ B) ⊗ Y.X)) ◁ (η[B] ≫ Δ[B]) ⊗≫
          (X.X ◁ pairRightFst (pairUnit A B) Y) ▷ B ⊗≫ (φ ▷ B ≫ pairRightSnd X Y) := by
          rw [actPairUnit_whiskerRight_pairRightFst]; monoidal
      _ = _ := by
          rw [actPairUnit_whiskerRight_pairRightSnd]; simp only [averageRight]; monoidal
  have hφ : X.X ◁ ((λ_ Y.X).inv ≫ pairUnitElement A B ▷ Y.X) ≫ φ = 𝟙 (X.X ⊗ Y.X) := by
    calc _ = 𝟙 _ ⊗≫ ((ρ_ X.X).inv ≫ X.X ◁ pairUnitElement A B ≫ actPairUnit X) ▷ Y.X := by
          monoidal
      _ = _ := by rw [actPairUnit_pairUnitElement]; monoidal
  change _ ≫ φ = _
  simp only [pairProjector, MonoidalCategory.whiskerLeft_comp, Category.assoc] at hφ ⊢
  rw [hR, reassoc_of% hL, reassoc_of% hφ]

omit [IsCommMonObj A] [IsCommMonObj B] in
/-- The counits recover a bimodule from the idempotent of its product with the unit. -/
theorem pairProjector_counit :
    (λ_ Y.X).inv ≫ pairUnitElement A B ▷ Y.X ≫ pairProjector (pairUnit A B) Y ≫
      ((ε[A] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ E)).hom) ▷ Y.X ≫ (λ_ Y.X).hom = 𝟙 Y.X := by
  have hl₁ : A ◁ ((λ_ Y.X).inv ≫ pairUnitElement A B ▷ Y.X) ≫ pairLeftFst (pairUnit A B) Y =
      ((ρ_ A).inv ≫ A ◁ η[B]) ▷ Y.X := by
    calc _ = ((ρ_ A).inv ≫ A ◁ pairUnitElement A B ≫ (α_ A A B).inv ≫ μ[A] ▷ B) ▷ Y.X := by
          change _ ≫ (α_ A (A ⊗ B) Y.X).inv ≫ ((α_ A A B).inv ≫ μ[A] ▷ B) ▷ Y.X = _
          monoidal
      _ = _ := by
          simp only [pairUnitElement, tensorHom_def', MonoidalCategory.whiskerLeft_comp,
            Category.assoc]
          rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight (A ◁ η[A]),
            MonObj.mul_one]
          monoidal
  have hl₂ : A ◁ ((λ_ Y.X).inv ≫ pairUnitElement A B ▷ Y.X) ≫ pairLeftSnd (pairUnit A B) Y =
      Y.actLeft ≫ (λ_ Y.X).inv ≫ pairUnitElement A B ▷ Y.X := by
    change A ◁ ((λ_ Y.X).inv ≫ pairUnitElement A B ▷ Y.X) ≫ (α_ A (A ⊗ B) Y.X).inv ≫
      (β_ A (A ⊗ B)).hom ▷ Y.X ≫ (α_ (A ⊗ B) A Y.X).hom ≫ (A ⊗ B) ◁ Y.actLeft = _
    rw [whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc (A ◁ pairUnitElement A B), braiding_naturality_right,
      comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange,
      braiding_tensorUnit_right, leftUnitor_inv_naturality_assoc]
    monoidal
  have hr₁ : ((ρ_ A).inv ≫ A ◁ η[B]) ▷ Y.X ▷ B ≫ pairRightFst (pairUnit A B) Y =
      (α_ A Y.X B).hom ≫ A ◁ (β_ Y.X B).hom ≫ (α_ A B Y.X).inv := by
    change _ ≫ (α_ (A ⊗ B) Y.X B).hom ≫ (A ⊗ B) ◁ (β_ Y.X B).hom ≫ (α_ (A ⊗ B) B Y.X).inv ≫
      ((α_ A B B).hom ≫ A ◁ μ[B]) ▷ Y.X = _
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
    calc _ = (α_ A Y.X B).hom ≫ A ◁ (β_ Y.X B).hom ≫ (α_ A B Y.X).inv ≫
          (A ◁ ((λ_ B).inv ≫ η[B] ▷ B ≫ μ[B])) ▷ Y.X := by monoidal
      _ = _ := by rw [MonObj.one_mul]; simp
  let ψ : (A ⊗ B) ⊗ Y.X ⟶ Y.X :=
    ((ε[A] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ E)).hom) ▷ Y.X ≫ (λ_ Y.X).hom
  have hψ : pairRightSnd (pairUnit A B) Y ≫ ψ = ψ ▷ B ≫ Y.actRight := by
    change ((α_ (A ⊗ B) Y.X B).hom ≫ (A ⊗ B) ◁ Y.actRight) ≫
      ((ε[A] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ E)).hom) ▷ Y.X ≫ (λ_ Y.X).hom = _
    simp only [ψ, Category.assoc]
    rw [whisker_exchange_assoc, ← associator_naturality_left_assoc]
    monoidal
  have hψ₁ : (α_ A Y.X B).hom ≫ A ◁ (β_ Y.X B).hom ≫ (α_ A B Y.X).inv ≫ ψ =
      ((ε[A] ▷ Y.X ≫ (λ_ Y.X).hom) ▷ B ≫ Y.X ◁ ε[B] ≫ (ρ_ Y.X).hom) := by
    calc _ = 𝟙 _ ⊗≫ A ◁ ((β_ Y.X B).hom ≫ ε[B] ▷ Y.X) ⊗≫ ε[A] ▷ Y.X ⊗≫ 𝟙 _ := by
          simp only [ψ, tensorHom_def']; monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ (Y.X ◁ ε[B]) ≫ ε[A] ▷ (Y.X ⊗ 𝟙_ E)) ⊗≫ 𝟙 _ := by
          rw [← braiding_naturality_right, braiding_tensorUnit_right]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  have hR : ((ρ_ A).inv ≫ A ◁ η[B]) ▷ Y.X ≫
      averageRight (pairRightFst (pairUnit A B) Y) (pairRightSnd (pairUnit A B) Y) ≫ ψ =
        ε[A] ▷ Y.X ≫ (λ_ Y.X).hom := by
    simp only [averageRight, Category.assoc]
    rw [hψ, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc (pairRightFst _ _),
      ← comp_whiskerRight_assoc (((ρ_ A).inv ≫ A ◁ η[B]) ▷ Y.X ▷ B), reassoc_of% hr₁, hψ₁]
    calc _ = 𝟙 _ ⊗≫ ((A ⊗ Y.X) ◁ (η[B] ≫ Δ[B]) ≫ (ε[A] ▷ Y.X ≫ (λ_ Y.X).hom) ▷ (B ⊗ B)) ⊗≫
          Y.X ◁ ε[B] ▷ B ⊗≫ Y.actRight := by monoidal
      _ = (ε[A] ▷ Y.X ≫ (λ_ Y.X).hom) ≫ (ρ_ Y.X).inv ≫
          Y.X ◁ ((η[B] ≫ Δ[B]) ≫ ε[B] ▷ B ≫ (λ_ B).hom) ≫ Y.actRight := by
          rw [whisker_exchange]; monoidal
      _ = _ := by
          rw [Category.assoc η[B], ComonObj.counit_comul_assoc, Iso.inv_hom_id,
            Category.comp_id, bimod_actRight_one, Iso.inv_hom_id, Category.comp_id]
  calc (λ_ Y.X).inv ≫ pairUnitElement A B ▷ Y.X ≫ pairProjector (pairUnit A B) Y ≫ ψ
      = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ Y.X ⊗≫ A ◁ Y.actLeft ≫ ((ρ_ A).inv ≫ A ◁ η[B]) ▷ Y.X ≫
        averageRight (pairRightFst (pairUnit A B) Y) (pairRightSnd (pairUnit A B) Y) ≫ ψ := by
        rw [← hl₁]
        simp only [Category.assoc]
        rw [← whiskerLeft_comp_assoc A Y.actLeft, ← hl₂, whiskerLeft_comp_assoc]
        simp only [pairProjector, averageLeft, Category.assoc]
        rw [← Category.assoc (λ_ Y.X).inv (pairUnitElement A B ▷ Y.X),
          leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
          associator_naturality_right_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ Y.X ⊗≫ (A ◁ Y.actLeft ≫ ε[A] ▷ Y.X) ⊗≫ 𝟙 _ := by
        rw [hR]; monoidal
    _ = (λ_ Y.X).inv ≫ ((η[A] ≫ Δ[A]) ≫ ε[A] ▷ A ≫ (λ_ A).hom) ▷ Y.X ≫ Y.actLeft := by
        rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [Category.assoc η[A], ComonObj.counit_comul_assoc, Iso.inv_hom_id,
          Category.comp_id, bimod_one_actLeft, Iso.inv_hom_id]

end DefectTQFT.BimodulesOverPair
