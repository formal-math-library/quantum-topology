/-
The unit of the category of bimodules over a pair of commutative algebras.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Actions

/-!
# The unit of bimodules over a pair

The actions of `A ⊗ B` on a bimodule over commutative algebras `A`, `B` are balanced and respect
the outer actions; the product of the two units acts as the identity, and a balanced morphism is
determined by its values on that element.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj BraidedCategory

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}
  [MonObj A] [MonObj B] (X : Bimod (Mon.mk A) (Mon.mk B))

/-- The action of `A ⊗ B` from the left respects the outer action of `A`. -/
theorem pairUnitAct_actLeft :
    A ◁ pairUnitAct X ≫ X.actLeft = pairLeftFst (pairUnit A B) X ≫ pairUnitAct X := by
  have hm : A ◁ X.actLeft ≫ X.actLeft = (α_ A A X.X).inv ≫ μ[A] ▷ X.X ≫ X.actLeft := by
    rw [bimod_mul_actLeft, Iso.inv_hom_id_assoc]
  change A ◁ pairUnitAct X ≫ X.actLeft =
    ((α_ A (A ⊗ B) X.X).inv ≫ ((α_ A A B).inv ≫ μ[A] ▷ B) ▷ X.X) ≫ pairUnitAct X
  simp only [pairUnitAct, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hm, associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc, associator_inv_naturality_right_assoc]
  monoidal

/-- The action of `A ⊗ B` from the right respects the outer action of `B`. -/
theorem actPairUnit_actRight :
    actPairUnit X ▷ B ≫ X.actRight = pairRightSnd X (pairUnit A B) ≫ actPairUnit X := by
  have hr : X.actRight ▷ B ≫ X.actRight = (α_ X.X B B).hom ≫ X.X ◁ μ[B] ≫ X.actRight := by
    rw [bimod_actRight_mul, Iso.hom_inv_id_assoc]
  change actPairUnit X ▷ B ≫ X.actRight =
    ((α_ X.X (A ⊗ B) B).hom ≫ X.X ◁ ((α_ A B B).hom ≫ A ◁ μ[B])) ≫ actPairUnit X
  simp only [actPairUnit, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hr]
  trans (α_ X.X (A ⊗ B) B).hom ≫ X.X ◁ (α_ A B B).hom ≫ (α_ X.X A (B ⊗ B)).inv ≫
    (β_ A X.X).inv ▷ (B ⊗ B) ≫ X.actLeft ▷ (B ⊗ B) ≫ X.X ◁ μ[B] ≫ X.actRight
  · monoidal
  · rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, ← whisker_exchange_assoc]

/-- The product of the units acts from the left as the identity. -/
theorem pairUnitElement_pairUnitAct :
    (λ_ X.X).inv ≫ pairUnitElement A B ▷ X.X ≫ pairUnitAct X = 𝟙 X.X := by
  simp only [pairUnitElement, pairUnitAct, tensorHom_def, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc A (η[B] ▷ X.X),
    braiding_inv_naturality_left, whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc A (X.X ◁ η[B]),
    bimod_actRight_one, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, bimod_one_actLeft, braiding_inv_tensorUnit_right]
  monoidal

/-- The product of the units acts from the right as the identity. -/
theorem actPairUnit_pairUnitElement :
    (ρ_ X.X).inv ≫ X.X ◁ pairUnitElement A B ≫ actPairUnit X = 𝟙 X.X := by
  simp only [pairUnitElement, actPairUnit, tensorHom_def', comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc (X.X ◁ η[A]),
    braiding_inv_naturality_right, comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc (η[A] ▷ X.X), bimod_one_actLeft,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    bimod_actRight_one, braiding_inv_tensorUnit_left]
  monoidal

/-- A point `e` of an object `U` with a right action `r`, moved past a factor and acted on. -/
theorem point_actRight (U : E) (e : 𝟙_ E ⟶ U) (r : U ⊗ B ⟶ U) :
    (β_ X.X B).inv ≫ ((λ_ X.X).inv ≫ e ▷ X.X) ▷ B ≫ (α_ U X.X B).hom ≫ U ◁ (β_ X.X B).hom ≫
        (α_ U B X.X).inv ≫ r ▷ X.X =
      ((λ_ B).inv ≫ e ▷ B ≫ r) ▷ X.X := by
  rw [comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc]
  trans (λ_ (B ⊗ X.X)).inv ≫ 𝟙_ E ◁ ((β_ X.X B).inv ≫ (β_ X.X B).hom) ≫ e ▷ (B ⊗ X.X) ≫
    (α_ U B X.X).inv ≫ r ▷ X.X
  · monoidal
  · simp only [Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      comp_whiskerRight]
    monoidal

/-- A point `e` of an object `U` with a left action `l`, moved past a factor and acted on. -/
theorem point_actLeft (U : E) (e : 𝟙_ E ⟶ U) (l : A ⊗ U ⟶ U) :
    (β_ A X.X).inv ≫ A ◁ ((ρ_ X.X).inv ≫ X.X ◁ e) ≫ (α_ A X.X U).inv ≫
        (β_ A X.X).hom ▷ U ≫ (α_ X.X A U).hom ≫ X.X ◁ l =
      X.X ◁ ((ρ_ A).inv ≫ A ◁ e ≫ l) := by
  rw [whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  trans (ρ_ (X.X ⊗ A)).inv ≫ ((β_ A X.X).inv ≫ (β_ A X.X).hom) ▷ 𝟙_ E ≫ (X.X ⊗ A) ◁ e ≫
    (α_ X.X A U).hom ≫ X.X ◁ l
  · monoidal
  · simp only [Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
      MonoidalCategory.whiskerLeft_comp]
    monoidal

/-- A balanced morphism lets `B` change factors under an action of `A`. -/
theorem balanced_swap_right {Y : Bimod (Mon.mk A) (Mon.mk B)} {Z : E} {h : X.X ⊗ Y.X ⟶ Z}
    (hh : IsBalancedOverPair X Y h) :
    A ◁ pairRightSnd X Y ≫ pairLeftFst X Y ≫ h = A ◁ pairRightFst X Y ≫ pairLeftFst X Y ≫ h := by
  rw [← cancel_epi (α_ A (X.X ⊗ Y.X) B).hom, ← reassoc_of% (pairLeftFst_pairRightSnd X Y),
    ← reassoc_of% (pairLeftFst_pairRightFst X Y), hh.2]

/-- A balanced morphism lets `A` change factors under an action of `B`. -/
theorem balanced_swap_left {Y : Bimod (Mon.mk A) (Mon.mk B)} {Z : E} {h : X.X ⊗ Y.X ⟶ Z}
    (hh : IsBalancedOverPair X Y h) :
    pairLeftFst X Y ▷ B ≫ pairRightSnd X Y ≫ h = pairLeftSnd X Y ▷ B ≫ pairRightSnd X Y ≫ h := by
  rw [reassoc_of% (pairLeftFst_pairRightSnd X Y), hh.1,
    ← reassoc_of% (pairLeftSnd_pairRightSnd X Y)]

/-- A balanced morphism does not see on which factor `A ⊗ B` acts. -/
theorem balanced_pairUnitAct {Y : Bimod (Mon.mk A) (Mon.mk B)} {Z : E} {h : X.X ⊗ Y.X ⟶ Z}
    (hh : IsBalancedOverPair X Y h) :
    (α_ X.X (A ⊗ B) Y.X).hom ≫ X.X ◁ pairUnitAct Y ≫ h = actPairUnit X ▷ Y.X ≫ h := by
  obtain ⟨hl, hr⟩ := hh
  simp only [pairLeftFst, pairLeftSnd, pairRightFst, pairRightSnd, Category.assoc,
    cancel_epi] at hl hr
  have hl' : X.X ◁ Y.actLeft ≫ h =
      (α_ X.X A Y.X).inv ≫ (β_ A X.X).inv ▷ Y.X ≫ X.actLeft ▷ Y.X ≫ h := by
    rw [hl]
    simp
  simp only [pairUnitAct, actPairUnit, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [hl', ← whiskerLeft_comp_assoc X.X (A ◁ (β_ Y.X B).inv), ← MonoidalCategory.whiskerLeft_comp,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc]
  trans (α_ X.X (A ⊗ B) Y.X).hom ≫ X.X ◁ (α_ A B Y.X).hom ≫ (α_ X.X A (B ⊗ Y.X)).inv ≫
    (β_ A X.X).inv ▷ (B ⊗ Y.X) ≫ X.actLeft ▷ (B ⊗ Y.X) ≫
      X.X ◁ ((β_ Y.X B).inv ≫ Y.actRight) ≫ h
  · simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  · rw [whiskerLeft_comp_assoc, ← hr, whiskerLeft_inv_hom_assoc]
    monoidal

/-- A balanced morphism out of a product with `A ⊗ B` on the left is determined by its values on
the product of the units. -/
theorem pairUnitAct_generates {Z : E} (h : (A ⊗ B) ⊗ X.X ⟶ Z)
    (hh : IsBalancedOverPair (pairUnit A B) X h) :
    pairUnitAct X ≫ (λ_ X.X).inv ≫ pairUnitElement A B ▷ X.X ≫ h = h := by
  have h₁ : A ◁ ((λ_ X.X).inv ≫ pairUnitElement A B ▷ X.X) ≫ pairLeftSnd (pairUnit A B) X =
      X.actLeft ≫ (λ_ X.X).inv ≫ pairUnitElement A B ▷ X.X := by
    change A ◁ ((λ_ X.X).inv ≫ pairUnitElement A B ▷ X.X) ≫ (α_ A (A ⊗ B) X.X).inv ≫
      (β_ A (A ⊗ B)).hom ▷ X.X ≫ (α_ (A ⊗ B) A X.X).hom ≫ (A ⊗ B) ◁ X.actLeft = _
    rw [whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc (A ◁ pairUnitElement A B), braiding_naturality_right,
      comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange,
      braiding_tensorUnit_right, leftUnitor_inv_naturality_assoc]
    monoidal
  have h₂ : ((λ_ X.X).inv ≫ pairUnitElement A B ▷ X.X) ▷ B ≫ pairRightSnd (pairUnit A B) X =
      X.actRight ≫ (λ_ X.X).inv ≫ pairUnitElement A B ▷ X.X := by
    change ((λ_ X.X).inv ≫ pairUnitElement A B ▷ X.X) ▷ B ≫ (α_ (A ⊗ B) X.X B).hom ≫
      (A ⊗ B) ◁ X.actRight = _
    rw [comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange,
      leftUnitor_inv_naturality_assoc]
    monoidal
  have hk : (λ_ B).inv ≫ pairUnitElement A B ▷ B ≫ (α_ A B B).hom ≫ A ◁ μ[B] =
      (λ_ B).inv ≫ η[A] ▷ B := by
    simp only [pairUnitElement, tensorHom_def, comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, MonObj.one_mul]
    monoidal
  have key : (α_ A B X.X).hom ≫ A ◁ (β_ X.X B).inv ≫
      A ◁ ((λ_ X.X).inv ≫ pairUnitElement A B ▷ X.X) ▷ B ≫
        A ◁ pairRightFst (pairUnit A B) X ≫ pairLeftFst (pairUnit A B) X =
      𝟙 ((A ⊗ B) ⊗ X.X) := by
    change _ ≫ _ ≫ _ ≫ A ◁ ((α_ (A ⊗ B) X.X B).hom ≫ (A ⊗ B) ◁ (β_ X.X B).hom ≫
      (α_ (A ⊗ B) B X.X).inv ≫ ((α_ A B B).hom ≫ A ◁ μ[B]) ▷ X.X) ≫
        (α_ A (A ⊗ B) X.X).inv ≫ ((α_ A A B).inv ≫ μ[A] ▷ B) ▷ X.X = _
    rw [← whiskerLeft_comp_assoc A (((λ_ X.X).inv ≫ pairUnitElement A B ▷ X.X) ▷ B),
      ← whiskerLeft_comp_assoc A (β_ X.X B).inv, point_actRight X (A ⊗ B), hk]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    trans (α_ A B X.X).hom ≫ (α_ A B X.X).inv ≫
      ((ρ_ A).inv ≫ A ◁ η[A] ≫ μ[A]) ▷ B ▷ X.X
    · monoidal
    · rw [MonObj.mul_one, Iso.inv_hom_id]
      simp
  simp only [pairUnitAct, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  trans (α_ A B X.X).hom ≫ A ◁ (β_ X.X B).inv ≫ A ◁ X.actRight ≫
    A ◁ ((λ_ X.X).inv ≫ pairUnitElement A B ▷ X.X) ≫ pairLeftSnd (pairUnit A B) X ≫ h
  · rw [reassoc_of% h₁]
  · rw [← hh.1, ← whiskerLeft_comp_assoc A X.actRight, ← h₂, whiskerLeft_comp_assoc,
      balanced_swap_right (pairUnit A B) hh]
    rw [reassoc_of% key]

/-- A balanced morphism out of a product with `A ⊗ B` on the right is determined by its values on
the product of the units. -/
theorem actPairUnit_generates {Z : E} (h : X.X ⊗ (A ⊗ B) ⟶ Z)
    (hh : IsBalancedOverPair X (pairUnit A B) h) :
    actPairUnit X ≫ (ρ_ X.X).inv ≫ X.X ◁ pairUnitElement A B ≫ h = h := by
  have h₁ : A ◁ ((ρ_ X.X).inv ≫ X.X ◁ pairUnitElement A B) ≫ pairLeftFst X (pairUnit A B) =
      X.actLeft ≫ (ρ_ X.X).inv ≫ X.X ◁ pairUnitElement A B := by
    change A ◁ ((ρ_ X.X).inv ≫ X.X ◁ pairUnitElement A B) ≫ (α_ A X.X (A ⊗ B)).inv ≫
      X.actLeft ▷ (A ⊗ B) = _
    rw [whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc, whisker_exchange,
      rightUnitor_inv_naturality_assoc]
    monoidal
  have h₂ : ((ρ_ X.X).inv ≫ X.X ◁ pairUnitElement A B) ▷ B ≫ pairRightFst X (pairUnit A B) =
      X.actRight ≫ (ρ_ X.X).inv ≫ X.X ◁ pairUnitElement A B := by
    change ((ρ_ X.X).inv ≫ X.X ◁ pairUnitElement A B) ▷ B ≫ (α_ X.X (A ⊗ B) B).hom ≫
      X.X ◁ (β_ (A ⊗ B) B).hom ≫ (α_ X.X B (A ⊗ B)).inv ≫ X.actRight ▷ (A ⊗ B) = _
    rw [comp_whiskerRight_assoc, associator_naturality_middle_assoc,
      ← whiskerLeft_comp_assoc X.X (pairUnitElement A B ▷ B), braiding_naturality_left,
      whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc, whisker_exchange,
      braiding_tensorUnit_left, rightUnitor_inv_naturality_assoc]
    monoidal
  have hk : (ρ_ A).inv ≫ A ◁ pairUnitElement A B ≫ (α_ A A B).inv ≫ μ[A] ▷ B =
      (ρ_ A).inv ≫ A ◁ η[B] := by
    simp only [pairUnitElement, tensorHom_def', MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_one]
    monoidal
  have key : (α_ X.X A B).inv ≫ (β_ A X.X).inv ▷ B ≫
      (A ◁ ((ρ_ X.X).inv ≫ X.X ◁ pairUnitElement A B)) ▷ B ≫
        pairLeftSnd X (pairUnit A B) ▷ B ≫ pairRightSnd X (pairUnit A B) =
      𝟙 (X.X ⊗ (A ⊗ B)) := by
    change _ ≫ _ ≫ _ ≫ ((α_ A X.X (A ⊗ B)).inv ≫ (β_ A X.X).hom ▷ (A ⊗ B) ≫
      (α_ X.X A (A ⊗ B)).hom ≫ X.X ◁ ((α_ A A B).inv ≫ μ[A] ▷ B)) ▷ B ≫
        (α_ X.X (A ⊗ B) B).hom ≫ X.X ◁ ((α_ A B B).hom ≫ A ◁ μ[B]) = _
    rw [← comp_whiskerRight_assoc (A ◁ ((ρ_ X.X).inv ≫ X.X ◁ pairUnitElement A B)),
      ← comp_whiskerRight_assoc (β_ A X.X).inv, point_actLeft X (A ⊗ B), hk]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    trans (α_ X.X A B).inv ≫ (α_ X.X A B).hom ≫
      X.X ◁ A ◁ ((λ_ B).inv ≫ η[B] ▷ B ≫ μ[B])
    · monoidal
    · rw [MonObj.one_mul, Iso.inv_hom_id]
      simp
  simp only [actPairUnit, comp_whiskerRight, Category.assoc]
  trans (α_ X.X A B).inv ≫ (β_ A X.X).inv ▷ B ≫ X.actLeft ▷ B ≫
    ((ρ_ X.X).inv ≫ X.X ◁ pairUnitElement A B) ▷ B ≫ pairRightFst X (pairUnit A B) ≫ h
  · rw [reassoc_of% h₂]
  · rw [hh.2, ← comp_whiskerRight_assoc X.actLeft, ← h₁, comp_whiskerRight_assoc,
      balanced_swap_left X hh, reassoc_of% key]

section Comm

variable [IsCommMonObj A] [IsCommMonObj B]

omit [IsCommMonObj A] in
/-- The action of `A ⊗ B` from the left respects the outer action of `B`. -/
theorem pairUnitAct_actRight :
    pairUnitAct X ▷ B ≫ X.actRight = pairRightSnd (pairUnit A B) X ≫ pairUnitAct X := by
  change pairUnitAct X ▷ B ≫ X.actRight =
    ((α_ (A ⊗ B) X.X B).hom ≫ (A ⊗ B) ◁ X.actRight) ≫ pairUnitAct X
  simp only [pairUnitAct, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [bimod_middle, associator_naturality_middle_assoc, associator_naturality_middle_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc A (B ◁ X.actRight),
    braiding_inv_naturality_right, braiding_tensor_left_inv]
  have hr : A ◁ X.actRight ▷ B ≫ A ◁ X.actRight ≫ X.actLeft =
      A ◁ (α_ X.X B B).hom ≫ A ◁ X.X ◁ μ[B] ≫ A ◁ X.actRight ≫ X.actLeft := by
    simp only [← whiskerLeft_comp_assoc]
    rw [bimod_actRight_mul, Iso.hom_inv_id_assoc]
  have hc : (β_ B B).inv ≫ μ[B] = μ[B] := by
    rw [Iso.inv_comp_eq, IsCommMonObj.mul_comm]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hr, whiskerLeft_inv_hom_assoc, ← whiskerLeft_comp_assoc A (X.X ◁ (β_ B B).inv),
    ← MonoidalCategory.whiskerLeft_comp X.X, hc]
  monoidal

omit [IsCommMonObj B] in
/-- The action of `A ⊗ B` from the right respects the outer action of `A`. -/
theorem actPairUnit_actLeft :
    A ◁ actPairUnit X ≫ X.actLeft = pairLeftFst X (pairUnit A B) ≫ actPairUnit X := by
  change A ◁ actPairUnit X ≫ X.actLeft =
    ((α_ A X.X (A ⊗ B)).inv ≫ X.actLeft ▷ (A ⊗ B)) ≫ actPairUnit X
  have hmid : A ◁ X.actRight ≫ X.actLeft =
      (α_ A X.X B).inv ≫ X.actLeft ▷ B ≫ X.actRight := by
    rw [bimod_middle, Iso.inv_hom_id_assoc]
  simp only [actPairUnit, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hm : A ◁ X.actLeft ≫ X.actLeft = (α_ A A X.X).inv ≫ μ[A] ▷ X.X ≫ X.actLeft := by
    rw [bimod_mul_actLeft, Iso.inv_hom_id_assoc]
  have hc : (β_ A A).inv ≫ μ[A] = μ[A] := by
    rw [Iso.inv_comp_eq, IsCommMonObj.mul_comm]
  rw [hmid, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc (A ◁ X.actLeft), hm,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc (X.actLeft ▷ A),
    braiding_inv_naturality_left]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc (A ◁ X.actLeft), hm, braiding_tensor_right_inv]
  simp only [comp_whiskerRight, Category.assoc]
  rw [hom_inv_whiskerRight_assoc, ← comp_whiskerRight_assoc ((β_ A A).inv ▷ X.X),
    ← comp_whiskerRight, hc]
  monoidal

/-- `pairUnitAct` is balanced. -/
theorem pairUnitAct_balanced : IsBalancedOverPair (pairUnit A B) X (pairUnitAct X) := by
  have hm : A ◁ X.actLeft ≫ X.actLeft = (α_ A A X.X).inv ≫ μ[A] ▷ X.X ≫ X.actLeft := by
    rw [bimod_mul_actLeft, Iso.inv_hom_id_assoc]
  have hr : X.actRight ▷ B ≫ X.actRight = (α_ X.X B B).hom ≫ X.X ◁ μ[B] ≫ X.actRight := by
    rw [bimod_actRight_mul, Iso.hom_inv_id_assoc]
  constructor
  · have hc : (β_ A A).hom ▷ (X.X ⊗ B) ≫ μ[A] ▷ (X.X ⊗ B) = μ[A] ▷ (X.X ⊗ B) := by
      rw [← comp_whiskerRight, IsCommMonObj.mul_comm]
    change ((α_ A (A ⊗ B) X.X).inv ≫ ((α_ A A B).inv ≫ μ[A] ▷ B) ▷ X.X) ≫ pairUnitAct X =
      ((α_ A (A ⊗ B) X.X).inv ≫ (β_ A (A ⊗ B)).hom ▷ X.X ≫ (α_ (A ⊗ B) A X.X).hom ≫
        (A ⊗ B) ◁ X.actLeft) ≫ pairUnitAct X
    simp only [pairUnitAct, comp_whiskerRight, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc A (B ◁ X.actLeft),
      braiding_inv_naturality_right_assoc, bimod_middle]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [hm, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      braiding_tensor_right_hom, braiding_tensor_left_inv]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    conv_lhs => rw [← hc]
    rw [Category.assoc, whisker_exchange_assoc]
    trans (α_ A (A ⊗ B) X.X).inv ≫ (α_ A A B).inv ▷ X.X ≫ (β_ A A).hom ▷ B ▷ X.X ≫
      (α_ A A B).hom ▷ X.X ≫ (A ◁ ((β_ A B).hom ≫ (β_ A B).inv)) ▷ X.X ≫
        (α_ A A B).inv ▷ X.X ≫ (α_ (A ⊗ A) B X.X).hom ≫ (A ⊗ A) ◁ (β_ X.X B).inv ≫
          μ[A] ▷ (X.X ⊗ B) ≫ A ◁ X.actRight ≫ X.actLeft
    · simp only [Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, id_whiskerRight,
        Category.id_comp]
      monoidal
    · monoidal
  · have hc : (β_ B B).inv ≫ μ[B] = μ[B] := by
      rw [Iso.inv_comp_eq, IsCommMonObj.mul_comm]
    change ((α_ (A ⊗ B) X.X B).hom ≫ (A ⊗ B) ◁ (β_ X.X B).hom ≫ (α_ (A ⊗ B) B X.X).inv ≫
        ((α_ A B B).hom ≫ A ◁ μ[B]) ▷ X.X) ≫ pairUnitAct X =
      ((α_ (A ⊗ B) X.X B).hom ≫ (A ⊗ B) ◁ X.actRight) ≫ pairUnitAct X
    simp only [pairUnitAct, comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc A (μ[B] ▷ X.X),
      braiding_inv_naturality_left_assoc, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc A (B ◁ X.actRight), braiding_inv_naturality_right_assoc, hr,
      braiding_tensor_right_inv, braiding_tensor_left_inv]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    trans (α_ (A ⊗ B) X.X B).hom ≫ (α_ A B (X.X ⊗ B)).hom ≫
      A ◁ B ◁ ((β_ X.X B).hom ≫ (β_ X.X B).inv) ≫
        A ◁ (α_ B X.X B).inv ≫ A ◁ (β_ X.X B).inv ▷ B ≫ A ◁ (α_ X.X B B).hom ≫
          A ◁ X.X ◁ μ[B] ≫ A ◁ X.actRight ≫ X.actLeft
    · simp only [MonoidalCategory.whiskerLeft_comp]
      monoidal
    · simp only [Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id_assoc]
      rw [hc]

/-- `actPairUnit` is balanced. -/
theorem actPairUnit_balanced : IsBalancedOverPair X (pairUnit A B) (actPairUnit X) := by
  have hm : A ◁ X.actLeft ≫ X.actLeft = (α_ A A X.X).inv ≫ μ[A] ▷ X.X ≫ X.actLeft := by
    rw [bimod_mul_actLeft, Iso.inv_hom_id_assoc]
  have hr : X.actRight ▷ B ≫ X.actRight = (α_ X.X B B).hom ≫ X.X ◁ μ[B] ≫ X.actRight := by
    rw [bimod_actRight_mul, Iso.hom_inv_id_assoc]
  constructor
  · have hc : (β_ A A).inv ≫ μ[A] = μ[A] := by
      rw [Iso.inv_comp_eq, IsCommMonObj.mul_comm]
    change ((α_ A X.X (A ⊗ B)).inv ≫ X.actLeft ▷ (A ⊗ B)) ≫ actPairUnit X =
      ((α_ A X.X (A ⊗ B)).inv ≫ (β_ A X.X).hom ▷ (A ⊗ B) ≫ (α_ X.X A (A ⊗ B)).hom ≫
        X.X ◁ ((α_ A A B).inv ≫ μ[A] ▷ B)) ≫ actPairUnit X
    simp only [actPairUnit, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc (X.actLeft ▷ A),
      braiding_inv_naturality_left, comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc (A ◁ X.actLeft), hm, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc (X.X ◁ μ[A]), braiding_inv_naturality_right,
      braiding_tensor_right_inv, braiding_tensor_left_inv]
    simp only [comp_whiskerRight, Category.assoc]
    trans (α_ A X.X (A ⊗ B)).inv ≫ (α_ (A ⊗ X.X) A B).inv ≫
      (((β_ A X.X).hom ≫ (β_ A X.X).inv) ▷ A) ▷ B ≫ (α_ A X.X A).hom ▷ B ≫
        (A ◁ (β_ A X.X).inv) ▷ B ≫ (α_ A A X.X).inv ▷ B ≫
          ((β_ A A).inv ≫ μ[A]) ▷ X.X ▷ B ≫ X.actLeft ▷ B ≫ X.actRight
    · simp only [Iso.hom_inv_id, id_whiskerRight, Category.id_comp, comp_whiskerRight,
        Category.assoc, hom_inv_whiskerRight_assoc]
    · rw [hc]
      simp only [comp_whiskerRight, Category.assoc]
      monoidal
  · have hc : (β_ B B).hom ≫ μ[B] = μ[B] := IsCommMonObj.mul_comm B
    change ((α_ X.X (A ⊗ B) B).hom ≫ X.X ◁ (β_ (A ⊗ B) B).hom ≫ (α_ X.X B (A ⊗ B)).inv ≫
        X.actRight ▷ (A ⊗ B)) ≫ actPairUnit X =
      ((α_ X.X (A ⊗ B) B).hom ≫ X.X ◁ ((α_ A B B).hom ≫ A ◁ μ[B])) ≫ actPairUnit X
    have hmid : A ◁ X.actRight ≫ X.actLeft =
        (α_ A X.X B).inv ≫ X.actLeft ▷ B ≫ X.actRight := by
      rw [bimod_middle, Iso.inv_hom_id_assoc]
    simp only [actPairUnit, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc (X.actRight ▷ A),
      braiding_inv_naturality_left, comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc (A ◁ X.actRight), hmid]
    simp only [comp_whiskerRight, Category.assoc]
    rw [hr, associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      braiding_tensor_right_inv, braiding_tensor_left_hom]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange_assoc (X.actLeft), whisker_exchange_assoc (β_ A X.X).inv]
    trans (α_ X.X (A ⊗ B) B).hom ≫ X.X ◁ (α_ A B B).hom ≫ X.X ◁ A ◁ (β_ B B).hom ≫
      X.X ◁ (α_ A B B).inv ≫ X.X ◁ ((β_ A B).hom ≫ (β_ A B).inv) ▷ B ≫
        X.X ◁ (α_ A B B).hom ≫ (α_ X.X A (B ⊗ B)).inv ≫ (β_ A X.X).inv ▷ (B ⊗ B) ≫
          (A ⊗ X.X) ◁ μ[B] ≫ X.actLeft ▷ B ≫ X.actRight
    · monoidal
    · simp only [Iso.hom_inv_id, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
      rw [whiskerLeft_inv_hom_assoc, associator_inv_naturality_right_assoc,
        ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc (X.X ⊗ A), hc]

end Comm

end DefectTQFT
