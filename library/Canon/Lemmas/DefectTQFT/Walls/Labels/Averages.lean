/-
Naturality of averaging.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Averaging
import Canon.Lemmas.DefectTQFT.Walls.Labels.CounitLaws

/-!
# Averages under maps and products

* `DefectTQFT.Walls.averageLeft_natural`, `DefectTQFT.Walls.averageRight_natural`: a map that
  intertwines both actions intertwines the averages.
* `DefectTQFT.Walls.averageRight_whiskerRight`, `DefectTQFT.Walls.averageLeft_whiskerLeft`: an
  average whiskered on the far side is the average of the actions moved past the new factor.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [FrobeniusObj A]

/-- A map that intertwines both left actions intertwines their averages. -/
theorem averageLeft_natural {W W' : C} {l₁ l₂ : A ⊗ W ⟶ W} {l₁' l₂' : A ⊗ W' ⟶ W'}
    (h : W ⟶ W') (h₁ : l₁ ≫ h = A ◁ h ≫ l₁') (h₂ : l₂ ≫ h = A ◁ h ≫ l₂') :
    averageLeft l₁ l₂ ≫ h = h ≫ averageLeft l₁' l₂' := by
  simp only [averageLeft, Category.assoc]
  rw [h₁, ← whiskerLeft_comp_assoc, h₂, MonoidalCategory.whiskerLeft_comp_assoc,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    leftUnitor_inv_naturality_assoc]

/-- A map that intertwines both right actions intertwines their averages. -/
theorem averageRight_natural {W W' : C} {r₁ r₂ : W ⊗ A ⟶ W} {r₁' r₂' : W' ⊗ A ⟶ W'}
    (h : W ⟶ W') (h₁ : r₁ ≫ h = h ▷ A ≫ r₁') (h₂ : r₂ ≫ h = h ▷ A ≫ r₂') :
    averageRight r₁ r₂ ≫ h = h ≫ averageRight r₁' r₂' := by
  simp only [averageRight, Category.assoc]
  rw [h₂, ← comp_whiskerRight_assoc, h₁, comp_whiskerRight_assoc,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    rightUnitor_inv_naturality_assoc]

/-- A left average whiskered from the right. -/
theorem averageLeft_whiskerRight {W Z : C} (l₁ l₂ : A ⊗ W ⟶ W) :
    averageLeft l₁ l₂ ▷ Z =
      averageLeft ((α_ A W Z).inv ≫ l₁ ▷ Z) ((α_ A W Z).inv ≫ l₂ ▷ Z) := by
  simp only [averageLeft]
  monoidal

/-- A right average whiskered from the left. -/
theorem averageRight_whiskerLeft {W Z : C} (r₁ r₂ : W ⊗ A ⟶ W) :
    Z ◁ averageRight r₁ r₂ =
      averageRight ((α_ Z W A).hom ≫ Z ◁ r₁) ((α_ Z W A).hom ≫ Z ◁ r₂) := by
  simp only [averageRight]
  monoidal

variable [BraidedCategory C]

/-- A right average whiskered from the right: `A` moves under the new factor. -/
theorem averageRight_whiskerRight {W Z : C} (r₁ r₂ : W ⊗ A ⟶ W) :
    averageRight r₁ r₂ ▷ Z =
      averageRight
        ((α_ W Z A).hom ≫ W ◁ (β_ Z A).hom ≫ (α_ W A Z).inv ≫ r₁ ▷ Z)
        ((α_ W Z A).hom ≫ W ◁ (β_ Z A).hom ≫ (α_ W A Z).inv ≫ r₂ ▷ Z) := by
  simp only [averageRight]
  generalize η[A] ≫ Δ[A] = c
  symm
  calc _ = 𝟙 _ ⊗≫ W ◁ (Z ◁ c ≫ (α_ Z A A).inv ≫ (β_ Z A).hom ▷ A) ⊗≫
        (r₁ ▷ (Z ⊗ A) ≫ W ◁ (β_ Z A).hom) ⊗≫ r₂ ▷ Z ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ W ◁ (Z ◁ c ≫ ((α_ Z A A).inv ≫ (β_ Z A).hom ▷ A ≫ (α_ A Z A).hom ≫
          A ◁ (β_ Z A).hom ≫ (α_ A A Z).inv)) ⊗≫ r₁ ▷ A ▷ Z ⊗≫ r₂ ▷ Z ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ (c ▷ Z) ⊗≫ r₁ ▷ A ▷ Z ⊗≫ r₂ ▷ Z ⊗≫ 𝟙 _ := by
      rw [← braiding_tensor_right_hom, braiding_naturality_right, braiding_tensorUnit_right]
      monoidal
    _ = _ := by monoidal

/-- A left average whiskered from the left: `A` moves over the new factor. -/
theorem averageLeft_whiskerLeft {W Z : C} (l₁ l₂ : A ⊗ W ⟶ W) :
    Z ◁ averageLeft l₁ l₂ =
      averageLeft
        ((α_ A Z W).inv ≫ (β_ A Z).hom ▷ W ≫ (α_ Z A W).hom ≫ Z ◁ l₁)
        ((α_ A Z W).inv ≫ (β_ A Z).hom ▷ W ≫ (α_ Z A W).hom ≫ Z ◁ l₂) := by
  simp only [averageLeft]
  generalize η[A] ≫ Δ[A] = c
  symm
  calc _ = 𝟙 _ ⊗≫ (c ▷ Z ≫ (α_ A A Z).hom ≫ A ◁ (β_ A Z).hom) ▷ W ⊗≫
        ((A ⊗ Z) ◁ l₂ ≫ (β_ A Z).hom ▷ W) ⊗≫ Z ◁ l₁ ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (c ▷ Z ≫ ((α_ A A Z).hom ≫ A ◁ (β_ A Z).hom ≫ (α_ A Z A).inv ≫
          (β_ A Z).hom ▷ A ≫ (α_ Z A A).hom)) ▷ W ⊗≫ Z ◁ A ◁ l₂ ⊗≫ Z ◁ l₁ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Z ◁ c) ▷ W ⊗≫ Z ◁ A ◁ l₂ ⊗≫ Z ◁ l₁ ⊗≫ 𝟙 _ := by
      rw [← braiding_tensor_left_hom, braiding_naturality_left, braiding_tensorUnit_left]
      monoidal
    _ = _ := by monoidal

/-- A right average commutes with an action from the right that commutes with both actions. -/
theorem averageRight_act {S W : C} {r₁ r₂ : W ⊗ A ⟶ W} {r : W ⊗ S ⟶ W}
    (h₁ : r₁ ▷ S ≫ r =
      (α_ W A S).hom ≫ W ◁ (β_ A S).hom ≫ (α_ W S A).inv ≫ r ▷ A ≫ r₁)
    (h₂ : r₂ ▷ S ≫ r =
      (α_ W A S).hom ≫ W ◁ (β_ A S).hom ≫ (α_ W S A).inv ≫ r ▷ A ≫ r₂) :
    averageRight r₁ r₂ ▷ S ≫ r = r ≫ averageRight r₁ r₂ := by
  simp only [averageRight]
  generalize η[A] ≫ Δ[A] = c
  calc _ = 𝟙 _ ⊗≫ W ◁ (c ▷ S) ⊗≫ r₁ ▷ A ▷ S ⊗≫ (r₂ ▷ S ≫ r) := by monoidal
    _ = 𝟙 _ ⊗≫ W ◁ (c ▷ S) ⊗≫ (r₁ ▷ (A ⊗ S) ≫ W ◁ (β_ A S).hom) ⊗≫ r ▷ A ⊗≫ r₂ := by
      rw [h₂]; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ (c ▷ S ≫ (α_ A A S).hom ≫ A ◁ (β_ A S).hom) ⊗≫
          (r₁ ▷ S ≫ r) ▷ A ⊗≫ r₂ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ (c ▷ S ≫ ((α_ A A S).hom ≫ A ◁ (β_ A S).hom ≫ (α_ A S A).inv ≫
          (β_ A S).hom ▷ A ≫ (α_ S A A).hom)) ⊗≫ r ▷ A ▷ A ⊗≫ r₁ ▷ A ⊗≫ r₂ := by
      rw [h₁]; monoidal
    _ = 𝟙 _ ⊗≫ ((W ⊗ S) ◁ c ≫ r ▷ (A ⊗ A)) ⊗≫ r₁ ▷ A ⊗≫ r₂ := by
      rw [← braiding_tensor_left_hom, braiding_naturality_left, braiding_tensorUnit_left]
      monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end DefectTQFT.Walls
