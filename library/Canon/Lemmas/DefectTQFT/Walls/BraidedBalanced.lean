/-
Balanced morphisms out of a product of two pairs in a braided category.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Balanced morphisms out of `(N ⊗ K) ⊗ (N' ⊗ K')`

In a braided category a morphism `p : N ⊗ N' ⟶ P` balanced for an algebra `A` and a morphism
`p' : K ⊗ K' ⟶ Q` balanced for `B` give, after the middle exchange `tensorμ`, a morphism that is
balanced for both, as soon as `A` centralizes `K`.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A B N K N' K' P Q : C}

/-- An action on the first factor of the first pair, after the middle exchange. -/
theorem left_factor (a : A ⊗ N ⟶ N) :
    ((α_ A N K).inv ≫ a ▷ K) ▷ (N' ⊗ K') ≫ tensorμ N K N' K' =
      ((α_ A N K).inv ▷ (N' ⊗ K') ≫ tensorμ (A ⊗ N) K N' K') ≫ (a ▷ N') ▷ (K ⊗ K') := by
  rw [comp_whiskerRight, Category.assoc, Category.assoc, ← tensorHom_id a K,
    tensorμ_natural_left, id_whiskerRight, tensorHom_id]

/-- An action on the first factor of the second pair, reached by moving the algebra across the
first pair, after the middle exchange. -/
theorem left_factor' (a' : A ⊗ N' ⟶ N') (hc : (β_ A K).hom ≫ (β_ K A).hom = 𝟙 _) :
    (β_ A (N ⊗ K)).hom ▷ (N' ⊗ K') ≫ (α_ _ _ _).hom ≫
        (N ⊗ K) ◁ ((α_ A N' K').inv ≫ a' ▷ K') ≫ tensorμ N K N' K' =
      ((α_ A N K).inv ▷ (N' ⊗ K') ≫ tensorμ (A ⊗ N) K N' K') ≫
        ((β_ A N).hom ▷ N' ≫ (α_ _ _ _).hom ≫ N ◁ a') ▷ (K ⊗ K') := by
  have key : (α_ A N K).inv ▷ (N' ⊗ K') ≫ tensorμ (A ⊗ N) K N' K' ≫
      ((β_ A N).hom ▷ N' ≫ (α_ _ _ _).hom) ▷ (K ⊗ K') =
      (β_ A (N ⊗ K)).hom ▷ (N' ⊗ K') ≫ (α_ _ _ _).hom ≫
        (N ⊗ K) ◁ (α_ A N' K').inv ≫ tensorμ N K (A ⊗ N') K' := by
    dsimp only [tensorμ]
    simp only [braiding_tensor_right_hom]
    calc
      _ = 𝟙 _ ⊗≫ ((A ⊗ N) ◁ (β_ K N').hom ≫ (β_ A N).hom ▷ (N' ⊗ K)) ▷ K' ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (β_ A N).hom ▷ (K ⊗ N' ⊗ K') ⊗≫
          N ◁ ((β_ A K).hom ≫ (β_ K A).hom) ▷ (N' ⊗ K') ⊗≫
            N ◁ A ◁ (β_ K N').hom ▷ K' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, hc]
        monoidal
      _ = _ := by monoidal
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← tensorHom_id a' K',
    tensorμ_natural_right, MonoidalCategory.whiskerLeft_id, tensorHom_id,
    ← Category.assoc ((β_ A N).hom ▷ N'), comp_whiskerRight _ (N ◁ a')]
  simp only [Category.assoc]
  rw [reassoc_of% key]

/-- An action on the second factor of the first pair, after the middle exchange. -/
theorem right_factor (r : K ⊗ B ⟶ K) :
    ((α_ N K B).hom ≫ N ◁ r) ▷ (N' ⊗ K') ≫ tensorμ N K N' K' =
      ((α_ N K B).hom ▷ (N' ⊗ K') ≫ tensorμ N (K ⊗ B) N' K') ≫ (N ⊗ N') ◁ (r ▷ K') := by
  rw [comp_whiskerRight, Category.assoc, Category.assoc, ← id_tensorHom N r,
    tensorμ_natural_left, id_whiskerRight, id_tensorHom]

/-- An action on the second factor of the second pair, reached by moving the algebra across that
pair, after the middle exchange. -/
theorem right_factor' (r' : K' ⊗ B ⟶ K') :
    (α_ _ _ _).hom ≫
        (N ⊗ K) ◁ ((β_ B (N' ⊗ K')).hom ≫ (α_ N' K' B).hom ≫ N' ◁ r') ≫
          tensorμ N K N' K' =
      ((α_ N K B).hom ▷ (N' ⊗ K') ≫ tensorμ N (K ⊗ B) N' K') ≫
        (N ⊗ N') ◁ ((α_ _ _ _).hom ≫ K ◁ ((β_ B K').hom ≫ r')) := by
  have key : (α_ N K B).hom ▷ (N' ⊗ K') ≫ tensorμ N (K ⊗ B) N' K' ≫
      (N ⊗ N') ◁ ((α_ K B K').hom ≫ K ◁ (β_ B K').hom) =
      (α_ _ _ _).hom ≫ (N ⊗ K) ◁ (β_ B (N' ⊗ K')).hom ≫
        (N ⊗ K) ◁ (α_ N' K' B).hom ≫ tensorμ N K N' (K' ⊗ B) := by
    dsimp only [tensorμ]
    simp only [braiding_tensor_left_hom, braiding_tensor_right_hom]
    calc
      _ = 𝟙 _ ⊗≫ N ◁ K ◁ (β_ B N').hom ▷ K' ⊗≫
          N ◁ ((β_ K N').hom ▷ (B ⊗ K') ≫ (N' ⊗ K) ◁ (β_ B K').hom) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← id_tensorHom N' r', tensorμ_natural_right, MonoidalCategory.whiskerLeft_id, id_tensorHom]
  simp only [MonoidalCategory.whiskerLeft_comp] at key
  rw [reassoc_of% key]

/-- Moving an action on the first factor of the first pair to that of the second pair. -/
theorem balanced_left (a : A ⊗ N ⟶ N) (a' : A ⊗ N' ⟶ N') (p : N ⊗ N' ⟶ P) (p' : K ⊗ K' ⟶ Q)
    (hp : a ▷ N' ≫ p = (β_ A N).hom ▷ N' ≫ (α_ _ _ _).hom ≫ N ◁ a' ≫ p)
    (hc : (β_ A K).hom ≫ (β_ K A).hom = 𝟙 _) :
    ((α_ A N K).inv ≫ a ▷ K) ▷ (N' ⊗ K') ≫ tensorμ N K N' K' ≫ (p ⊗ₘ p') =
      (β_ A (N ⊗ K)).hom ▷ (N' ⊗ K') ≫ (α_ _ _ _).hom ≫
        (N ⊗ K) ◁ ((α_ A N' K').inv ≫ a' ▷ K') ≫ tensorμ N K N' K' ≫ (p ⊗ₘ p') := by
  rw [reassoc_of% (left_factor (K := K) (N' := N') (K' := K') a),
    reassoc_of% (left_factor' (N := N) (K' := K') a' hc)]
  have w : ∀ {X : C} (f : X ⟶ N ⊗ N'), f ▷ (K ⊗ K') ≫ (p ⊗ₘ p') = (f ≫ p) ⊗ₘ p' := fun f => by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [w, w, hp]
  simp only [Category.assoc]

/-- Moving an action on the second factor of the first pair to that of the second pair. -/
theorem balanced_right (r : K ⊗ B ⟶ K) (r' : K' ⊗ B ⟶ K') (p : N ⊗ N' ⟶ P)
    (p' : K ⊗ K' ⟶ Q)
    (hp : r ▷ K' ≫ p' = (α_ _ _ _).hom ≫ K ◁ ((β_ B K').hom ≫ r') ≫ p') :
    ((α_ N K B).hom ≫ N ◁ r) ▷ (N' ⊗ K') ≫ tensorμ N K N' K' ≫ (p ⊗ₘ p') =
      (α_ _ _ _).hom ≫
        (N ⊗ K) ◁ ((β_ B (N' ⊗ K')).hom ≫ (α_ N' K' B).hom ≫ N' ◁ r') ≫
          tensorμ N K N' K' ≫ (p ⊗ₘ p') := by
  rw [reassoc_of% (right_factor (N := N) (N' := N') (K' := K') r),
    reassoc_of% (right_factor' (N := N) (K := K) (N' := N') r')]
  have w : ∀ {X : C} (f : X ⟶ K ⊗ K'), (N ⊗ N') ◁ f ≫ (p ⊗ₘ p') = p ⊗ₘ (f ≫ p') := fun f => by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [w, w, hp]
  simp only [Category.assoc]

/-- An action on the first factor of the first pair gives the action on the product. -/
theorem outer_left (a : A ⊗ N ⟶ N) (a'' : A ⊗ P ⟶ P) (p : N ⊗ N' ⟶ P) (p' : K ⊗ K' ⟶ Q)
    (hp : (α_ A N N').inv ≫ a ▷ N' ≫ p = A ◁ p ≫ a'') :
    (α_ A (N ⊗ K) (N' ⊗ K')).inv ≫ ((α_ A N K).inv ≫ a ▷ K) ▷ (N' ⊗ K') ≫
        tensorμ N K N' K' ≫ (p ⊗ₘ p') =
      A ◁ (tensorμ N K N' K' ≫ (p ⊗ₘ p')) ≫ (α_ A P Q).inv ≫ a'' ▷ Q := by
  rw [comp_whiskerRight, Category.assoc]
  rw [← tensorHom_id a K, tensorμ_natural_left_assoc, id_whiskerRight, tensorHom_comp_tensorHom,
    Category.id_comp]
  rw [show a ▷ N' ≫ p = (α_ A N N').hom ≫ A ◁ p ≫ a'' from
    (Iso.inv_comp_eq _).1 hp]
  have key : (α_ A (N ⊗ K) (N' ⊗ K')).inv ≫ (α_ A N K).inv ▷ (N' ⊗ K') ≫
      tensorμ (A ⊗ N) K N' K' ≫ (α_ A N N').hom ▷ (K ⊗ K') =
      A ◁ tensorμ N K N' K' ≫ (α_ A _ _).inv := by
    dsimp only [tensorμ]
    monoidal
  have split : ((α_ A N N').hom ≫ A ◁ p ≫ a'') ⊗ₘ p' =
      (α_ A N N').hom ▷ (K ⊗ K') ≫ ((A ◁ p) ⊗ₘ p') ≫ a'' ▷ Q := by
    rw [← tensorHom_id, ← tensorHom_id a'', tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  rw [split, reassoc_of% key, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  congr 1
  calc
    _ = (α_ A (N ⊗ N') (K ⊗ K')).inv ≫ ((A ◁ p) ⊗ₘ p') ≫ a'' ▷ Q := rfl
    _ = _ := by
      rw [← id_tensorHom A p, ← associator_inv_naturality_assoc, id_tensorHom]

/-- An action on the second factor of the second pair gives the action on the product. -/
theorem outer_right (r' : K' ⊗ B ⟶ K') (r'' : Q ⊗ B ⟶ Q) (p : N ⊗ N' ⟶ P) (p' : K ⊗ K' ⟶ Q)
    (hp : (α_ K K' B).hom ≫ K ◁ r' ≫ p' = p' ▷ B ≫ r'') :
    (α_ (N ⊗ K) (N' ⊗ K') B).hom ≫ (N ⊗ K) ◁ ((α_ N' K' B).hom ≫ N' ◁ r') ≫
        tensorμ N K N' K' ≫ (p ⊗ₘ p') =
      (tensorμ N K N' K' ≫ (p ⊗ₘ p')) ▷ B ≫ (α_ P Q B).hom ≫ P ◁ r'' := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← id_tensorHom N' r', tensorμ_natural_right_assoc, MonoidalCategory.whiskerLeft_id,
    tensorHom_comp_tensorHom, Category.id_comp]
  rw [show K ◁ r' ≫ p' = (α_ K K' B).inv ≫ p' ▷ B ≫ r'' from
    (Iso.eq_inv_comp _).2 hp]
  have key : (α_ (N ⊗ K) (N' ⊗ K') B).hom ≫ (N ⊗ K) ◁ (α_ N' K' B).hom ≫
      tensorμ N K N' (K' ⊗ B) ≫ (N ⊗ N') ◁ (α_ K K' B).inv =
      tensorμ N K N' K' ▷ B ≫ (α_ _ _ B).hom := by
    dsimp only [tensorμ]
    monoidal
  have split : p ⊗ₘ ((α_ K K' B).inv ≫ p' ▷ B ≫ r'') =
      (N ⊗ N') ◁ (α_ K K' B).inv ≫ (p ⊗ₘ (p' ▷ B)) ≫ P ◁ r'' := by
    rw [← id_tensorHom, ← id_tensorHom P r'', tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  rw [split, reassoc_of% key, comp_whiskerRight, Category.assoc]
  congr 1
  rw [← tensorHom_id p' B, ← associator_naturality_assoc, tensorHom_id]

end DefectTQFT.Walls
