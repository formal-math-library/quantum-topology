import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

universe u v w
open CategoryTheory MonoidalCategory

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

variable {C D : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [Category D]
  [MonoidalLeftAction C D]

/-- `(s⁺_X)_{Y,m} : X ⊙ (Y ⊙ m) → (X ⊗ Y) ⊙ m → (Y ⊗ X) ⊙ m → Y ⊙ (X ⊙ m)` through `c_{X,Y}`:
the lineator (direction `δₗ`) of `H⁺(X) = actionLeft D X` as a `C`-module endofunctor of `D`.
See more: Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*, §8.7, equation (8.20).
Catalogue: qt-con-the-functors-h-and-h-from-a-braided-tensor-category-to-the-d. -/
@[simps]
def hPlusLineator (X Y : C) (m : D) : X ⊙ₗ Y ⊙ₗ m ≅ Y ⊙ₗ X ⊙ₗ m where
  hom := (αₗ X Y m).inv ≫ (β_ X Y).hom ⊵ₗ m ≫ (αₗ Y X m).hom
  inv := (αₗ Y X m).inv ≫ (β_ X Y).inv ⊵ₗ m ≫ (αₗ X Y m).hom

/-- `(s⁻_X)_{Y,m}`: as `hPlusLineator`, through `c_{Y,X}⁻¹ : X ⊗ Y → Y ⊗ X`; the lineator of
`H⁻(X) = actionLeft D X`.
See more: Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*, §8.7, equation (8.20).
Catalogue: qt-con-the-functors-h-and-h-from-a-braided-tensor-category-to-the-d. -/
@[simps]
def hMinusLineator (X Y : C) (m : D) : X ⊙ₗ Y ⊙ₗ m ≅ Y ⊙ₗ X ⊙ₗ m where
  hom := (αₗ X Y m).inv ≫ (β_ Y X).inv ⊵ₗ m ≫ (αₗ Y X m).hom
  inv := (αₗ Y X m).inv ≫ (β_ Y X).hom ⊵ₗ m ≫ (αₗ X Y m).hom

/-- `H⁺(X) = (actionLeft D X, s⁺_X)` as a `C`-module endofunctor of `D`: the lineator `δₗ` is
`hPlusLineator X` and `μₗ` its inverse; the laws follow from the hexagon and the action pentagon.
See more: Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*, §8.7, equation (8.20).
Catalogue: qt-con-the-functors-h-and-h-from-a-braided-tensor-category-to-the-d. -/
@[instance_reducible]
def hPlusLeftLinear (X : C) : (actionLeft D X).LeftLinear C where
  μₗ Y m := (hPlusLineator X Y m).inv
  μₗ_naturality_left := by
    intro c c' f d
    show f ⊵ₗ (X ⊙ₗ d) ≫ (hPlusLineator X c' d).inv = (hPlusLineator X c d).inv ≫ X ⊴ₗ f ⊵ₗ d
    have h : f ⊵ₗ (X ⊙ₗ d) ≫ (αₗ c' X d).inv = (αₗ c X d).inv ≫ (f ▷ X) ⊵ₗ d := by
      simp only [actionHomLeft_action, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hPlusLineator_inv, hPlusLineator_inv, reassoc_of% h, ← comp_actionHomLeft_assoc,
      BraidedCategory.braiding_inv_naturality_left]
    simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  μₗ_naturality_right := by
    intro c d d' f
    show c ⊴ₗ X ⊴ₗ f ≫ (hPlusLineator X c d').inv = (hPlusLineator X c d).inv ≫ X ⊴ₗ c ⊴ₗ f
    have h (a b : C) : a ⊴ₗ b ⊴ₗ f ≫ (αₗ a b d').inv = (αₗ a b d).inv ≫ (a ⊗ b) ⊴ₗ f := by
      simp only [tensor_actionHomRight, Iso.inv_hom_id_assoc]
    rw [hPlusLineator_inv, hPlusLineator_inv, reassoc_of% h, action_exchange_assoc]
    simp only [tensor_actionHomRight, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  μₗ_associativity := by
    intro c c' d
    show (hPlusLineator X (c ⊗ c') d).inv ≫ X ⊴ₗ (αₗ c c' d).hom = (αₗ c c' (X ⊙ₗ d)).hom ≫
      c ⊴ₗ (hPlusLineator X c' d).inv ≫ (hPlusLineator X c (c' ⊙ₗ d)).inv
    have p₁ (a b e : C) : (α_ a b e).hom ⊵ₗ d = (αₗ (a ⊗ b) e d).hom ≫ (αₗ a b (e ⊙ₗ d)).hom ≫
        a ⊴ₗ (αₗ b e d).inv ≫ (αₗ a (b ⊗ e) d).inv := by
      simp only [← associator_actionHom_assoc, actionHomRight_hom_inv_assoc, Iso.hom_inv_id,
        Category.comp_id]
    have p₂ (a b e : C) : (α_ a b e).inv ⊵ₗ d = (αₗ a (b ⊗ e) d).hom ≫ a ⊴ₗ (αₗ b e d).hom ≫
        (αₗ a b (e ⊙ₗ d)).inv ≫ (αₗ (a ⊗ b) e d).inv := by
      rw [← cancel_epi ((α_ a b e).hom ⊵ₗ d), hom_inv_actionHomLeft, p₁]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, actionHomRight_inv_hom_assoc,
        Iso.hom_inv_id_assoc, Iso.hom_inv_id]
    simp only [hPlusLineator_inv, BraidedCategory.braiding_tensor_right_inv, comp_actionHomLeft, p₁,
      whiskerLeft_actionHomLeft, p₂, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id, actionHomRight_inv_hom, actionHomRight_comp, actionHomLeft_action]
  μₗ_unitality := by
    intro d
    show (λₗ (X ⊙ₗ d)).hom = (hPlusLineator X (𝟙_ C) d).inv ≫ X ⊴ₗ (λₗ d).hom
    have u : (ρ_ X).inv ⊵ₗ d = X ⊴ₗ (λₗ d).inv ≫ (αₗ X (𝟙_ C) d).inv := by
      rw [← cancel_epi ((ρ_ X).hom ⊵ₗ d), hom_inv_actionHomLeft]
      simp only [rightUnitor_actionHom, Category.assoc, actionHomRight_hom_inv_assoc,
        Iso.hom_inv_id]
    simp only [hPlusLineator_inv, braiding_inv_tensorUnit_right, comp_actionHomLeft,
      leftUnitor_actionHom, u, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc, actionHomRight_inv_hom]
  δₗ Y m := (hPlusLineator X Y m).hom
  δₗ_naturality_left := by
    intro c c' f d
    show X ⊴ₗ f ⊵ₗ d ≫ (hPlusLineator X c' d).hom = (hPlusLineator X c d).hom ≫ f ⊵ₗ (X ⊙ₗ d)
    have h : X ⊴ₗ f ⊵ₗ d ≫ (αₗ X c' d).inv = (αₗ X c d).inv ≫ (X ◁ f) ⊵ₗ d := by
      simp only [whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
    rw [hPlusLineator_hom, hPlusLineator_hom, reassoc_of% h, ← comp_actionHomLeft_assoc,
      BraidedCategory.braiding_naturality_right]
    simp only [comp_actionHomLeft, Category.assoc, actionHomLeft_action, Iso.hom_inv_id_assoc]
  δₗ_naturality_right := by
    intro c d d' f
    show X ⊴ₗ c ⊴ₗ f ≫ (hPlusLineator X c d').hom = (hPlusLineator X c d).hom ≫ c ⊴ₗ X ⊴ₗ f
    have h (a b : C) : a ⊴ₗ b ⊴ₗ f ≫ (αₗ a b d').inv = (αₗ a b d).inv ≫ (a ⊗ b) ⊴ₗ f := by
      simp only [tensor_actionHomRight, Iso.inv_hom_id_assoc]
    rw [hPlusLineator_hom, hPlusLineator_hom, reassoc_of% h, action_exchange_assoc]
    simp only [tensor_actionHomRight, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  δₗ_associativity := by
    intro c c' d
    show (hPlusLineator X (c ⊗ c') d).hom ≫ (αₗ c c' (X ⊙ₗ d)).hom = X ⊴ₗ (αₗ c c' d).hom ≫
      (hPlusLineator X c (c' ⊙ₗ d)).hom ≫ c ⊴ₗ (hPlusLineator X c' d).hom
    have p₁ (a b e : C) : (α_ a b e).hom ⊵ₗ d = (αₗ (a ⊗ b) e d).hom ≫ (αₗ a b (e ⊙ₗ d)).hom ≫
        a ⊴ₗ (αₗ b e d).inv ≫ (αₗ a (b ⊗ e) d).inv := by
      simp only [← associator_actionHom_assoc, actionHomRight_hom_inv_assoc, Iso.hom_inv_id,
        Category.comp_id]
    have p₂ (a b e : C) : (α_ a b e).inv ⊵ₗ d = (αₗ a (b ⊗ e) d).hom ≫ a ⊴ₗ (αₗ b e d).hom ≫
        (αₗ a b (e ⊙ₗ d)).inv ≫ (αₗ (a ⊗ b) e d).inv := by
      rw [← cancel_epi ((α_ a b e).hom ⊵ₗ d), hom_inv_actionHomLeft, p₁]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, actionHomRight_inv_hom_assoc,
        Iso.hom_inv_id_assoc, Iso.hom_inv_id]
    simp only [hPlusLineator_hom, BraidedCategory.braiding_tensor_right_hom, comp_actionHomLeft, p₂,
      p₁, whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id, actionHomLeft_action, actionHomRight_comp]
  δₗ_unitality_inv := by
    intro d
    show (λₗ (X ⊙ₗ d)).inv = X ⊴ₗ (λₗ d).inv ≫ (hPlusLineator X (𝟙_ C) d).hom
    have u : (λ_ X).inv ⊵ₗ d = (λₗ (X ⊙ₗ d)).inv ≫ (αₗ (𝟙_ C) X d).inv := by
      rw [← cancel_epi ((λ_ X).hom ⊵ₗ d), hom_inv_actionHomLeft]
      simp only [leftUnitor_actionHom, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
    simp only [hPlusLineator_hom, braiding_tensorUnit_right, comp_actionHomLeft,
      rightUnitor_actionHom, u, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc, actionHomRight_inv_hom_assoc]
  μₗ_comp_δₗ c d := (hPlusLineator X c d).inv_hom_id
  δₗ_comp_μₗ c d := (hPlusLineator X c d).hom_inv_id

/-- `H⁻(X) = (actionLeft D X, s⁻_X)` as a `C`-module endofunctor of `D`: `δₗ` is
`hMinusLineator X`, `μₗ` its inverse (the laws are those of `hPlusLeftLinear` for the reversed
braiding `c'_{X,Y} = c_{Y,X}⁻¹`, whose `s⁺` is `s⁻`).
See more: Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*, §8.7, equation (8.20).
Catalogue: qt-con-the-functors-h-and-h-from-a-braided-tensor-category-to-the-d. -/
@[instance_reducible]
def hMinusLeftLinear (X : C) : (actionLeft D X).LeftLinear C :=
  { @hPlusLeftLinear C D _ _ (reverseBraiding C) _ _ X with
    μₗ Y m := (hMinusLineator X Y m).inv
    δₗ Y m := (hMinusLineator X Y m).hom }

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
