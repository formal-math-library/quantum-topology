/-
Exchange identities in symmetric monoidal categories.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Balancings and middle-four exchanges

In a symmetric monoidal category a middle object moved between the factors of two tensor
products commutes with the middle-four exchange, up to the braidings that it passes.

* `FamilyDual.tensorμ_balancing_left`, `FamilyDual.balancing_tensorμ_left`: for the exchange
  with the acting objects on the left.
* `FamilyDual.tensorμ_balancing_right`, `FamilyDual.balancing_tensorμ_right`: on the right.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory MonoidalCategory

universe v u

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  {A A' B B' : V}

/-- Moving a middle object between the left factors is moving it between the right ones. -/
theorem tensorμ_balancing_left (r : A ⟶ A') (e : A' ⟶ B) (e₁ : A ⟶ B) (he : r ≫ e = e₁)
    (c₁ c₂ m n : V) :
    tensorμ (c₁ ⊗ A) m c₂ n ≫ ((α_ c₁ A c₂).hom ≫ c₁ ◁ (e₁ ▷ c₂)) ▷ (m ⊗ n) =
      ((α_ c₁ A m).hom ≫ c₁ ◁ ((β_ A m).hom ≫ m ◁ r) ≫ (α_ c₁ m A').inv) ▷ (c₂ ⊗ n) ≫
        (α_ (c₁ ⊗ m) A' (c₂ ⊗ n)).hom ≫ (c₁ ⊗ m) ◁ (e ▷ (c₂ ⊗ n)) ≫
          (c₁ ⊗ m) ◁ (α_ B c₂ n).inv ≫ tensorμ c₁ m (B ⊗ c₂) n := by
  subst he
  have hμ := tensorμ_natural_left (c₁ ◁ (r ≫ e)) (𝟙 m) c₂ n
  have hβ := BraidedCategory.braiding_naturality_left (r ≫ e) m
  calc _ = (c₁ ◁ (r ≫ e)) ▷ m ▷ (c₂ ⊗ n) ≫ tensorμ (c₁ ⊗ B) m c₂ n ≫
        (α_ c₁ B c₂).hom ▷ (m ⊗ n) := by
          simp only [id_whiskerRight, tensorHom_id] at hμ
          rw [reassoc_of% hμ, ← comp_whiskerRight]
          simp
    _ = (c₁ ◁ (r ≫ e)) ▷ m ▷ (c₂ ⊗ n) ≫ ((α_ c₁ B m).hom ≫ c₁ ◁ (β_ B m).hom ≫
          (α_ c₁ m B).inv) ▷ (c₂ ⊗ n) ≫ (α_ (c₁ ⊗ m) B (c₂ ⊗ n)).hom ≫
            (c₁ ⊗ m) ◁ (α_ B c₂ n).inv ≫ tensorμ c₁ m (B ⊗ c₂) n := by
          congr 1
          simp only [tensorμ, BraidedCategory.braiding_tensor_right_hom]
          symm
          calc _ = 𝟙 _ ⊗≫ c₁ ◁ ((β_ B m).hom ≫ (β_ m B).hom) ▷ c₂ ▷ n ⊗≫
                c₁ ◁ B ◁ (β_ m c₂).hom ▷ n ⊗≫ 𝟙 _ := by monoidal
            _ = _ := by rw [SymmetricCategory.symmetry]; monoidal
    _ = 𝟙 _ ⊗≫ (c₁ ◁ ((r ≫ e) ▷ m ≫ (β_ B m).hom)) ▷ (c₂ ⊗ n) ⊗≫
          tensorμ c₁ m (B ⊗ c₂) n := by monoidal
    _ = _ := by rw [hβ]; monoidal

/-- Moving a middle object between the factors on the right commutes with the exchange, up to
its braiding with the left object. -/
theorem balancing_tensorμ_left (e : A' ⟶ B) (c₁ c₂ m n : V) :
    tensorμ c₁ (m ⊗ A') c₂ n ≫ (c₁ ⊗ c₂) ◁ ((α_ m A' n).hom ≫ m ◁ (e ▷ n)) =
      (α_ c₁ m A').inv ▷ (c₂ ⊗ n) ≫ (α_ (c₁ ⊗ m) A' (c₂ ⊗ n)).hom ≫
        (c₁ ⊗ m) ◁ (e ▷ (c₂ ⊗ n)) ≫
          (c₁ ⊗ m) ◁ ((α_ B c₂ n).inv ≫ (β_ B c₂).hom ▷ n ≫ (α_ c₂ B n).hom) ≫
            tensorμ c₁ m c₂ (B ⊗ n) := by
  simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom]
  have hβ := BraidedCategory.braiding_naturality_left e c₂
  calc _ = 𝟙 _ ⊗≫ c₁ ◁ m ◁ (β_ A' c₂).hom ▷ n ⊗≫
        (c₁ ◁ ((β_ m c₂).hom ▷ A' ≫ (c₂ ⊗ m) ◁ e)) ▷ n ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ c₁ ◁ m ◁ ((β_ A' c₂).hom ≫ c₂ ◁ e) ▷ n ⊗≫
        c₁ ◁ (β_ m c₂).hom ▷ B ▷ n ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ c₁ ◁ m ◁ (e ▷ c₂ ≫ (β_ B c₂).hom) ▷ n ⊗≫
        c₁ ◁ (β_ m c₂).hom ▷ B ▷ n ⊗≫ 𝟙 _ := by rw [hβ]
    _ = _ := by monoidal

/-- Moving a middle object between the right factors is moving it between the left ones. -/
theorem tensorμ_balancing_right (e : A' ⟶ B) (r : B ⟶ B') (e₂ : A' ⟶ B') (he : e ≫ r = e₂)
    (m n d₁ d₂ : V) :
    tensorμ m (d₁ ⊗ A') n d₂ ≫ (m ⊗ n) ◁ ((α_ d₁ A' d₂).hom ≫ d₁ ◁ (e₂ ▷ d₂)) =
      (α_ m d₁ A').inv ▷ (n ⊗ d₂) ≫ (α_ (m ⊗ d₁) A' (n ⊗ d₂)).hom ≫
        (m ⊗ d₁) ◁ (e ▷ (n ⊗ d₂)) ≫
          (m ⊗ d₁) ◁ ((α_ B n d₂).inv ≫ ((β_ B n).hom ≫ n ◁ r) ▷ d₂ ≫ (α_ n B' d₂).hom) ≫
            tensorμ m d₁ n (B' ⊗ d₂) := by
  subst he
  simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom]
  have hβ := BraidedCategory.braiding_naturality_left (e ≫ r) n
  calc _ = 𝟙 _ ⊗≫ m ◁ d₁ ◁ (β_ A' n).hom ▷ d₂ ⊗≫
        (m ◁ ((β_ d₁ n).hom ▷ A' ≫ (n ⊗ d₁) ◁ (e ≫ r))) ▷ d₂ ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ m ◁ d₁ ◁ ((β_ A' n).hom ≫ n ◁ (e ≫ r)) ▷ d₂ ⊗≫
        m ◁ (β_ d₁ n).hom ▷ B' ▷ d₂ ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ m ◁ d₁ ◁ ((e ≫ r) ▷ n ≫ (β_ B' n).hom) ▷ d₂ ⊗≫
        m ◁ (β_ d₁ n).hom ▷ B' ▷ d₂ ⊗≫ 𝟙 _ := by rw [hβ]
    _ = 𝟙 _ ⊗≫ m ◁ d₁ ◁ (e ▷ n ≫ (r ▷ n ≫ (β_ B' n).hom)) ▷ d₂ ⊗≫
        m ◁ (β_ d₁ n).hom ▷ B' ▷ d₂ ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [BraidedCategory.braiding_naturality_left r n]; monoidal

/-- Moving a middle object between the factors on the left commutes with the exchange, up to
its braiding with the right object. -/
theorem balancing_tensorμ_right (e : A' ⟶ B) (m n d₁ d₂ : V) :
    tensorμ (m ⊗ A') d₁ n d₂ ≫ ((α_ m A' n).hom ≫ m ◁ (e ▷ n)) ▷ (d₁ ⊗ d₂) =
      ((α_ m A' d₁).hom ≫ m ◁ (β_ A' d₁).hom ≫ (α_ m d₁ A').inv) ▷ (n ⊗ d₂) ≫
        (α_ (m ⊗ d₁) A' (n ⊗ d₂)).hom ≫ (m ⊗ d₁) ◁ (e ▷ (n ⊗ d₂)) ≫
          (m ⊗ d₁) ◁ (α_ B n d₂).inv ≫ tensorμ m d₁ (B ⊗ n) d₂ := by
  simpa using tensorμ_balancing_left (𝟙 A') e e (Category.id_comp e) m n d₁ d₂

end BraidedDualizability.FamilyDual
