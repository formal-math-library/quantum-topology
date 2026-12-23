/-
Moving an object between the two factors of a tensor product in a symmetric category.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Moving an object between two tensor factors

In a monoidal category an isomorphism `e : w ≅ w'` moves `w` from the first factor of
`(c ⊗ (𝟙 ⊗ w)) ⊗ d` to the second, `c ⊗ ((w' ⊗ 𝟙) ⊗ d)`: this is the degreewise balancing of
two exterior tensor products of families along maps of index types.

* `FamilyDual.move`: this isomorphism, natural (`move_naturality`), unital (`move_triangle`),
  associative (`move_pentagon`) and, in a symmetric category, compatible with the interchange
  of tensor factors (`move_tensor_left`, `move_tensor_right`).
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory MonoidalCategory

universe v u

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- `w` moved from the first factor to the second along `e : w ≅ w'`. -/
def move (c d : V) {w w' : V} (e : w ≅ w') :
    (c ⊗ (𝟙_ V ⊗ w)) ⊗ d ≅ c ⊗ ((w' ⊗ 𝟙_ V) ⊗ d) :=
  α_ _ _ _ ≪≫ whiskerLeftIso c (whiskerRightIso (λ_ w ≪≫ e ≪≫ (ρ_ w').symm) d)

/-- The move as an associator and a whiskered morphism. -/
theorem move_hom (c d : V) {w w' : V} (e : w ≅ w') :
    (move c d e).hom =
      (α_ c (𝟙_ V ⊗ w) d).hom ≫ c ◁ (((λ_ w).hom ≫ e.hom ≫ (ρ_ w').inv) ▷ d) :=
  rfl

/-- Moving is natural. -/
theorem move_naturality {c c' d d' w w' z z' : V} (f : c ⟶ c') (h : d ⟶ d') {g : w ⟶ z}
    {g' : w' ⟶ z'} {e : w ≅ w'} {e' : z ≅ z'} (hg : g ≫ e'.hom = e.hom ≫ g') :
    ((f ⊗ₘ (𝟙 (𝟙_ V) ⊗ₘ g)) ⊗ₘ h) ≫ (move c' d' e').hom =
      (move c d e).hom ≫ (f ⊗ₘ ((g' ⊗ₘ 𝟙 (𝟙_ V)) ⊗ₘ h)) := by
  have hφ : (𝟙 (𝟙_ V) ⊗ₘ g) ≫ (λ_ z).hom ≫ e'.hom ≫ (ρ_ z').inv =
      ((λ_ w).hom ≫ e.hom ≫ (ρ_ w').inv) ≫ (g' ⊗ₘ 𝟙 (𝟙_ V)) := by
    simp [reassoc_of% hg]
  rw [move_hom, move_hom]
  generalize (λ_ w).hom ≫ e.hom ≫ (ρ_ w').inv = φ at *
  generalize (λ_ z).hom ≫ e'.hom ≫ (ρ_ z').inv = φ' at *
  rw [associator_naturality_assoc, ← id_tensorHom c', ← id_tensorHom c, ← tensorHom_id φ',
    ← tensorHom_id φ]
  simp only [tensorHom_comp_tensorHom, Category.assoc, Category.comp_id, Category.id_comp, hφ]

/-- Moving the unit is absorbing it. -/
theorem move_triangle (c d : V) :
    (move c d (Iso.refl (𝟙_ V))).hom ≫ c ◁ ((λ_ (𝟙_ V)).hom ▷ d ≫ (λ_ d).hom) =
      ((c ◁ (λ_ (𝟙_ V)).hom) ≫ (ρ_ c).hom) ▷ d := by
  simp [move]
  monoidal

section Symmetric

variable [SymmetricCategory V]

/-- Moving a tensor product is moving the second object and then the first. -/
theorem move_pentagon (c d : V) {w w' z z' : V} (e : w ≅ w') (e' : z ≅ z') :
    ((c ◁ ((((λ_ (𝟙_ V)).inv ⊗ₘ 𝟙 (w ⊗ z))) ≫ tensorδ (𝟙_ V) w (𝟙_ V) z)) ≫
        (α_ c (𝟙_ V ⊗ w) (𝟙_ V ⊗ z)).inv) ▷ d ≫
      (move (c ⊗ (𝟙_ V ⊗ w)) d e').hom ≫ (move c ((z' ⊗ 𝟙_ V) ⊗ d) e).hom =
      (move c d (e ⊗ᵢ e')).hom ≫
        c ◁ (((𝟙 (w' ⊗ z') ⊗ₘ (λ_ (𝟙_ V)).inv) ≫ tensorδ w' (𝟙_ V) z' (𝟙_ V)) ▷ d ≫
          (α_ (w' ⊗ 𝟙_ V) (z' ⊗ 𝟙_ V) d).hom) := by
  calc _ = 𝟙 _ ⊗≫ c ◁ ((w ◁ e'.hom ≫ e.hom ▷ z') ▷ d) ⊗≫ 𝟙 _ := by
        simp [move, tensorδ]
        monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp [move, tensorδ, tensorHom_def, braiding_inv_tensorUnit_left]
        monoidal

/-- Moving inside the first of two pairs is moving inside their product, after crossing. -/
theorem move_tensor_left (c₁ c₂ d₁ d₂ : V) {w w' : V} (e : w ≅ w') :
    (move c₁ d₁ e).hom ▷ (c₂ ⊗ d₂) ≫ tensorμ c₁ ((w' ⊗ 𝟙_ V) ⊗ d₁) c₂ d₂ =
      tensorμ (c₁ ⊗ (𝟙_ V ⊗ w)) d₁ c₂ d₂ ≫
        (((α_ c₁ (𝟙_ V ⊗ w) c₂).hom ≫ c₁ ◁ (β_ (𝟙_ V ⊗ w) c₂).hom ≫
          (α_ c₁ c₂ (𝟙_ V ⊗ w)).inv) ⊗ₘ 𝟙 (d₁ ⊗ d₂)) ≫
          (move (c₁ ⊗ c₂) (d₁ ⊗ d₂) e).hom ≫
            (𝟙 (c₁ ⊗ c₂) ⊗ₘ (α_ (w' ⊗ 𝟙_ V) d₁ d₂).inv) := by
  rw [move_hom, move_hom]
  generalize (λ_ w).hom ≫ e.hom ≫ (ρ_ w').inv = φ
  generalize 𝟙_ V ⊗ w = x at *
  generalize w' ⊗ 𝟙_ V = y at *
  calc _ = 𝟙 _ ⊗≫ c₁ ◁ φ ▷ d₁ ▷ c₂ ▷ d₂ ⊗≫ c₁ ◁ (β_ (y ⊗ d₁) c₂).hom ▷ d₂ ⊗≫ 𝟙 _ := by
        simp [tensorμ]; monoidal
    _ = 𝟙 _ ⊗≫ c₁ ◁ ((β_ (x ⊗ d₁) c₂).hom ≫ c₂ ◁ (φ ▷ d₁)) ▷ d₂ ⊗≫ 𝟙 _ := by
        rw [← BraidedCategory.braiding_naturality_left (φ ▷ d₁) c₂]; monoidal
    _ = _ := by simp [tensorμ, BraidedCategory.braiding_tensor_left_hom]; monoidal

/-- Moving inside the second of two pairs is moving inside their product, then crossing. -/
theorem move_tensor_right (c₁ c₂ d₁ d₂ : V) {w w' : V} (e : w ≅ w') :
    (c₁ ⊗ d₁) ◁ (move c₂ d₂ e).hom ≫ tensorμ c₁ d₁ c₂ ((w' ⊗ 𝟙_ V) ⊗ d₂) =
      tensorμ c₁ d₁ (c₂ ⊗ (𝟙_ V ⊗ w)) d₂ ≫
        ((α_ c₁ c₂ (𝟙_ V ⊗ w)).inv ⊗ₘ 𝟙 (d₁ ⊗ d₂)) ≫
          (move (c₁ ⊗ c₂) (d₁ ⊗ d₂) e).hom ≫
            (𝟙 (c₁ ⊗ c₂) ⊗ₘ ((α_ (w' ⊗ 𝟙_ V) d₁ d₂).inv ≫
              (β_ (w' ⊗ 𝟙_ V) d₁).hom ▷ d₂ ≫ (α_ d₁ (w' ⊗ 𝟙_ V) d₂).hom)) := by
  rw [move_hom, move_hom]
  generalize (λ_ w).hom ≫ e.hom ≫ (ρ_ w').inv = φ
  generalize 𝟙_ V ⊗ w = x at *
  generalize w' ⊗ 𝟙_ V = y at *
  calc _ = 𝟙 _ ⊗≫ c₁ ◁ (d₁ ◁ c₂ ◁ φ ▷ d₂) ⊗≫ c₁ ◁ (β_ d₁ c₂).hom ▷ (y ⊗ d₂) ⊗≫ 𝟙 _ := by
        simp [tensorμ]; monoidal
    _ = 𝟙 _ ⊗≫ c₁ ◁ (((d₁ ⊗ c₂) ◁ φ ≫ (β_ d₁ c₂).hom ▷ y) ▷ d₂) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ c₁ ◁ (β_ d₁ c₂).hom ▷ (x ⊗ d₂) ⊗≫
          (c₁ ⊗ c₂) ◁ ((d₁ ◁ φ ≫ (β_ d₁ y).hom ≫ (β_ y d₁).hom) ▷ d₂) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, SymmetricCategory.symmetry, Category.comp_id]; monoidal
    _ = _ := by
        rw [← Category.assoc (d₁ ◁ φ), BraidedCategory.braiding_naturality_right]
        simp only [tensorμ, BraidedCategory.braiding_tensor_right_hom, tensorHom_def]
        monoidal

end Symmetric

end BraidedDualizability.FamilyDual
