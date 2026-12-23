import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# A product isomorphic to the tensor product

Let `s` be a product on the objects of a monoidal category that is isomorphic to the tensor product,
with the associativity and unit isomorphisms of the latter.  The pentagon and the triangle commute
for it, and a monoidal functor carries tensor products to it with their associativity isomorphisms.

## Main results

* `CategoryTheory.TransportedProduct.pentagon`: the pentagon.
* `CategoryTheory.TransportedProduct.triangle`: the triangle.
* `CategoryTheory.TransportedProduct.associator_map`: the associativity isomorphisms and a monoidal
  functor.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.TransportedProduct

variable {C : Type*} [Category* C] [MonoidalCategory C] (s : C → C → C) (φ : ∀ X Y, s X Y ≅ X ⊗ Y)

/-- A product isomorphic to the tensor product, with the associativity isomorphism of the latter,
satisfies the pentagon. -/
theorem pentagon (W X Y Z : C)
    (a : ∀ X Y Z, s (s X Y) Z ⟶ s X (s Y Z))
    (m : ∀ {X X' Y Y'}, (X ⟶ X') → (Y ⟶ Y') → (s X Y ⟶ s X' Y'))
    (hm : ∀ {X X' Y Y'} (f : X ⟶ X') (g : Y ⟶ Y'), m f g = (φ X Y).hom ≫ (f ⊗ₘ g) ≫ (φ X' Y').inv)
    (ha : ∀ X Y Z, a X Y Z = (φ (s X Y) Z).hom ≫ (φ X Y).hom ▷ Z ≫ (α_ X Y Z).hom ≫
      X ◁ (φ Y Z).inv ≫ (φ X (s Y Z)).inv) :
    m (a W X Y) (𝟙 Z) ≫ a W (s X Y) Z ≫ m (𝟙 W) (a X Y Z) = a (s W X) Y Z ≫ a W X (s Y Z) := by
  simp only [hm, ha, tensorHom_id, id_tensorHom, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc W ((φ X Y).inv ▷ Z), inv_hom_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, whisker_exchange_assoc,
    associator_naturality_right_assoc, pentagon_assoc, associator_naturality_left_assoc]

/-- A product isomorphic to the tensor product, with the isomorphisms of the latter, satisfies the
triangle. -/
theorem triangle (X Y : C) (a : s (s X (𝟙_ C)) Y ⟶ s X (s (𝟙_ C) Y)) :
    a = (φ (s X (𝟙_ C)) Y).hom ≫ (φ X (𝟙_ C)).hom ▷ Y ≫ (α_ X (𝟙_ C) Y).hom ≫
        X ◁ (φ (𝟙_ C) Y).inv ≫ (φ X (s (𝟙_ C) Y)).inv →
      a ≫ (φ X (s (𝟙_ C) Y)).hom ≫ X ◁ ((φ (𝟙_ C) Y).hom ≫ (λ_ Y).hom) ≫ (φ X Y).inv =
        (φ (s X (𝟙_ C)) Y).hom ≫ ((φ X (𝟙_ C)).hom ≫ (ρ_ X).hom) ▷ Y ≫ (φ X Y).inv := by
  rintro rfl
  simp

/-- A monoidal functor carries the tensor product to a product isomorphic to it, with its
associativity isomorphism. -/
theorem associator_map {D : Type*} [Category* D] [MonoidalCategory D] (E : D ⥤ C)
    [E.LaxMonoidal] (X Y Z : D)
    (a : s (s (E.obj X) (E.obj Y)) (E.obj Z) ⟶ s (E.obj X) (s (E.obj Y) (E.obj Z)))
    (l : s (s (E.obj X) (E.obj Y)) (E.obj Z) ⟶ s (E.obj (X ⊗ Y)) (E.obj Z))
    (r : s (E.obj X) (s (E.obj Y) (E.obj Z)) ⟶ s (E.obj X) (E.obj (Y ⊗ Z)))
    (ha : a ≫ (φ _ _).hom ≫ E.obj X ◁ (φ _ _).hom =
      (φ _ _).hom ≫ (φ _ _).hom ▷ E.obj Z ≫ (α_ _ _ _).hom)
    (hl : l ≫ (φ _ _).hom =
      (φ _ _).hom ≫ ((φ _ _).hom ≫ Functor.LaxMonoidal.μ E X Y) ▷ E.obj Z)
    (hr : r ≫ (φ _ _).hom =
      (φ _ _).hom ≫ E.obj X ◁ ((φ _ _).hom ≫ Functor.LaxMonoidal.μ E Y Z)) :
    l ≫ ((φ _ _).hom ≫ Functor.LaxMonoidal.μ E (X ⊗ Y) Z) ≫ E.map (α_ X Y Z).hom =
      a ≫ r ≫ (φ _ _).hom ≫ Functor.LaxMonoidal.μ E X (Y ⊗ Z) := by
  rw [Category.assoc, reassoc_of% hl, reassoc_of% hr, comp_whiskerRight_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, Functor.LaxMonoidal.associativity, reassoc_of% ha]

end CategoryTheory.TransportedProduct
