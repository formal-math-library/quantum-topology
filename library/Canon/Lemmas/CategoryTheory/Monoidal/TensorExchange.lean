/-
The exchange of the middle factors in a braided monoidal category, and monoidal functors of
two variables that are isomorphic to the tensor product.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The exchange of the middle factors and functors isomorphic to the tensor product

In a braided monoidal category `D`, Mathlib's `tensorμ X₁ X₂ Y₁ Y₂` is the exchange
`(X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) ⟶ (X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂)` of the middle factors by the braiding
`c_{X₂,Y₁}`, and `tensorδ` is its inverse.

* `tensorδ_unit_mid`, `tensorδ_unit_outer`: the exchange with units in the middle is trivial,
  and the exchange with units outside is the braiding.
* `tensorδ_swap_eq_tensorμ`: in a symmetric category the exchanges by `c_{X₂,Y₁}` and by the
  inverse of `c_{Y₁,X₂}` agree.
* `δ_tensor_comp_id_comp_rightUnitor`: Mathlib's monoidal structure on the tensor product
  functor is the exchange by the inverse of `c_{Y₁,X₂}`.
* `μ_map_eq_braiding_μ_map`: let `F : D × D ⥤ D` be a monoidal functor with an isomorphism
  to the tensor product that carries the tensor structure of `F` to the exchange of the
  middle factors.  Then the tensor structure of `F` on the objects `(X, 𝟙)` and `(𝟙, Y)`, in
  the two orders, differs by the braiding of `D`.
-/

namespace CategoryTheory.MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]

/-- The exchange of the middle factors is trivial when the middle factors are units. -/
theorem tensorδ_unit_mid (X Y : D) :
    tensorδ X (𝟙_ D) (𝟙_ D) Y ≫ ((ρ_ X).hom ⊗ₘ (λ_ Y).hom) = (ρ_ X).hom ⊗ₘ (λ_ Y).hom := by
  simp only [tensorδ, braiding_inv_tensorUnit_left]
  monoidal

/-- The exchange of the middle factors, when the outer factors are units, is the inverse of
the braiding. -/
theorem tensorδ_unit_outer (X Y : D) :
    tensorδ (𝟙_ D) X Y (𝟙_ D) ≫ ((λ_ X).hom ⊗ₘ (ρ_ Y).hom) =
      ((λ_ Y).hom ⊗ₘ (ρ_ X).hom) ≫ (β_ X Y).inv := by
  simp only [tensorδ]
  monoidal

/-- In a symmetric monoidal category the exchange of the middle factors by the inverse of the
braiding `c_{Y₁,X₂}` is the exchange by the braiding `c_{X₂,Y₁}`. -/
theorem tensorδ_swap_eq_tensorμ {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] (X₁ Y₁ X₂ Y₂ : D) :
    tensorδ X₁ Y₁ X₂ Y₂ = tensorμ X₁ X₂ Y₁ Y₂ := by
  simp only [tensorδ, tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding Y₁ X₂]

/-- The tensor structure `F (A ⊗ B) ⟶ F A ⊗ F B` of the tensor product functor, with Mathlib's
monoidal structure, is the exchange of the middle factors by the inverse of the braiding
`c_{Y₁,X₂}`; here the functor is composed with the identity functor. -/
theorem δ_tensor_comp_id_comp_rightUnitor (X₁ Y₁ X₂ Y₂ : D) :
    δ (tensor D ⋙ 𝟭 D) (X₁, Y₁) (X₂, Y₂) ≫
        ((tensor D).rightUnitor.hom.app (X₁, Y₁) ⊗ₘ (tensor D).rightUnitor.hom.app (X₂, Y₂)) =
      (tensor D).rightUnitor.hom.app (X₁ ⊗ X₂, Y₁ ⊗ Y₂) ≫ tensorδ X₁ Y₁ X₂ Y₂ := by
  simp

/-- If an isomorphism `e` from a monoidal functor `F : D × D ⥤ D` to the tensor product
carries the tensor structure `F (A ⊗ B) ⟶ F A ⊗ F B` to the exchange of the middle factors,
then it carries the tensor structure `F A ⊗ F B ⟶ F (A ⊗ B)` to the inverse exchange. -/
theorem μ_comp_app_of_δ_comp (F : D × D ⥤ D) [F.Monoidal] (e : F ≅ tensor D)
    (X₁ Y₁ X₂ Y₂ : D)
    (he : δ F (X₁, Y₁) (X₂, Y₂) ≫ (e.hom.app (X₁, Y₁) ⊗ₘ e.hom.app (X₂, Y₂)) =
        e.hom.app (X₁ ⊗ X₂, Y₁ ⊗ Y₂) ≫ tensorμ X₁ X₂ Y₁ Y₂) :
    μ F (X₁, Y₁) (X₂, Y₂) ≫ e.hom.app (X₁ ⊗ X₂, Y₁ ⊗ Y₂) =
      (e.hom.app (X₁, Y₁) ⊗ₘ e.hom.app (X₂, Y₂)) ≫ tensorδ X₁ X₂ Y₁ Y₂ := by
  calc μ F (X₁, Y₁) (X₂, Y₂) ≫ e.hom.app (X₁ ⊗ X₂, Y₁ ⊗ Y₂)
      = μ F (X₁, Y₁) (X₂, Y₂) ≫ (e.hom.app (X₁ ⊗ X₂, Y₁ ⊗ Y₂) ≫ tensorμ X₁ X₂ Y₁ Y₂) ≫
          tensorδ X₁ X₂ Y₁ Y₂ := by
        rw [Category.assoc, tensorμ_tensorδ]
        exact (congrArg _ (Category.comp_id _)).symm
    _ = (e.hom.app (X₁, Y₁) ⊗ₘ e.hom.app (X₂, Y₂)) ≫ tensorδ X₁ X₂ Y₁ Y₂ := by
        rw [← he, Category.assoc, Functor.Monoidal.μ_δ_assoc]

omit [BraidedCategory D] in
/-- If an isomorphism `e` from a monoidal functor `F : D × D ⥤ D` to the tensor product
carries the tensor structure `F A ⊗ F B ⟶ F (A ⊗ B)`, followed by a morphism `s`, to the
product of its components, then it carries the tensor structure `F (A ⊗ B) ⟶ F A ⊗ F B` to
`s`. -/
theorem δ_comp_of_μ_comp (F : D × D ⥤ D) [F.Monoidal] (e : F ≅ tensor D) (X₁ Y₁ X₂ Y₂ : D)
    (s : (X₁ ⊗ X₂) ⊗ Y₁ ⊗ Y₂ ⟶ (X₁ ⊗ Y₁) ⊗ X₂ ⊗ Y₂)
    (he : μ F (X₁, Y₁) (X₂, Y₂) ≫ e.hom.app (X₁ ⊗ X₂, Y₁ ⊗ Y₂) ≫ s =
        e.hom.app (X₁, Y₁) ⊗ₘ e.hom.app (X₂, Y₂)) :
    δ F (X₁, Y₁) (X₂, Y₂) ≫ (e.hom.app (X₁, Y₁) ⊗ₘ e.hom.app (X₂, Y₂)) =
      e.hom.app (X₁ ⊗ X₂, Y₁ ⊗ Y₂) ≫ s := by
  rw [← he, Functor.Monoidal.δ_μ_assoc]

/-- Let `F : D × D ⥤ D` be a monoidal functor with an isomorphism to the tensor product that
carries the tensor structure of `F` to the exchange of the middle factors by the braiding.
Then the two comparison morphisms `F (X, 𝟙) ⊗ F (𝟙, Y) ⟶ F (X, Y)` and
`F (𝟙, Y) ⊗ F (X, 𝟙) ⟶ F (X, Y)` given by the tensor structure of `F` differ by the braiding
of `D`. -/
theorem μ_map_eq_braiding_μ_map (F : D × D ⥤ D) [F.Monoidal] (e : F ≅ tensor D)
    (he : ∀ X₁ Y₁ X₂ Y₂ : D,
      δ F (X₁, Y₁) (X₂, Y₂) ≫ (e.hom.app (X₁, Y₁) ⊗ₘ e.hom.app (X₂, Y₂)) =
        e.hom.app (X₁ ⊗ X₂, Y₁ ⊗ Y₂) ≫ tensorμ X₁ X₂ Y₁ Y₂) (X Y : D) :
    μ F (X, 𝟙_ D) (𝟙_ D, Y) ≫ F.map (Prod.mkHom (ρ_ X).hom (λ_ Y).hom) =
      (β_ (F.obj (X, 𝟙_ D)) (F.obj (𝟙_ D, Y))).hom ≫ μ F (𝟙_ D, Y) (X, 𝟙_ D) ≫
        F.map (Prod.mkHom (λ_ X).hom (ρ_ Y).hom) := by
  have h1 := μ_comp_app_of_δ_comp F e X (𝟙_ D) (𝟙_ D) Y (he _ _ _ _)
  have h2 := μ_comp_app_of_δ_comp F e (𝟙_ D) Y X (𝟙_ D) (he _ _ _ _)
  have n1 := e.hom.naturality (Prod.mkHom (ρ_ X).hom (λ_ Y).hom)
  have n2 := e.hom.naturality (Prod.mkHom (λ_ X).hom (ρ_ Y).hom)
  rw [← cancel_mono (e.hom.app (X, Y))]
  simp only [Category.assoc]
  rw [n1, n2, reassoc_of% h1, reassoc_of% h2]
  change _ ≫ _ ≫ ((ρ_ X).hom ⊗ₘ (λ_ Y).hom) = _ ≫ _ ≫ _ ≫ ((λ_ X).hom ⊗ₘ (ρ_ Y).hom)
  rw [tensorδ_unit_mid, tensorδ_unit_outer, ← BraidedCategory.braiding_naturality_assoc]
  congr 1
  change _ = (β_ (X ⊗ 𝟙_ D) (𝟙_ D ⊗ Y)).hom ≫ _
  rw [← BraidedCategory.braiding_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

end CategoryTheory.MonoidalCategory
