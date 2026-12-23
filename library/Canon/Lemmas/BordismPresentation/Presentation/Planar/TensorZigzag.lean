/-
Adjunctions tensored with an identity, on their units and counits.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.TensorComponents
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation

/-!
# Zigzags tensored with an identity

The cells `1 ⊗ x` made of the unit and of the counit of an adjunction satisfy the
zigzag equation, being those of the adjunction carried by the tensor product.

## Main results

* `BordismPresentation.Planar.leftZigzag_leftTensor`, `rightZigzag_leftTensor`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace BordismPresentation.Planar

variable {B : Type u} [Bicategory.{w, v} B] (S : TensorAssociator B)

/-- A zigzag tensored with an identity on the left. -/
theorem leftZigzag_leftTensor {Y Y' : B} {f : Y ⟶ Y'} {g : Y' ⟶ Y} (adj : f ⊣ g) (X : B) :
    leftZigzag (S.leftTensorUnit X adj.unit) (S.leftTensorCounit X adj.counit) =
      (λ_ (S.tensorHom (𝟙 X) f)).hom ≫ (ρ_ (S.tensorHom (𝟙 X) f)).inv := by
  refine Eq.trans ?_ (S.tensor.mapAdjunction ((Adjunction.id X).prod adj)).left_triangle
  congr 1
  · simp only [TensorAssociator.leftTensorUnit, TensorAssociator.tensorCompLeft,
      TensorAssociator.tensorIdIso, TensorAssociator.tensorHomIso, Iso.trans_hom, Iso.symm_hom]
    change (S.tensor.mapId (X, Y)).inv ≫ tensorMap₂ S.tensor (𝟙 (𝟙 X)) adj.unit ≫
      tensorMap₂ S.tensor (λ_ (𝟙 X)).inv (𝟙 (f ≫ g)) ≫
        (S.tensor.mapComp (𝟙 X ×ₘ f) (𝟙 X ×ₘ g)).hom =
        (S.tensor.mapId (X, Y)).inv ≫ tensorMap₂ S.tensor (ρ_ (𝟙 X)).inv adj.unit ≫ _
    rw [← reassoc_of% (tensorMap₂_comp S.tensor)]
    simp [unitors_inv_equal]
  · simp only [TensorAssociator.leftTensorCounit, TensorAssociator.tensorCompLeft,
      TensorAssociator.tensorIdIso, TensorAssociator.tensorHomIso, Iso.trans_inv, Iso.symm_inv,
      Category.assoc]
    change (S.tensor.mapComp (𝟙 X ×ₘ g) (𝟙 X ×ₘ f)).inv ≫
      tensorMap₂ S.tensor (λ_ (𝟙 X)).hom (𝟙 (g ≫ f)) ≫
      tensorMap₂ S.tensor (𝟙 (𝟙 X)) adj.counit ≫ (S.tensor.mapId (X, Y')).hom =
        (S.tensor.mapComp (𝟙 X ×ₘ g) (𝟙 X ×ₘ f)).inv ≫
          tensorMap₂ S.tensor (ρ_ (𝟙 X)).hom adj.counit ≫ _
    rw [← reassoc_of% (tensorMap₂_comp S.tensor)]
    simp [unitors_equal]

/-- A zigzag tensored with an identity on the left, on the other adjoint. -/
theorem rightZigzag_leftTensor {Y Y' : B} {f : Y ⟶ Y'} {g : Y' ⟶ Y} (adj : f ⊣ g) (X : B) :
    rightZigzag (S.leftTensorUnit X adj.unit) (S.leftTensorCounit X adj.counit) =
      (ρ_ (S.tensorHom (𝟙 X) g)).hom ≫ (λ_ (S.tensorHom (𝟙 X) g)).inv := by
  refine Eq.trans ?_ (S.tensor.mapAdjunction ((Adjunction.id X).prod adj)).right_triangle
  congr 1
  · simp only [TensorAssociator.leftTensorUnit, TensorAssociator.tensorCompLeft,
      TensorAssociator.tensorIdIso, TensorAssociator.tensorHomIso, Iso.trans_hom, Iso.symm_hom]
    change (S.tensor.mapId (X, Y)).inv ≫ tensorMap₂ S.tensor (𝟙 (𝟙 X)) adj.unit ≫
      tensorMap₂ S.tensor (λ_ (𝟙 X)).inv (𝟙 (f ≫ g)) ≫
        (S.tensor.mapComp (𝟙 X ×ₘ f) (𝟙 X ×ₘ g)).hom =
        (S.tensor.mapId (X, Y)).inv ≫ tensorMap₂ S.tensor (ρ_ (𝟙 X)).inv adj.unit ≫ _
    rw [← reassoc_of% (tensorMap₂_comp S.tensor)]
    simp [unitors_inv_equal]
  · simp only [TensorAssociator.leftTensorCounit, TensorAssociator.tensorCompLeft,
      TensorAssociator.tensorIdIso, TensorAssociator.tensorHomIso, Iso.trans_inv, Iso.symm_inv,
      Category.assoc]
    change (S.tensor.mapComp (𝟙 X ×ₘ g) (𝟙 X ×ₘ f)).inv ≫
      tensorMap₂ S.tensor (λ_ (𝟙 X)).hom (𝟙 (g ≫ f)) ≫
      tensorMap₂ S.tensor (𝟙 (𝟙 X)) adj.counit ≫ (S.tensor.mapId (X, Y')).hom =
        (S.tensor.mapComp (𝟙 X ×ₘ g) (𝟙 X ×ₘ f)).inv ≫
          tensorMap₂ S.tensor (ρ_ (𝟙 X)).hom adj.counit ≫ _
    rw [← reassoc_of% (tensorMap₂_comp S.tensor)]
    simp [unitors_equal]
