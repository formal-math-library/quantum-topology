/-
Adjunctions tensored with identities, and the adjunctions of a modular object.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation
import Canon.Lemmas.Bicategory.FreeSymmetric.TensorComponents

/-!
# Tensored adjunctions

A pseudofunctor carries adjunctions to adjunctions, so an adjunction tensored with an identity
is one.  Its unit and counit are `TensorAssociator.rightTensorUnit`, `rightTensorCounit` and
their left versions.

## Main definitions

* `BordismPresentation.rightTensorAdjunction`, `leftTensorAdjunction`: `f ⊗ 1 ⊣ g ⊗ 1` and
  `1 ⊗ f ⊣ 1 ⊗ g`.
* `BordismPresentation.mulAdjunction`: `m ⊣ Δ`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation

variable {B : Type u} [Bicategory.{w, v} B] (S : TensorAssociator B)
  {X Y Y' : B} {f : Y ⟶ Y'} {g : Y' ⟶ Y}

theorem rightTensorUnit_eq_map (adj : Bicategory.Adjunction f g) (Z : B) :
    S.rightTensorUnit adj.unit Z =
      (S.tensor.mapAdjunction (adj.prod (Bicategory.Adjunction.id Z))).unit := by
  change (S.tensor.mapId (Y, Z)).inv ≫ tensorMap₂ S.tensor adj.unit (𝟙 (𝟙 Z)) ≫
    tensorMap₂ S.tensor (𝟙 (f ≫ g)) (λ_ (𝟙 Z)).inv ≫ _ = _
  rw [← Category.assoc (tensorMap₂ S.tensor adj.unit (𝟙 (𝟙 Z))), ← tensorMap₂_comp,
    Category.comp_id, Category.id_comp, unitors_inv_equal]
  rfl

theorem rightTensorCounit_eq_map (adj : Bicategory.Adjunction f g) (Z : B) :
    S.rightTensorCounit adj.counit Z =
      (S.tensor.mapAdjunction (adj.prod (Bicategory.Adjunction.id Z))).counit := by
  change ((tensorator S.tensor g f (𝟙 Z) (𝟙 Z)).hom ≫
    tensorMap₂ S.tensor (𝟙 (g ≫ f)) (λ_ (𝟙 Z)).hom) ≫
      tensorMap₂ S.tensor adj.counit (𝟙 (𝟙 Z)) ≫ _ = _
  rw [Category.assoc, ← Category.assoc (tensorMap₂ S.tensor (𝟙 (g ≫ f)) (λ_ (𝟙 Z)).hom),
    ← tensorMap₂_comp, Category.comp_id, Category.id_comp, unitors_equal]
  rfl

theorem leftTensorUnit_eq_map (X : B) (adj : Bicategory.Adjunction f g) :
    S.leftTensorUnit X adj.unit =
      (S.tensor.mapAdjunction ((Bicategory.Adjunction.id X).prod adj)).unit := by
  change (S.tensor.mapId (X, Y)).inv ≫ tensorMap₂ S.tensor (𝟙 (𝟙 X)) adj.unit ≫
    tensorMap₂ S.tensor (λ_ (𝟙 X)).inv (𝟙 (f ≫ g)) ≫ _ = _
  rw [← Category.assoc (tensorMap₂ S.tensor (𝟙 (𝟙 X)) adj.unit), ← tensorMap₂_comp,
    Category.comp_id, Category.id_comp, unitors_inv_equal]
  rfl

theorem leftTensorCounit_eq_map (X : B) (adj : Bicategory.Adjunction f g) :
    S.leftTensorCounit X adj.counit =
      (S.tensor.mapAdjunction ((Bicategory.Adjunction.id X).prod adj)).counit := by
  change ((tensorator S.tensor (𝟙 X) (𝟙 X) g f).hom ≫
    tensorMap₂ S.tensor (λ_ (𝟙 X)).hom (𝟙 (g ≫ f))) ≫
      tensorMap₂ S.tensor (𝟙 (𝟙 X)) adj.counit ≫ _ = _
  rw [Category.assoc, ← Category.assoc (tensorMap₂ S.tensor (λ_ (𝟙 X)).hom (𝟙 (g ≫ f))),
    ← tensorMap₂_comp, Category.comp_id, Category.id_comp, unitors_equal]
  rfl

/-- An adjunction tensored with an identity on the right. -/
def rightTensorAdjunction (adj : Bicategory.Adjunction f g) (Z : B) :
    Bicategory.Adjunction (S.tensorHom f (𝟙 Z)) (S.tensorHom g (𝟙 Z)) where
  unit := S.rightTensorUnit adj.unit Z
  counit := S.rightTensorCounit adj.counit Z
  left_triangle := by
    rw [rightTensorUnit_eq_map, rightTensorCounit_eq_map]
    exact (S.tensor.mapAdjunction (adj.prod (Bicategory.Adjunction.id Z))).left_triangle
  right_triangle := by
    rw [rightTensorUnit_eq_map, rightTensorCounit_eq_map]
    exact (S.tensor.mapAdjunction (adj.prod (Bicategory.Adjunction.id Z))).right_triangle

/-- An adjunction tensored with an identity on the left. -/
def leftTensorAdjunction (X : B) (adj : Bicategory.Adjunction f g) :
    Bicategory.Adjunction (S.tensorHom (𝟙 X) f) (S.tensorHom (𝟙 X) g) where
  unit := S.leftTensorUnit X adj.unit
  counit := S.leftTensorCounit X adj.counit
  left_triangle := by
    rw [leftTensorUnit_eq_map, leftTensorCounit_eq_map]
    exact (S.tensor.mapAdjunction ((Bicategory.Adjunction.id X).prod adj)).left_triangle
  right_triangle := by
    rw [leftTensorUnit_eq_map, leftTensorCounit_eq_map]
    exact (S.tensor.mapAdjunction ((Bicategory.Adjunction.id X).prod adj)).right_triangle

variable {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N)

/-- The pants are left adjoint to the copants. -/
def mulAdjunction (hB : D.BiadjointLaw) : Bicategory.Adjunction D.mul D.comul where
  unit := D.eta
  counit := D.epsilon
  left_triangle := hB.1.1
  right_triangle := hB.1.2

end BordismPresentation
