import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Duality data in a monoidal category

A duality datum in a monoidal category consists of two objects, a coevaluation and an evaluation
which satisfy the two zigzag identities. It presents the second object as a right dual of the
first one.

## Main definitions

* `CategoryTheory.MonoidalCategory.DualityDatum C`: the duality data in the monoidal category `C`.
-/

universe v u

namespace CategoryTheory.MonoidalCategory

/-- A duality datum in a monoidal category `C`: objects `X` and `dual`, a coevaluation
`coev : 𝟙_ C ⟶ X ⊗ dual` and an evaluation `ev : dual ⊗ X ⟶ 𝟙_ C`, such that the zigzag
`X ⟶ 𝟙_ C ⊗ X ⟶ (X ⊗ dual) ⊗ X ⟶ X ⊗ (dual ⊗ X) ⟶ X ⊗ 𝟙_ C ⟶ X` built from `coev ▷ X` and
`X ◁ ev` is the identity of `X`, and the zigzag
`dual ⟶ dual ⊗ 𝟙_ C ⟶ dual ⊗ (X ⊗ dual) ⟶ (dual ⊗ X) ⊗ dual ⟶ 𝟙_ C ⊗ dual ⟶ dual` built from
`dual ◁ coev` and `ev ▷ dual` is the identity of `dual`. The unlabelled arrows are the unitors
and associators of `C`. Such a datum exhibits `dual` as a right dual of `X`, and `X` as a left
dual of `dual`.

See more: lurie-ha p.616 -/
structure DualityDatum (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- The object that is dualised. -/
  X : C
  /-- Its right dual. -/
  dual : C
  /-- The coevaluation, from the unit object to `X ⊗ dual`. -/
  coev : 𝟙_ C ⟶ X ⊗ dual
  /-- The evaluation, from `dual ⊗ X` to the unit object. -/
  ev : dual ⊗ X ⟶ 𝟙_ C
  zigzag_left : (λ_ X).inv ≫ coev ▷ X ≫ (α_ X dual X).hom ≫ X ◁ ev ≫ (ρ_ X).hom = 𝟙 X
  zigzag_right :
    (ρ_ dual).inv ≫ dual ◁ coev ≫ (α_ dual X dual).inv ≫ ev ▷ dual ≫ (λ_ dual).hom = 𝟙 dual

end CategoryTheory.MonoidalCategory
