/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.InvertibleIso

/-!
# Invertible objects and their tensor functors

An element of a monoid is invertible exactly when multiplication by it is bijective.  For objects of
a monoidal category, whose invertible ones categorify the invertible elements
(Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*, Section 2.11), this says that `X` is
invertible exactly when tensoring with `X` is an equivalence of categories.

## Main results

* `Checks.isInvertible_iff_isEquivalence_tensorLeft`,
  `Checks.isInvertible_iff_isEquivalence_tensorRight`: the functors `X ⊗ -` and `- ⊗ X`.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

namespace Checks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object `X` is invertible exactly when `X ⊗ -` is an equivalence. -/
theorem isInvertible_iff_isEquivalence_tensorLeft (X : C) :
    IsInvertible X ↔ (tensorLeft X).IsEquivalence := by
  constructor
  · rintro ⟨Y, _, _, _⟩
    exact isEquivalence_tensorLeft_of_tensorIso (asIso (η_ X Y)).symm (asIso (ε_ X Y))
  · intro _
    let Y := (tensorLeft X).objPreimage (𝟙_ C)
    let e : X ⊗ Y ≅ 𝟙_ C := (tensorLeft X).objObjPreimageIso (𝟙_ C)
    exact .of_tensorIso e ((tensorLeft X).preimageIso
      ((α_ X Y X).symm ≪≫ whiskerRightIso e X ≪≫ λ_ X ≪≫ (ρ_ X).symm))

/-- An object `X` is invertible exactly when `- ⊗ X` is an equivalence. -/
theorem isInvertible_iff_isEquivalence_tensorRight (X : C) :
    IsInvertible X ↔ (tensorRight X).IsEquivalence := by
  constructor
  · rintro ⟨Y, _, _, _⟩
    exact Functor.IsEquivalence.mk' (tensorRight Y)
      ((rightUnitorNatIso C).symm ≪≫ (tensoringRight C).mapIso (asIso (η_ X Y)) ≪≫
        tensorRightTensor X Y)
      ((tensorRightTensor Y X).symm ≪≫ (tensoringRight C).mapIso (asIso (ε_ X Y)) ≪≫
        rightUnitorNatIso C)
  · intro _
    let Y := (tensorRight X).objPreimage (𝟙_ C)
    let e : Y ⊗ X ≅ 𝟙_ C := (tensorRight X).objObjPreimageIso (𝟙_ C)
    exact .of_tensorIso ((tensorRight X).preimageIso
      (α_ X Y X ≪≫ whiskerLeftIso X e ≪≫ ρ_ X ≪≫ (λ_ X).symm)) e

end Checks
