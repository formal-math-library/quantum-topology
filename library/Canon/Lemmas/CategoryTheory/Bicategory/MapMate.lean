import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Images of mates under pseudofunctors

A pseudofunctor carries the mate of a square to the mate of the image square, so it preserves
squares whose mate is invertible.

## Main result

* `CategoryTheory.Pseudofunctor.isIso_mateEquiv_symm_map`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (F : Pseudofunctor B C) {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c}
  {l₂ : e ⟶ f} {r₂ : f ⟶ e} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)

/-- A pseudofunctor carries mates to mates. -/
theorem mateEquiv_symm_map (β : r₁ ≫ g ⟶ h ≫ r₂) :
    (mateEquiv (F.mapAdjunction adj₁) (F.mapAdjunction adj₂)).symm
        ((F.mapComp r₁ g).inv ≫ F.map₂ β ≫ (F.mapComp h r₂).hom) =
      (F.mapComp g l₂).inv ≫ F.map₂ ((mateEquiv adj₁ adj₂).symm β) ≫
        (F.mapComp l₁ h).hom := by
  simp only [mateEquiv_symm_apply, Adjunction.homEquiv₁_symm_apply,
    Adjunction.homEquiv₂_symm_apply, mapAdjunction_unit, mapAdjunction_counit]
  simp [F.map₂_iso_inv, ← whisker_exchange_assoc]

/-- A pseudofunctor preserves squares whose mate is invertible. -/
theorem isIso_mateEquiv_symm_map (β : r₁ ≫ g ⟶ h ≫ r₂)
    [IsIso ((mateEquiv adj₁ adj₂).symm β)] :
    IsIso ((mateEquiv (F.mapAdjunction adj₁) (F.mapAdjunction adj₂)).symm
      ((F.mapComp r₁ g).inv ≫ F.map₂ β ≫ (F.mapComp h r₂).hom)) := by
  rw [mateEquiv_symm_map]
  infer_instance

end CategoryTheory.Pseudofunctor
