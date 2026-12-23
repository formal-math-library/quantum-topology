import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Cells over units and counits

A 2-morphism between a unit 1-morphism and a composite with one half of an adjunction is a unit
or a counit composed with a unique whiskered 2-morphism. So what is known about 2-morphisms
between bordisms of arcs carries over to births, deaths and the middles of saddles.

## Main results

* `CobordismLow.Generation.bijective_unit_comp_whiskerRight` and its mirror
  `CobordismLow.Generation.bijective_whiskerRight_comp_counit`.
-/

open CategoryTheory Bicategory

universe w₁ v₁ u₁

namespace CobordismLow.Generation

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {b c : B} {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r)

/-- A 2-morphism out of a unit 1-morphism into a composite ending in a right adjoint is the unit
followed by a unique whiskered 2-morphism. -/
theorem bijective_unit_comp_whiskerRight (h : b ⟶ c) :
    Function.Bijective fun j : l ⟶ h ↦ adj.unit ≫ j ▷ r := by
  refine (funext fun j ↦ ?_ : (fun j : l ⟶ h ↦ adj.unit ≫ j ▷ r) =
    ((Iso.homCongr (λ_ l).symm (Iso.refl h)).trans adj.homEquiv₂)) ▸ Equiv.bijective _
  simp only [Equiv.trans_apply, Iso.homCongr_apply, Adjunction.homEquiv₂_apply, Iso.symm_inv,
    Iso.refl_hom, Category.comp_id]
  bicategory

/-- A 2-morphism into a unit 1-morphism out of a composite ending in a left adjoint is a unique
whiskered 2-morphism followed by the counit. -/
theorem bijective_whiskerRight_comp_counit (h : c ⟶ b) :
    Function.Bijective fun j : h ⟶ r ↦ j ▷ l ≫ adj.counit := by
  refine (funext fun j ↦ ?_ : (fun j : h ⟶ r ↦ j ▷ l ≫ adj.counit) =
    ((Iso.homCongr (Iso.refl h) (λ_ r).symm).trans adj.homEquiv₂.symm)) ▸ Equiv.bijective _
  simp only [Equiv.trans_apply, Iso.homCongr_apply, Adjunction.homEquiv₂_symm_apply,
    Iso.symm_hom, Iso.refl_inv, Category.id_comp]
  bicategory

end CobordismLow.Generation
