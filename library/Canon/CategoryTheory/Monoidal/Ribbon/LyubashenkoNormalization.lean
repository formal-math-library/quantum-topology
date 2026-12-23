/-
The normalisation that pairs an integral with a cointegral on the end of a ribbon category.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.LyubashenkoEnd

/-!
# Normalised pairs of an integral and a cointegral

The end of a ribbon category has the copairing `(v ⊗ v) ∘ Δ ∘ v⁻¹ ∘ η` of its ribbon morphism `v`.
An integral form and an integral element of the end are a factorizing pair when they satisfy the
integral axioms of a Bobtcheva–Piergallini Hopf algebra and are matched by this copairing.

## Main definitions

* `CategoryTheory.RibbonCategory.LyubashenkoEnd.IsFactorizingPair`: the axioms `(i1)`–`(i5)` and
  `(f)` on a form and an element.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.RibbonCategory.LyubashenkoEnd

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] (E : LyubashenkoEnd C)

/-- A form `l : E ⟶ 𝟙` and an element `L : 𝟙 ⟶ E` are a factorizing pair when they are the
integral form and the integral element of a factorizable BP Hopf algebra with the structure
morphisms of the end: they satisfy the integral axioms `(i1)`–`(i5)`, and `l`, applied to the
first factor of the copairing `(v ⊗ v) ∘ Δ ∘ v⁻¹ ∘ η` of `(r6)`, gives `L`, which is `(f)`.

See more: bbrp-algebraic-presentation-4 p.25
See more: bbrp-algebraic-presentation-4 p.19
Convention: the Hopf algebra and its ribbon morphism are those of the end, so only the axioms that involve the pair are asked; the copairing is written out by `(r6)`. -/
structure IsFactorizingPair (l : E.obj ⟶ 𝟙_ C) (L : 𝟙_ C ⟶ E.obj) : Prop where
  /-- Axiom (i1). -/
  comul_integral : E.comul ≫ E.obj ◁ l ≫ (ρ_ E.obj).hom = l ≫ E.one
  /-- Axiom (i2). -/
  cointegral_mul : (λ_ E.obj).inv ≫ L ▷ E.obj ≫ E.mul = E.counit ≫ L
  /-- Axiom (i3). -/
  cointegral_integral : L ≫ l = 𝟙 (𝟙_ C)
  /-- Axiom (i4). -/
  cointegral_antipode : L ≫ E.antipode = L
  /-- Axiom (i5). -/
  antipode_integral : E.antipode ≫ l = l
  /-- Axiom (f). -/
  copairing_integral : E.one ≫ E.ribbon.inv ≫ E.comul ≫ (E.ribbon.hom ⊗ₘ E.ribbon.hom) ≫
    l ▷ E.obj ≫ (λ_ E.obj).hom = L

end CategoryTheory.RibbonCategory.LyubashenkoEnd
