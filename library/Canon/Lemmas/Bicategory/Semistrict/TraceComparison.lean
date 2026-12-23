/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.Bicategory.Pivotal
import Canon.CategoryTheory.Bicategory.Semistrict.Basic

/-!
# Planar traces of tensor products in the two forms of a monoidal 2-category

A monoidal structure on a strict 2-category is given in two forms: as a monoidal bicategory `M`
with a tensor pseudofunctor, and as a semistrict monoidal 2-category `M'` with the 2-functors of
left and right tensor product by an object. When the two have the same unit object, the same
tensor product of objects and the same left (or right) tensor product by an object, the right
planar trace of a 2-endomorphism tensored with an object and whiskered by a 1-morphism into the
unit object is the same in both forms. The 2-spherical traces of a pivotal 2-category are such
traces.

## Main results

* `CategoryTheory.Bicategory.SemistrictMonoidal.rightTrace_tensorLeft_heq`: the traces of
  `(D ⊠ α) ▷ e` agree.
* `CategoryTheory.Bicategory.SemistrictMonoidal.rightTrace_tensorRight_heq`: the traces of
  `(α ⊠ D) ▷ e` agree.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory.SemistrictMonoidal

variable {B : Type u} [Bicategory.{w, v} B]

/-- The right planar traces of heterogeneously equal 2-endomorphisms are heterogeneously
equal. -/
theorem rightTrace_heq (P : Bicategory.PlanarPivotal B) {a b a' b' : B} {f : a ⟶ b}
    {f' : a' ⟶ b'} (ha : a = a') (hb : b = b') (hf : HEq f f') {α : f ⟶ f} {α' : f' ⟶ f'}
    (hα : HEq α α') : HEq (P.rightTrace α) (P.rightTrace α') := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hα
  rfl

/-- Whiskering heterogeneously equal 2-morphisms by heterogeneously equal 1-morphisms gives
heterogeneously equal 2-morphisms. -/
theorem whiskerRight_heq {a b c a' b' c' : B} {f g : a ⟶ b} {f' g' : a' ⟶ b'} {h : b ⟶ c}
    {h' : b' ⟶ c'} (ha : a = a') (hb : b = b') (hc : c = c') (hf : HEq f f') (hg : HEq g g')
    {α : f ⟶ g} {α' : f' ⟶ g'} (hα : HEq α α') (hh : HEq h h') : HEq (α ▷ h) (α' ▷ h') := by
  subst ha hb hc
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hα
  obtain rfl := eq_of_heq hh
  rfl

variable [Bicategory.Strict B] {M : MonoidalBicategory B} {M' : SemistrictMonoidal B}
  (P : Bicategory.PlanarPivotal B)

/-- If a monoidal bicategory `M` and a semistrict monoidal 2-category `M'` on the same strict
2-category have the same unit object, tensor product of objects and left tensor product by an
object, then the right planar trace of `(D ⊠ α) ▷ e` is the same for both, for a 2-endomorphism
`α` of `f : A ⟶ X` and a 1-morphism `e` from `D ⊠ X` to the unit object. -/
theorem rightTrace_tensorLeft_heq (hU : M'.tensorUnit = M.tensorUnit.unit)
    (hO : ∀ A X : B, M'.tensorObj A X = M.tensorObj A X)
    (hLo : ∀ (A : B) {X Y : B} (f : X ⟶ Y),
      HEq ((M'.tensorLeft A).obj f) (M.tensorHom (𝟙 A) f))
    (hL : ∀ (A : B) {X Y : B} {f g : X ⟶ Y} (α : f ⟶ g),
      HEq ((M'.tensorLeft A).map α)
        (M.tensor.map₂ (f := 𝟙 A ×ₘ f) (g := 𝟙 A ×ₘ g) (𝟙 (𝟙 A) ×ₘ α)))
    {D D₀ : B} (hD : D = D₀) {A X : B} {f : A ⟶ X} (α : f ⟶ f)
    {e' : M'.tensorObj D X ⟶ M'.tensorUnit} {e : M.tensorObj D₀ X ⟶ M.tensorUnit.unit}
    (he : HEq e' e) :
    HEq (P.rightTrace ((M'.tensorLeft D).map α ▷ e'))
      (P.rightTrace (M.tensor.map₂ (f := 𝟙 D₀ ×ₘ f) (g := 𝟙 D₀ ×ₘ f) (𝟙 (𝟙 D₀) ×ₘ α) ▷ e)) := by
  subst hD
  exact rightTrace_heq P (hO D A) hU (heq_comp (hO D A) (hO D X) hU (hLo D f) he)
    (whiskerRight_heq (hO D A) (hO D X) hU (hLo D f) (hLo D f) (hL D α) he)

/-- If a monoidal bicategory `M` and a semistrict monoidal 2-category `M'` on the same strict
2-category have the same unit object, tensor product of objects and right tensor product by an
object, then the right planar trace of `(α ⊠ D) ▷ e` is the same for both, for a 2-endomorphism
`α` of `f : A ⟶ X` and a 1-morphism `e` from `X ⊠ D` to the unit object. -/
theorem rightTrace_tensorRight_heq (hU : M'.tensorUnit = M.tensorUnit.unit)
    (hO : ∀ A X : B, M'.tensorObj A X = M.tensorObj A X)
    (hRo : ∀ (A : B) {X Y : B} (f : X ⟶ Y),
      HEq ((M'.tensorRight A).obj f) (M.tensorHom f (𝟙 A)))
    (hR : ∀ (A : B) {X Y : B} {f g : X ⟶ Y} (α : f ⟶ g),
      HEq ((M'.tensorRight A).map α)
        (M.tensor.map₂ (f := f ×ₘ 𝟙 A) (g := g ×ₘ 𝟙 A) (α ×ₘ 𝟙 (𝟙 A))))
    {D D₀ : B} (hD : D = D₀) {A X : B} {f : A ⟶ X} (α : f ⟶ f)
    {e' : M'.tensorObj X D ⟶ M'.tensorUnit} {e : M.tensorObj X D₀ ⟶ M.tensorUnit.unit}
    (he : HEq e' e) :
    HEq (P.rightTrace ((M'.tensorRight D).map α ▷ e'))
      (P.rightTrace (M.tensor.map₂ (f := f ×ₘ 𝟙 D₀) (g := f ×ₘ 𝟙 D₀) (α ×ₘ 𝟙 (𝟙 D₀)) ▷ e)) := by
  subst hD
  exact rightTrace_heq P (hO A D) hU (heq_comp (hO A D) (hO X D) hU (hRo D f) he)
    (whiskerRight_heq (hO A D) (hO X D) hU (hRo D f) (hRo D f) (hR D α) he)

end CategoryTheory.Bicategory.SemistrictMonoidal
