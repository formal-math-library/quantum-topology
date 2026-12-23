import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Shadows on bicategories

A shadow on a bicategory gives endomorphism 1-morphisms traces that are invariant under cyclic
permutation. An adjunction together with a 2-morphism induces a map between traces.

## Main definitions

* `CategoryTheory.Bicategory.Shadow`: shadows.
* `CategoryTheory.Bicategory.Shadow.trMap`: the induced map between traces.
-/

universe w₁ v₁ u₁ v₂ u₂

open CategoryTheory

namespace CategoryTheory.Bicategory

/-- A shadow on the bicategory `B` with values in the category `D`: a trace of every endomorphism
1-morphism, functorial in it, with cyclicity isomorphisms between the traces of `f ≫ g` and
`g ≫ f` that are natural, inverse to each other and compatible with the associators and unitors. -/
structure Shadow (B : Type u₁) [Bicategory.{w₁, v₁} B] (D : Type u₂) [Category.{v₂} D] where
  /-- The trace `⟪F⟫` of an endomorphism `F : a ⟶ a`. -/ obj (a : B) : (a ⟶ a) ⥤ D
  /-- The cyclicity isomorphism. -/
  cyc {a b : B} (f : a ⟶ b) (g : b ⟶ a) : (obj a).obj (f ≫ g) ≅ (obj b).obj (g ≫ f)
  cyc_naturality_left {a b : B} {f f' : a ⟶ b} (φ : f ⟶ f') (g : b ⟶ a) :
    (obj a).map (φ ▷ g) ≫ (cyc f' g).hom = (cyc f g).hom ≫ (obj b).map (g ◁ φ)
  cyc_naturality_right {a b : B} (f : a ⟶ b) {g g' : b ⟶ a} (ψ : g ⟶ g') :
    (obj a).map (f ◁ ψ) ≫ (cyc f g').hom = (cyc f g).hom ≫ (obj b).map (ψ ▷ f)
  cyc_cyc {a b : B} (f : a ⟶ b) (g : b ⟶ a) : (cyc f g).hom ≫ (cyc g f).hom = 𝟙 _
  cyc_id {a : B} (f : a ⟶ a) : (cyc f (𝟙 a)).hom ≫ (obj a).map (λ_ f).hom = (obj a).map (ρ_ f).hom
  cyc_assoc {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ a) :
    (cyc (f ≫ g) h).hom ≫ (obj c).map (α_ h f g).inv = (obj a).map (α_ f g h).hom ≫
      (cyc f (g ≫ h)).hom ≫ (obj b).map (α_ g h f).hom ≫ (cyc g (h ≫ f)).hom

/-- The map of traces induced by a 1-morphism `Φ : a ⟶ b` with right adjoint `Ψ` and a 2-morphism
`α : F₁ ≫ Φ ⟶ Φ ≫ F₂`: the unit of the adjunction, `α`, cyclicity and the counit. -/
def Shadow.trMap {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Category.{v₂} D]
    (S : Shadow B D) {a b : B} {F₁ : a ⟶ a} {F₂ : b ⟶ b} {Φ : a ⟶ b} {Ψ : b ⟶ a} (adj : Φ ⊣ Ψ)
    (α : F₁ ≫ Φ ⟶ Φ ≫ F₂) : (S.obj a).obj F₁ ⟶ (S.obj b).obj F₂ :=
  (S.obj a).map ((ρ_ F₁).inv ≫ F₁ ◁ adj.unit ≫ (α_ F₁ Φ Ψ).inv ≫ α ▷ Ψ ≫ (α_ Φ F₂ Ψ).hom) ≫
    (S.cyc Φ (F₂ ≫ Ψ)).hom ≫ (S.obj b).map ((α_ F₂ Ψ Φ).hom ≫ F₂ ◁ adj.counit ≫ (ρ_ F₂).hom)

end CategoryTheory.Bicategory
