/-
The two sides of a reversed cusp flip with their cusps moved along isomorphisms.
-/
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Data

/-!
# The sides of a reversed cusp flip

In any bicategory, a piece followed by isomorphisms and a cancelled zigzag is, up to fixed
isomorphisms of the ends, the side of the flip with the same piece and zigzag, and likewise for a
created zigzag followed by a piece.

## Main results

* `Canon.Bridge.OrientedDictionary.saddleThenCusp_eq`,
  `Canon.Bridge.OrientedDictionary.cuspThenSaddle_eq`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Canon.Bridge.OrientedDictionary

variable {B : Type u} [Bicategory.{w, v} B] {x y : B}

/-- A piece, isomorphisms, then a cusp. -/
theorem saddleThenCusp_eq {I J J₁ : x ⟶ x} {Rb R L Y p p' : x ⟶ y} {Z Zf Zs : y ⟶ y} (τ : I ≅ 𝟙 x)
    (η : I ⟶ J) (a : Rb ≅ R) (ci : J ⟶ J₁) (c₁ : J₁ ≫ R ⟶ p) (m : p ⟶ p') (c₂ : p' ⟶ L ≫ Zs)
    (k : Zs ⟶ Zf) (ω : Y ≅ L) (rb : Z ≅ Zf) (cp : Zf ⟶ 𝟙 y) :
    (((η ▷ Rb ≫ J ◁ 𝟙 Rb) ▷ 𝟙 y ≫ (J ≫ Rb) ◁ 𝟙 (𝟙 y)) ≫
        ((ρ_ (J ≫ Rb)).hom ≫ J ◁ a.hom ≫ ci ▷ R ≫ c₁ ≫ m ≫ c₂ ≫ L ◁ k ≫ ω.inv ▷ Zf ≫
          Y ◁ rb.inv)) ≫ (𝟙 Y ▷ Z ≫ Y ◁ (rb.hom ≫ cp)) =
      ((ρ_ (I ≫ Rb)).hom ≫ τ.hom ▷ Rb ≫ (λ_ Rb).hom ≫ a.hom) ≫
        ((λ_ R).inv ≫ (τ.inv ≫ η ≫ ci) ▷ R ≫ c₁ ≫ m ≫ c₂ ≫ L ◁ (k ≫ cp ≫ 𝟙 _) ≫ (ρ_ L).hom) ≫
          ω.inv ≫ (ρ_ Y).inv := by
  have e : (τ.hom ▷ Rb ≫ (λ_ Rb).hom ≫ a.hom) ≫ (λ_ R).inv ≫ τ.inv ▷ R = I ◁ a.hom := by
    rw [Category.assoc, Category.assoc, leftUnitor_inv_naturality_assoc,
      Iso.hom_inv_id_assoc, whisker_exchange, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
      id_whiskerRight, Category.id_comp]
  have e' : L ◁ cp ≫ (ρ_ L).hom ≫ ω.inv ≫ (ρ_ Y).inv = ω.inv ▷ Zf ≫ Y ◁ cp := by
    rw [← whisker_exchange, ← rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Bicategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id] at e e' ⊢
  rw [reassoc_of% e, e', Bicategory.whiskerLeft_inv_hom_assoc, rightUnitor_naturality_assoc,
    ← whisker_exchange_assoc]

/-- A cusp, isomorphisms, then a piece. -/
theorem cuspThenSaddle_eq {z : B} {I : x ⟶ x} {J₁ J J' I' : z ⟶ z} {α : x ⟶ z} {q : z ⟶ x}
    {Rb R L p p' : x ⟶ y} {Z Zf : y ⟶ y} (τ : I ≅ 𝟙 x) (a : Rb ≅ R) (t : I' ≅ 𝟙 z)
    (ε : 𝟙 x ≅ α ≫ q) (d₁ : R ≫ Zf ⟶ p) (m : p ⟶ p') (d₂ : p' ⟶ α ≫ J₁ ≫ q ≫ L) (cm : J₁ ⟶ J)
    (ν : J ⟶ J') (η : J' ⟶ I') (rb : Z ≅ Zf) (cpi : 𝟙 y ⟶ Zf) :
    ((𝟙 (I ≫ Rb) ▷ 𝟙 y ≫ (I ≫ Rb) ◁ (cpi ≫ rb.inv)) ≫
        ((I ≫ Rb) ◁ rb.hom ≫ (τ.hom ▷ Rb ≫ (λ_ Rb).hom ≫ a.hom) ▷ Zf ≫ d₁ ≫ m ≫ d₂ ≫
          α ◁ ((cm ≫ ν) ▷ (q ≫ L)) ≫ α ◁ (α_ J' q L).inv ≫ (α_ α (J' ≫ q) L).inv ≫
            (ρ_ ((α ≫ J' ≫ q) ≫ L)).inv)) ≫
      (((𝟙 α ▷ (J' ≫ q) ≫ α ◁ (η ▷ q ≫ I' ◁ 𝟙 q)) ▷ L ≫ (α ≫ I' ≫ q) ◁ 𝟙 L) ▷ 𝟙 y ≫
        ((α ≫ I' ≫ q) ≫ L) ◁ 𝟙 (𝟙 y)) =
      ((ρ_ (I ≫ Rb)).hom ≫ τ.hom ▷ Rb ≫ (λ_ Rb).hom ≫ a.hom) ≫
        ((ρ_ R).inv ≫ R ◁ cpi ≫ d₁ ≫ m ≫ d₂ ≫
          α ◁ ((cm ≫ (ν ≫ η) ≫ t.hom) ▷ (q ≫ L)) ⊗≫ ε.inv ▷ L ⊗≫ 𝟙 L) ≫
          ((whiskerLeftIso α (whiskerRightIso t q ≪≫ λ_ q) ≪≫ ε.symm) ▷ᵢ L ≪≫ λ_ L).inv ≫
            (ρ_ ((α ≫ I' ≫ q) ≫ L)).inv := by
  have e : ((τ.hom ▷ Rb ≫ (λ_ Rb).hom ≫ a.hom) ≫ (ρ_ R).inv) ≫ R ◁ cpi =
      (ρ_ _).inv ≫ (I ≫ Rb) ◁ cpi ≫ (τ.hom ▷ Rb ≫ (λ_ Rb).hom ≫ a.hom) ▷ Zf := by
    rw [Category.assoc (τ.hom ▷ Rb ≫ _), rightUnitor_inv_naturality_assoc, ← whisker_exchange]
  simp only [bicategoricalComp, BicategoricalCoherence.iso]
  simp only [Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc] at e ⊢
  simp at e ⊢
  rw [reassoc_of% e, Iso.hom_inv_id_assoc, ← Bicategory.whiskerLeft_comp_assoc α (t.hom ▷ q ▷ L),
    ← comp_whiskerRight, ← comp_whiskerRight]
  simp

end Canon.Bridge.OrientedDictionary
