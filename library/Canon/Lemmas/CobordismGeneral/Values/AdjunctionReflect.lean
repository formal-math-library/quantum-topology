/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean
  Copyright (c) 2023 Yuma Mizuno. Authors: Yuma Mizuno, Fernando Chu
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Reflecting adjunctions along locally full and faithful pseudofunctors

A pseudofunctor which is full and faithful on the categories of 1-morphisms among two objects
detects the adjunctions between them.

## Main results

* `CobordismGeneral.Values.exists_adjunction_of_map`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace CobordismGeneral.Values

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (F : B ⥤ᵖ C) {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- The image of a left zigzag of any two 2-morphisms. -/
theorem map₂_leftZigzag (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    leftZigzag ((F.mapId a).inv ≫ F.map₂ η ≫ (F.mapComp f g).hom)
      ((F.mapComp g f).inv ≫ F.map₂ ε ≫ (F.mapId b).hom) =
    (F.mapId a).inv ▷ F.map f ⊗≫ (F.mapComp (𝟙 a) f).inv ≫
      F.map₂ (leftZigzag η ε) ≫
        (F.mapComp f (𝟙 b)).hom ⊗≫ F.map f ◁ (F.mapId b).hom := by
  simp [leftZigzag, bicategoricalComp]

/-- The image of a right zigzag of any two 2-morphisms. -/
theorem map₂_rightZigzag (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    rightZigzag ((F.mapId a).inv ≫ F.map₂ η ≫ (F.mapComp f g).hom)
      ((F.mapComp g f).inv ≫ F.map₂ ε ≫ (F.mapId b).hom) =
    F.map g ◁ (F.mapId a).inv ⊗≫ (F.mapComp g (𝟙 a)).inv ≫
      F.map₂ (rightZigzag η ε) ≫
        (F.mapComp (𝟙 b) g).hom ⊗≫ (F.mapId b).hom ▷ F.map g := by
  simp [rightZigzag, bicategoricalComp, F.map₂_iso_inv]

/-- **Adjunctions are reflected.**  If a pseudofunctor is full and faithful on the categories of
1-morphisms among `a` and `b`, then `f ⊣ g` as soon as their images are adjoint; the unit of the
adjunction is over the given one. -/
theorem exists_adjunction_of_map [(F.mapFunctor a a).Full] [(F.mapFunctor b b).Full]
    [(F.mapFunctor a b).Faithful] [(F.mapFunctor b a).Faithful]
    (adj : F.map f ⊣ F.map g) :
    ∃ adj' : f ⊣ g, F.map₂ adj'.unit = (F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv ∧
      F.map₂ adj'.counit = (F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv := by
  obtain ⟨η, hη⟩ := (F.mapFunctor a a).map_surjective
    ((F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv : F.map (𝟙 a) ⟶ F.map (f ≫ g))
  obtain ⟨ε, hε⟩ := (F.mapFunctor b b).map_surjective
    ((F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv : F.map (g ≫ f) ⟶ F.map (𝟙 b))
  replace hη : F.map₂ η = (F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv := hη
  replace hε : F.map₂ ε = (F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv := hε
  have hη' : (F.mapId a).inv ≫ F.map₂ η ≫ (F.mapComp f g).hom = adj.unit := by simp [hη]
  have hε' : (F.mapComp g f).inv ≫ F.map₂ ε ≫ (F.mapId b).hom = adj.counit := by simp [hε]
  refine ⟨⟨η, ε, (F.mapFunctor a b).map_injective ?_, (F.mapFunctor b a).map_injective ?_⟩,
    hη, hε⟩
  · show F.map₂ (leftZigzag η ε) = F.map₂ _
    have h := map₂_leftZigzag F η ε
    rw [hη', hε', adj.left_triangle] at h
    rw [← cancel_epi ((F.mapId a).inv ▷ F.map f ≫ (F.mapComp (𝟙 a) f).inv),
      ← cancel_mono ((F.mapComp f (𝟙 b)).hom ≫ F.map f ◁ (F.mapId b).hom)]
    simp only [bicategoricalComp, Category.assoc] at h ⊢
    simpa [F.map₂_iso_inv] using h.symm
  · show F.map₂ (rightZigzag η ε) = F.map₂ _
    have h := map₂_rightZigzag F η ε
    rw [hη', hε', adj.right_triangle] at h
    rw [← cancel_epi (F.map g ◁ (F.mapId a).inv ≫ (F.mapComp g (𝟙 a)).inv),
      ← cancel_mono ((F.mapComp (𝟙 b) g).hom ≫ (F.mapId b).hom ▷ F.map g)]
    simp only [bicategoricalComp, Category.assoc] at h ⊢
    simpa [F.map₂_iso_inv] using h.symm

end CobordismGeneral.Values
