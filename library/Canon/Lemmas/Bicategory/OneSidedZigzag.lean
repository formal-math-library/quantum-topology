/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean
  Copyright (c) 2023 Yuma Mizuno. Authors: Yuma Mizuno, Fernando Chu
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjunctions from zigzags with one-sided inverses

A unit and a counit whose first zigzag is a split monomorphism and whose second one is a
monomorphism make two 1-morphisms adjoint: a retraction of the first zigzag corrects the unit. The
unit may start at, and the counit may end at, a 1-morphism isomorphic to the identity.

## Main results

* `CategoryTheory.Bicategory.nonempty_adjunction_of_isSplitMono`: the adjunction.
* `CategoryTheory.Bicategory.nonempty_adjunction_of_zigzags`: the same up to isomorphisms with the
  identities.
-/

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- For a unit which satisfies the left triangle identity, the second zigzag can be left away
before the second zigzag of another unit with the same counit. -/
theorem rightZigzag_comp_of_left_triangle {η η' : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b}
    (h : leftZigzag η ε = (λ_ _).hom ≫ (ρ_ _).inv) :
    rightZigzag η ε ⊗≫ rightZigzag η' ε = rightZigzag η' ε := by
  dsimp only [rightZigzag]
  calc
    _ = g ◁ η ⊗≫ ((ε ▷ g ▷ 𝟙 a) ≫ (𝟙 b ≫ g) ◁ η') ⊗≫ ε ▷ g := by
      bicategory
    _ = 𝟙 _ ⊗≫ g ◁ (η ▷ 𝟙 a ≫ (f ≫ g) ◁ η') ⊗≫ (ε ▷ (g ≫ f) ≫ 𝟙 b ◁ ε) ▷ g ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = g ◁ η' ⊗≫ g ◁ leftZigzag η ε ▷ g ⊗≫ ε ▷ g := by
      rw [← whisker_exchange, ← whisker_exchange, leftZigzag]; bicategory
    _ = g ◁ η' ⊗≫ ε ▷ g := by
      rw [h]; bicategory

/-- A unit and a counit whose zigzags are a split monomorphism and a monomorphism make two
1-morphisms adjoint. -/
theorem nonempty_adjunction_of_isSplitMono (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    [IsSplitMono (leftZigzag η ε)] [Mono (rightZigzag η ε)] : Nonempty (f ⊣ g) := by
  let s : f ⟶ f := (ρ_ f).inv ≫ retraction (leftZigzag η ε) ≫ (λ_ f).hom
  have h : leftZigzag (η ≫ s ▷ g) ε = (λ_ f).hom ≫ (ρ_ f).inv := by
    calc
      _ = η ▷ f ⊗≫ (s ▷ (g ≫ f) ≫ f ◁ ε) := by bicategory
      _ = leftZigzag η ε ≫ s ▷ 𝟙 b := by rw [← whisker_exchange, leftZigzag]; bicategory
      _ = _ := by simp [s]
  refine ⟨_, ε, h, ?_⟩
  have h' : rightZigzag (η ≫ s ▷ g) ε ≫ (λ_ g).hom ≫ (ρ_ g).inv = 𝟙 _ := by
    rw [← cancel_mono (rightZigzag η ε), Category.id_comp]
    refine Eq.trans ?_ (rightZigzag_comp_of_left_triangle (η' := η) h)
    simp [bicategoricalComp]
  rw [← cancel_mono ((λ_ g).hom ≫ (ρ_ g).inv), h']
  simp

/-- A unit and a counit, up to isomorphisms of their ends with identities, whose zigzags have right
inverses make two 1-morphisms adjoint. -/
theorem nonempty_adjunction_of_zigzags {c : a ⟶ a} {d : b ⟶ b} (i : 𝟙 a ≅ c) (j : d ≅ 𝟙 b)
    {η : c ⟶ f ≫ g} {ε : g ≫ f ⟶ d} {s : f ≫ d ⟶ c ≫ f} {s' : d ≫ g ⟶ g ≫ c}
    (h : η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε ≫ s = 𝟙 (c ≫ f))
    (h' : g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g ≫ s' = 𝟙 (g ≫ c)) : Nonempty (f ⊣ g) := by
  have h1 : IsSplitMono (leftZigzag (i.hom ≫ η) (ε ≫ j.hom)) :=
    ⟨⟨f ◁ j.inv ≫ s ≫ i.inv ▷ f, by
      calc
        _ = i.hom ▷ f ≫ (η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε ≫ f ◁ (j.hom ≫ j.inv) ≫ s) ≫
            i.inv ▷ f := by bicategory
        _ = 𝟙 _ := by
          rw [j.hom_inv_id, whiskerLeft_id, Category.id_comp, h, Category.id_comp,
            hom_inv_whiskerRight]⟩⟩
  have h2 : IsSplitMono (rightZigzag (i.hom ≫ η) (ε ≫ j.hom)) :=
    ⟨⟨j.inv ▷ g ≫ s' ≫ g ◁ i.inv, by
      calc
        _ = g ◁ i.hom ≫ (g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g ≫ (j.hom ≫ j.inv) ▷ g ≫ s') ≫
            g ◁ i.inv := by bicategory
        _ = 𝟙 _ := by
          rw [j.hom_inv_id, id_whiskerRight, Category.id_comp, h', Category.id_comp,
            whiskerLeft_hom_inv]⟩⟩
  exact nonempty_adjunction_of_isSplitMono (i.hom ≫ η) (ε ≫ j.hom)

end CategoryTheory.Bicategory
