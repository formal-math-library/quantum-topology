/-
Both zigzags of a universal pair are invertible when its counit has a section.
-/
import Canon.Lemmas.BraidedDualizability.DualAbsorption

/-!
# Zigzags of a universal pair

Let `η : 𝟙 a ⟶ f ≫ g` and `ε : g ≫ f ⟶ 𝟙 b` be a universal pair such that `f ≫ g` is a left
adjoint, the counit whiskered by `f` has a section, the universal map of the unit is injective
on endomorphisms and only the identity fixes the counit. Then both zigzags are invertible: the
section gives a section of the zigzag on `f`, and the other two hypotheses make it an inverse.

* `IsUniversalPair.isIso_zigzags`: both zigzags are invertible.
-/

namespace BraidedDualizability.ThreeCells

open CategoryTheory Bicategory Category

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

namespace IsUniversalPair

variable {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b} (h : IsUniversalPair η ε)

include h

/-- A universal pair whose whiskered counit has a section has invertible zigzags when the map of
the unit is injective on endomorphisms and only the identity fixes the counit. -/
theorem isIso_zigzags [IsLeftAdjoint (f ≫ g)]
    (hsec : ∃ s : f ⟶ f ≫ g ≫ f, s ≫ f ◁ ε ≫ (ρ_ f).hom = 𝟙 f)
    (hη : Function.Injective fun j : g ⟶ g => η ≫ f ◁ j)
    (hε : ∀ j : f ⟶ f, g ◁ j ≫ ε = ε → j = 𝟙 f) :
    IsIso (zigzag η ε) ∧ IsIso (cozigzag η ε) := by
  obtain ⟨s, hs⟩ := h.exists_comp_zigzag_eq_id hsec
  have unit : ∀ ε₀ : g ≫ f ⟶ 𝟙 b, η ≫ f ◁ cozigzag η ε₀ = η ≫ zigzag η ε₀ ▷ g := fun ε₀ => by
    calc η ≫ f ◁ cozigzag η ε₀
        = 𝟙 _ ⊗≫ (η ▷ 𝟙 a ≫ (f ≫ g) ◁ η) ⊗≫ f ◁ ε₀ ▷ g ⊗≫ 𝟙 _ := by
          simp only [cozigzag]; bicategory
      _ = η ≫ zigzag η ε₀ ▷ g := by
          rw [← whisker_exchange]; simp only [zigzag]; bicategory
  let ε' : g ≫ f ⟶ 𝟙 b := g ◁ s ≫ ε
  have hz : zigzag η ε' = 𝟙 f := by
    calc zigzag η ε'
        = 𝟙 f ⊗≫ (η ▷ f ≫ (f ≫ g) ◁ s) ⊗≫ f ◁ ε ⊗≫ 𝟙 f := by
          simp only [zigzag, ε']; bicategory
      _ = s ≫ zigzag η ε := by
          rw [← whisker_exchange]; simp only [zigzag]; bicategory
      _ = 𝟙 f := hs
  have hw : cozigzag η ε' = 𝟙 g := hη (by simp [unit, hz])
  have hzs : zigzag η ε ≫ s = 𝟙 f := hε _ <| by
    calc g ◁ (zigzag η ε ≫ s) ≫ ε = g ◁ zigzag η ε ≫ ε' := by simp [ε']
      _ = 𝟙 _ ⊗≫ g ◁ η ▷ f ⊗≫ ((g ≫ f) ◁ ε ≫ ε' ▷ 𝟙 b) ⊗≫ 𝟙 _ := by
          simp only [zigzag]; bicategory
      _ = cozigzag η ε' ▷ f ≫ ε := by
          rw [whisker_exchange]; simp only [cozigzag]; bicategory
      _ = ε := by simp [hw]
  obtain ⟨r, hr⟩ := h.unit g (η ≫ s ▷ g)
  have hr' : η ≫ f ◁ r = η ≫ s ▷ g := hr
  refine ⟨⟨s, hzs, hs⟩, r, hη ?_, hη ?_⟩
  · change η ≫ f ◁ (cozigzag η ε ≫ r) = η ≫ f ◁ 𝟙 g
    rw [Bicategory.whiskerLeft_comp, reassoc_of% (unit ε), ← whisker_exchange, reassoc_of% hr',
      ← comp_whiskerRight, hs]
    simp
  · change η ≫ f ◁ (r ≫ cozigzag η ε) = η ≫ f ◁ 𝟙 g
    rw [Bicategory.whiskerLeft_comp, reassoc_of% hr', ← whisker_exchange, reassoc_of% (unit ε),
      ← comp_whiskerRight, hzs]
    simp

end IsUniversalPair

end BraidedDualizability.ThreeCells
