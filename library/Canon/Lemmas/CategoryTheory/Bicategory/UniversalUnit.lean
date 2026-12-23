import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Adjunctions from a universal unit

Let `η : 𝟙 a ⟶ f ≫ g` be a 2-morphism such that an endomorphism of `g` is determined by its effect
on `η`.  If some `ε : g ≫ f ⟶ 𝟙 b` satisfies the triangle identity of `f`, then `f` is left adjoint
to `g`.

## Main result

* `CategoryTheory.Bicategory.nonempty_adjunction_of_injective`
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- One triangle identity is enough if the unit detects the endomorphisms of the right adjoint. -/
theorem nonempty_adjunction_of_injective {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b}
    (hη : ∀ β : g ⟶ g, η ≫ f ◁ β = η → β = 𝟙 g)
    (h : leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv) : Nonempty (f ⊣ g) := by
  have key := hη ((ρ_ g).inv ≫ rightZigzag η ε ≫ (λ_ g).hom) <| by
    calc η ≫ f ◁ ((ρ_ g).inv ≫ rightZigzag η ε ≫ (λ_ g).hom)
        = 𝟙 _ ⊗≫ (η ▷ 𝟙 a ≫ (f ≫ g) ◁ η) ⊗≫ f ◁ ε ▷ g ⊗≫ 𝟙 _ := by
          dsimp only [rightZigzag]
          bicategory
      _ = 𝟙 _ ⊗≫ 𝟙 a ◁ η ⊗≫ leftZigzag η ε ▷ g ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
          dsimp only [leftZigzag]
          bicategory
      _ = η := by
          rw [h]
          bicategory
  refine ⟨{ unit := η, counit := ε, left_triangle := h, right_triangle := ?_ }⟩
  rw [← cancel_epi (ρ_ g).inv, ← cancel_mono (λ_ g).hom, Category.assoc, key]
  simp

/-- **Adjunctions from universal arrows.** -/
theorem nonempty_adjunction_of_universal {x m : a ⟶ a} {i k : b ⟶ b} {l r y : a ⟶ b}
    (x₁ : x ≅ 𝟙 a) (i₁ : i ≅ 𝟙 b) (s₃ : f ≫ g ≅ m) (s₁ : m ≫ f ≅ l) (s₀ : g ≫ f ≅ k)
    (s₂ : f ≫ k ≅ l) (s : x ≫ f ≅ y) (s' : f ≫ i ≅ r)
    (hs : s₃.hom ▷ f ≫ s₁.hom = (α_ f g f).hom ≫ f ◁ s₀.hom ≫ s₂.hom)
    {e : x ⟶ m} {e' : y ⟶ l} (h : e ▷ f ≫ s₁.hom = s.hom ≫ e')
    (he : ∀ β : g ⟶ g, e ≫ s₃.inv ≫ f ◁ β ≫ s₃.hom = e → β = 𝟙 g)
    (he' : ∀ u : y ⟶ r, ∃ v : k ⟶ i, e' ≫ s₂.inv ≫ f ◁ v ≫ s'.hom = u) :
    Nonempty (f ⊣ g) := by
  obtain ⟨v, hv⟩ := he' (s.inv ≫ x₁.hom ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv ≫ f ◁ i₁.inv ≫ s'.hom)
  refine nonempty_adjunction_of_injective (η := x₁.inv ≫ e ≫ s₃.inv)
    (ε := s₀.hom ≫ v ≫ i₁.hom) (fun β hβ => he β ?_) ?_
  · rw [← cancel_epi x₁.inv, ← cancel_mono s₃.inv]
    simpa using hβ
  · have hs' : s₃.inv ▷ f ≫ (α_ f g f).hom ≫ f ◁ s₀.hom = s₁.hom ≫ s₂.inv := by
      rw [← cancel_epi (s₃.hom ▷ f), ← cancel_mono s₂.hom]
      simpa using hs.symm
    calc leftZigzag (x₁.inv ≫ e ≫ s₃.inv) (s₀.hom ≫ v ≫ i₁.hom)
        = x₁.inv ▷ f ≫ e ▷ f ≫ (s₃.inv ▷ f ≫ (α_ f g f).hom ≫ f ◁ s₀.hom) ≫ f ◁ v ≫
            f ◁ i₁.hom := by
          dsimp only [leftZigzag]
          bicategory
      _ = x₁.inv ▷ f ≫ s.hom ≫ (e' ≫ s₂.inv ≫ f ◁ v ≫ s'.hom) ≫ s'.inv ≫ f ◁ i₁.hom := by
          rw [hs']
          simp [reassoc_of% h]
      _ = (λ_ f).hom ≫ (ρ_ f).inv := by
          rw [hv]
          simp

end CategoryTheory.Bicategory
