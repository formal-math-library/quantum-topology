import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Adjunctions from a universal counit

Let `ε : g ≫ f ⟶ 𝟙 b` be a 2-morphism such that an endomorphism of `g` is determined by its effect
on `ε`.  If some `η : 𝟙 a ⟶ f ≫ g` satisfies the triangle identity of `f`, then `f` is left adjoint
to `g`.

## Main result

* `CategoryTheory.Bicategory.nonempty_adjunction_of_injective_counit`
* `CategoryTheory.Bicategory.nonempty_adjunction_of_couniversal`
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- One triangle identity is enough if the counit detects the endomorphisms of the right
adjoint. -/
theorem nonempty_adjunction_of_injective_counit {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b}
    (hε : ∀ β : g ⟶ g, β ▷ f ≫ ε = ε → β = 𝟙 g)
    (h : leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv) : Nonempty (f ⊣ g) := by
  have key := hε ((ρ_ g).inv ≫ rightZigzag η ε ≫ (λ_ g).hom) <| by
    calc ((ρ_ g).inv ≫ rightZigzag η ε ≫ (λ_ g).hom) ▷ f ≫ ε
        = 𝟙 _ ⊗≫ g ◁ η ▷ f ⊗≫ (ε ▷ (g ≫ f) ≫ 𝟙 b ◁ ε) ⊗≫ 𝟙 _ := by
          dsimp only [rightZigzag]
          bicategory
      _ = 𝟙 _ ⊗≫ g ◁ leftZigzag η ε ⊗≫ ε := by
          rw [← whisker_exchange]
          dsimp only [leftZigzag]
          bicategory
      _ = ε := by
          rw [h]
          bicategory
  refine ⟨{ unit := η, counit := ε, left_triangle := h, right_triangle := ?_ }⟩
  rw [← cancel_epi (ρ_ g).inv, ← cancel_mono (λ_ g).hom, Category.assoc, key]
  simp

/-- **Adjunctions from universal arrows to the opposite.** -/
theorem nonempty_adjunction_of_couniversal {i k : a ⟶ a} {x m : b ⟶ b} {l r y : a ⟶ b}
    (x₁ : x ≅ 𝟙 b) (i₁ : i ≅ 𝟙 a) (s₃ : f ≫ g ≅ k) (s₁ : k ≫ f ≅ l) (s₀ : g ≫ f ≅ m)
    (s₂ : f ≫ m ≅ l) (s : f ≫ x ≅ y) (s' : i ≫ f ≅ r)
    (hs : s₃.hom ▷ f ≫ s₁.hom = (α_ f g f).hom ≫ f ◁ s₀.hom ≫ s₂.hom)
    {e : m ⟶ x} {e' : l ⟶ y} (h : f ◁ e ≫ s.hom = s₂.hom ≫ e')
    (he : ∀ β : g ⟶ g, (s₀.inv ≫ β ▷ f ≫ s₀.hom) ≫ e = e → β = 𝟙 g)
    (he' : ∀ u : r ⟶ y, ∃ v : i ⟶ k, (s'.inv ≫ v ▷ f ≫ s₁.hom) ≫ e' = u) :
    Nonempty (f ⊣ g) := by
  obtain ⟨v, hv⟩ := he' (s'.inv ≫ i₁.hom ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv ≫ f ◁ x₁.inv ≫ s.hom)
  refine nonempty_adjunction_of_injective_counit (η := i₁.inv ≫ v ≫ s₃.inv)
    (ε := s₀.hom ≫ e ≫ x₁.hom) (fun β hβ => he β ?_) ?_
  · rw [← cancel_epi s₀.hom, ← cancel_mono x₁.hom]
    simpa using hβ
  · have hs' : s₃.inv ▷ f ≫ (α_ f g f).hom ≫ f ◁ s₀.hom = s₁.hom ≫ s₂.inv := by
      rw [← cancel_epi (s₃.hom ▷ f), ← cancel_mono s₂.hom]
      simpa using hs.symm
    have h' : s₂.inv ≫ f ◁ e = e' ≫ s.inv := by
      rw [← cancel_epi s₂.hom, ← cancel_mono s.hom]
      simpa using h
    calc leftZigzag (i₁.inv ≫ v ≫ s₃.inv) (s₀.hom ≫ e ≫ x₁.hom)
        = i₁.inv ▷ f ≫ v ▷ f ≫ (s₃.inv ▷ f ≫ (α_ f g f).hom ≫ f ◁ s₀.hom) ≫ f ◁ e ≫
            f ◁ x₁.hom := by
          dsimp only [leftZigzag]
          bicategory
      _ = i₁.inv ▷ f ≫ s'.hom ≫ ((s'.inv ≫ v ▷ f ≫ s₁.hom) ≫ e') ≫ s.inv ≫ f ◁ x₁.hom := by
          rw [hs']
          simp [reassoc_of% h']
      _ = (λ_ f).hom ≫ (ρ_ f).inv := by
          rw [hv]
          simp

end CategoryTheory.Bicategory
