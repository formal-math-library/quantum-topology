/-
Rearrangements of the pastings in the axiom of two objects moving past two.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Pastings in general position

Both sides of (SM4) are pastings of a dozen cells that act on separate stretches of a path.  The
two encodings list the cells in different orders and put the conjugating units at different
places; these lemmas compare the orders in an arbitrary bicategory, one lemma for each side and
each stretch.
-/

universe w v u

open CategoryTheory Bicategory

namespace Canon.Bridge

variable {B : Type u} [Bicategory.{w, v} B]

/-- The short side: a unit inserted at the right end cancels, a counit at the left end moves
forward. -/
theorem shuffleSide_short {x₀ x₁ x₂ x₃ x₄ x₅ z₁ z₂ z₃ z₄ y₁ y₂ y₄ : B}
    {l₁ : x₀ ⟶ x₁} {l₂ : x₁ ⟶ x₂} {l₃ : x₂ ⟶ x₃} {l₄ : x₃ ⟶ x₄} {l₅ : x₄ ⟶ x₅} {q : x₅ ⟶ z₁}
    {m₇ : z₁ ⟶ x₅} {p : x₂ ⟶ z₂} {b : z₂ ⟶ z₃} {r : z₃ ⟶ x₅} {a₀ : x₁ ⟶ x₀} {m₁ : x₀ ⟶ y₁}
    {g : y₁ ⟶ z₂} {ri : z₃ ⟶ z₄} {m₅ : z₄ ⟶ y₄} {m₆ : y₄ ⟶ z₁} {m₂ : y₁ ⟶ y₂} {m₃₄ : y₂ ⟶ z₄}
    (E : 𝟙 x₅ ⟶ q ≫ m₇) (hR : l₃ ≫ l₄ ≫ l₅ ⟶ p ≫ b ≫ r) (lm : l₂ ≫ p ⟶ a₀ ≫ m₁ ≫ g)
    (sp : r ⟶ ri ≫ m₅ ≫ m₆ ≫ m₇) (q₇ : m₇ ≫ q ⟶ 𝟙 z₁)
    (htri : m₇ ◁ E ⊗≫ q₇ ▷ m₇ = (ρ_ m₇).hom ≫ (λ_ m₇).inv)
    (hS : g ≫ b ≫ ri ⟶ m₂ ≫ m₃₄) (F : l₁ ≫ a₀ ⟶ 𝟙 x₀) :
    𝟙 (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) ⊗≫ (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) ◁ E ⊗≫
      (l₁ ≫ l₂) ◁ hR ▷ (q ≫ m₇) ⊗≫ l₁ ◁ lm ▷ (b ≫ r ≫ q ≫ m₇) ⊗≫
      (l₁ ≫ a₀ ≫ m₁ ≫ g ≫ b) ◁ sp ▷ (q ≫ m₇) ⊗≫
      (l₁ ≫ a₀ ≫ m₁ ≫ g ≫ b ≫ ri ≫ m₅ ≫ m₆) ◁ q₇ ▷ m₇ ⊗≫
      (l₁ ≫ a₀ ≫ m₁) ◁ hS ▷ (m₅ ≫ m₆ ≫ m₇) ⊗≫ F ▷ (m₁ ≫ m₂ ≫ m₃₄ ≫ m₅ ≫ m₆ ≫ m₇) ⊗≫
      𝟙 (m₁ ≫ m₂ ≫ m₃₄ ≫ m₅ ≫ m₆ ≫ m₇) =
    𝟙 (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) ⊗≫ (l₁ ≫ l₂) ◁ hR ⊗≫ l₁ ◁ lm ▷ (b ≫ r) ⊗≫
      F ▷ (m₁ ≫ g ≫ b ≫ r) ⊗≫ (m₁ ≫ g ≫ b) ◁ sp ⊗≫ m₁ ◁ hS ▷ (m₅ ≫ m₆ ≫ m₇) ⊗≫
      𝟙 (m₁ ≫ m₂ ≫ m₃₄ ≫ m₅ ≫ m₆ ≫ m₇) := by
  calc
    _ = 𝟙 (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) ⊗≫
        ((l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) ◁ E ≫
          (𝟙 (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) ⊗≫ (l₁ ≫ l₂) ◁ hR ⊗≫ l₁ ◁ lm ▷ (b ≫ r) ⊗≫
            (l₁ ≫ a₀ ≫ m₁ ≫ g ≫ b) ◁ sp) ▷ (q ≫ m₇)) ⊗≫
        (l₁ ≫ a₀ ≫ m₁ ≫ g ≫ b ≫ ri ≫ m₅ ≫ m₆) ◁ q₇ ▷ m₇ ⊗≫
        (l₁ ≫ a₀ ≫ m₁) ◁ hS ▷ (m₅ ≫ m₆ ≫ m₇) ⊗≫ F ▷ (m₁ ≫ m₂ ≫ m₃₄ ≫ m₅ ≫ m₆ ≫ m₇) ⊗≫
        𝟙 (m₁ ≫ m₂ ≫ m₃₄ ≫ m₅ ≫ m₆ ≫ m₇) := by bicategory
    _ = 𝟙 (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) ⊗≫
        (l₁ ≫ l₂) ◁ hR ⊗≫ l₁ ◁ lm ▷ (b ≫ r) ⊗≫ (l₁ ≫ a₀ ≫ m₁ ≫ g ≫ b) ◁ sp ⊗≫
        (l₁ ≫ a₀ ≫ m₁ ≫ g ≫ b ≫ ri ≫ m₅ ≫ m₆) ◁ (m₇ ◁ E ⊗≫ q₇ ▷ m₇) ⊗≫
        (l₁ ≫ a₀ ≫ m₁) ◁ hS ▷ (m₅ ≫ m₆ ≫ m₇) ⊗≫ F ▷ (m₁ ≫ m₂ ≫ m₃₄ ≫ m₅ ≫ m₆ ≫ m₇) ⊗≫
        𝟙 (m₁ ≫ m₂ ≫ m₃₄ ≫ m₅ ≫ m₆ ≫ m₇) := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) ⊗≫ (l₁ ≫ l₂) ◁ hR ⊗≫ l₁ ◁ lm ▷ (b ≫ r) ⊗≫
        ((l₁ ≫ a₀) ◁ ((m₁ ≫ g ≫ b) ◁ sp ⊗≫ m₁ ◁ hS ▷ (m₅ ≫ m₆ ≫ m₇)) ≫
          F ▷ (m₁ ≫ (m₂ ≫ m₃₄) ≫ m₅ ≫ m₆ ≫ m₇)) ⊗≫
        𝟙 (m₁ ≫ m₂ ≫ m₃₄ ≫ m₅ ≫ m₆ ≫ m₇) := by
      rw [htri]
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- The first stretch of the long side: a unit inserted at the right end moves past the cells on
the left of it. -/
theorem shuffleSide_front {x₀ x₁ x₂ x₃ x₄ x₅ z₁ z₂ : B}
    {l₁ : x₀ ⟶ x₁} {l₂₃ : x₁ ⟶ x₂} {l₄ : x₂ ⟶ x₃} {l₅ : x₃ ⟶ x₄} {q : x₄ ⟶ x₅} {m₇ : x₅ ⟶ x₄}
    {rr : x₁ ⟶ z₁} {r₄ : z₁ ⟶ x₂} {ta : x₃ ⟶ z₂} {tai : z₂ ⟶ x₃} {v : z₁ ⟶ z₂} {sq : z₂ ⟶ x₅}
    (E : 𝟙 x₄ ⟶ q ≫ m₇) (f : l₂₃ ⟶ rr ≫ r₄) (ins : 𝟙 x₃ ⟶ ta ≫ tai)
    (p : r₄ ≫ l₄ ≫ ta ⟶ v) (s : tai ≫ l₅ ≫ q ⟶ sq) :
    𝟙 (l₁ ≫ l₂₃ ≫ l₄ ≫ l₅) ⊗≫ (l₁ ≫ l₂₃ ≫ l₄ ≫ l₅) ◁ E ⊗≫
      l₁ ◁ f ▷ (l₄ ≫ l₅ ≫ q ≫ m₇) ⊗≫ (l₁ ≫ rr ≫ r₄ ≫ l₄) ◁ ins ▷ (l₅ ≫ q ≫ m₇) ⊗≫
      (l₁ ≫ rr) ◁ p ▷ (tai ≫ l₅ ≫ q ≫ m₇) ⊗≫ (l₁ ≫ rr ≫ v) ◁ s ▷ m₇ ⊗≫
      𝟙 (l₁ ≫ rr ≫ v ≫ sq ≫ m₇) =
    𝟙 (l₁ ≫ l₂₃ ≫ l₄ ≫ l₅) ⊗≫ l₁ ◁ f ▷ (l₄ ≫ l₅) ⊗≫
      (l₁ ≫ rr ≫ r₄ ≫ l₄) ◁ ins ▷ l₅ ⊗≫ (l₁ ≫ rr ≫ r₄ ≫ l₄ ≫ ta ≫ tai ≫ l₅) ◁ E ⊗≫
      (l₁ ≫ rr ≫ r₄ ≫ l₄ ≫ ta) ◁ s ▷ m₇ ⊗≫ (l₁ ≫ rr) ◁ p ▷ (sq ≫ m₇) ⊗≫
      𝟙 (l₁ ≫ rr ≫ v ≫ sq ≫ m₇) := by
  calc
    _ = 𝟙 (l₁ ≫ l₂₃ ≫ l₄ ≫ l₅) ⊗≫
        ((l₁ ≫ l₂₃ ≫ l₄ ≫ l₅) ◁ E ≫
          (𝟙 (l₁ ≫ l₂₃ ≫ l₄ ≫ l₅) ⊗≫ l₁ ◁ f ▷ (l₄ ≫ l₅) ⊗≫
            (l₁ ≫ rr ≫ r₄ ≫ l₄) ◁ ins ▷ l₅ ⊗≫
            𝟙 (l₁ ≫ rr ≫ r₄ ≫ l₄ ≫ ta ≫ tai ≫ l₅)) ▷ (q ≫ m₇)) ⊗≫
        (l₁ ≫ rr) ◁ (p ▷ (tai ≫ l₅ ≫ q) ≫ v ◁ s) ▷ m₇ ⊗≫
        𝟙 (l₁ ≫ rr ≫ v ≫ sq ≫ m₇) := by bicategory
    _ = _ := by
      rw [whisker_exchange, ← whisker_exchange p s]
      bicategory

/-- The middle stretch of the long side: a counit at the left end joins the cells that meet it,
and the unit next to it cancels. -/
theorem shuffleSide_middle {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ y₁ y₂ y₃ y₄ y₅ y₆ : B}
    {l₁ : x₀ ⟶ x₁} {r₁ : x₁ ⟶ x₂} {r₂ : x₂ ⟶ x₃} {r₃ : x₃ ⟶ x₄} {v₁ : x₄ ⟶ x₅} {v₂ : x₅ ⟶ x₆}
    {s₁ : x₆ ⟶ x₇} {u : x₃ ⟶ y₁} {k : y₁ ⟶ x₅} {s₁' : x₅ ⟶ y₂} {j : y₂ ⟶ x₇}
    {s₁'' : y₁ ⟶ y₃} {k' : y₃ ⟶ y₂} {a₁ : x₂ ⟶ y₄} {a₁i : y₄ ⟶ x₂} {p₂ : y₄ ⟶ y₅}
    {g : y₅ ⟶ y₁} {pb : y₅ ⟶ y₆} {g₁ : y₆ ⟶ y₃} {a₀ : x₁ ⟶ x₀} {p₁ : x₀ ⟶ y₄}
    (n₆ : v₂ ≫ s₁ ⟶ s₁' ≫ j) (n₇ : r₃ ≫ v₁ ⟶ u ≫ k) (n₈ : k ≫ s₁' ⟶ s₁'' ≫ k')
    (lm : r₂ ≫ u ⟶ a₁ ≫ p₂ ≫ g) (n₁₀ : g ≫ s₁'' ⟶ pb ≫ g₁) (n₁₁ : r₁ ≫ a₁ ⟶ a₀ ≫ p₁)
    (F : l₁ ≫ a₀ ⟶ 𝟙 x₀) (η₁ : 𝟙 x₂ ⟶ a₁ ≫ a₁i) (ε₁ : a₁i ≫ a₁ ⟶ 𝟙 y₄)
    (htri : η₁ ▷ a₁ ⊗≫ a₁ ◁ ε₁ = (λ_ a₁).hom ≫ (ρ_ a₁).inv) :
    𝟙 (l₁ ≫ r₁ ≫ r₂ ≫ r₃ ≫ v₁ ≫ v₂ ≫ s₁) ⊗≫ (l₁ ≫ r₁ ≫ r₂ ≫ r₃ ≫ v₁) ◁ n₆ ⊗≫
      (l₁ ≫ r₁ ≫ r₂) ◁ n₇ ▷ (s₁' ≫ j) ⊗≫ (l₁ ≫ r₁ ≫ r₂ ≫ u) ◁ n₈ ▷ j ⊗≫
      (l₁ ≫ r₁) ◁ lm ▷ (s₁'' ≫ k' ≫ j) ⊗≫ (l₁ ≫ r₁ ≫ a₁ ≫ p₂) ◁ n₁₀ ▷ (k' ≫ j) ⊗≫
      l₁ ◁ n₁₁ ▷ (p₂ ≫ pb ≫ g₁ ≫ k' ≫ j) ⊗≫ F ▷ (p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ k' ≫ j) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ k' ≫ j) =
    𝟙 (l₁ ≫ r₁ ≫ r₂ ≫ r₃ ≫ v₁ ≫ v₂ ≫ s₁) ⊗≫ (l₁ ≫ r₁) ◁ η₁ ▷ (r₂ ≫ r₃ ≫ v₁ ≫ v₂ ≫ s₁) ⊗≫
      l₁ ◁ n₁₁ ▷ (a₁i ≫ r₂ ≫ r₃ ≫ v₁ ≫ v₂ ≫ s₁) ⊗≫
      F ▷ (p₁ ≫ a₁i ≫ r₂ ≫ r₃ ≫ v₁ ≫ v₂ ≫ s₁) ⊗≫
      (p₁ ≫ a₁i ≫ r₂) ◁ n₇ ▷ (v₂ ≫ s₁) ⊗≫ (p₁ ≫ a₁i) ◁ lm ▷ (k ≫ v₂ ≫ s₁) ⊗≫
      p₁ ◁ ε₁ ▷ (p₂ ≫ g ≫ k ≫ v₂ ≫ s₁) ⊗≫ (p₁ ≫ p₂ ≫ g ≫ k) ◁ n₆ ⊗≫
      (p₁ ≫ p₂ ≫ g) ◁ n₈ ▷ j ⊗≫ (p₁ ≫ p₂) ◁ n₁₀ ▷ (k' ≫ j) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ k' ≫ j) := by
  trans 𝟙 (l₁ ≫ r₁ ≫ r₂ ≫ r₃ ≫ v₁ ≫ v₂ ≫ s₁) ⊗≫ (l₁ ≫ r₁ ≫ r₂) ◁ n₇ ▷ (v₂ ≫ s₁) ⊗≫
      (l₁ ≫ r₁) ◁ lm ▷ (k ≫ v₂ ≫ s₁) ⊗≫ l₁ ◁ n₁₁ ▷ (p₂ ≫ g ≫ k ≫ v₂ ≫ s₁) ⊗≫
      F ▷ (p₁ ≫ p₂ ≫ g ≫ k ≫ v₂ ≫ s₁) ⊗≫ (p₁ ≫ p₂ ≫ g ≫ k) ◁ n₆ ⊗≫
      (p₁ ≫ p₂ ≫ g) ◁ n₈ ▷ j ⊗≫ (p₁ ≫ p₂) ◁ n₁₀ ▷ (k' ≫ j) ⊗≫
      𝟙 (p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ k' ≫ j)
  · calc
      _ = 𝟙 (l₁ ≫ r₁ ≫ r₂ ≫ r₃ ≫ v₁ ≫ v₂ ≫ s₁) ⊗≫
          (l₁ ≫ r₁ ≫ r₂) ◁ ((r₃ ≫ v₁) ◁ n₆ ≫ n₇ ▷ (s₁' ≫ j)) ⊗≫
          (l₁ ≫ r₁ ≫ r₂ ≫ u) ◁ n₈ ▷ j ⊗≫
          (l₁ ≫ r₁) ◁ lm ▷ (s₁'' ≫ k' ≫ j) ⊗≫ (l₁ ≫ r₁ ≫ a₁ ≫ p₂) ◁ n₁₀ ▷ (k' ≫ j) ⊗≫
          l₁ ◁ n₁₁ ▷ (p₂ ≫ pb ≫ g₁ ≫ k' ≫ j) ⊗≫ F ▷ (p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ k' ≫ j) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ k' ≫ j) := by bicategory
      _ = 𝟙 (l₁ ≫ r₁ ≫ r₂ ≫ r₃ ≫ v₁ ≫ v₂ ≫ s₁) ⊗≫ (l₁ ≫ r₁ ≫ r₂) ◁ n₇ ▷ (v₂ ≫ s₁) ⊗≫
          (l₁ ≫ r₁) ◁ ((r₂ ≫ u) ◁ (k ◁ n₆ ⊗≫ n₈ ▷ j) ≫ lm ▷ ((s₁'' ≫ k') ≫ j)) ⊗≫
          (l₁ ≫ r₁ ≫ a₁ ≫ p₂) ◁ n₁₀ ▷ (k' ≫ j) ⊗≫
          l₁ ◁ n₁₁ ▷ (p₂ ≫ pb ≫ g₁ ≫ k' ≫ j) ⊗≫ F ▷ (p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ k' ≫ j) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ k' ≫ j) := by
        rw [whisker_exchange]
        bicategory
      _ = 𝟙 (l₁ ≫ r₁ ≫ r₂ ≫ r₃ ≫ v₁ ≫ v₂ ≫ s₁) ⊗≫ (l₁ ≫ r₁ ≫ r₂) ◁ n₇ ▷ (v₂ ≫ s₁) ⊗≫
          (l₁ ≫ r₁) ◁ lm ▷ (k ≫ v₂ ≫ s₁) ⊗≫
          ((l₁ ≫ r₁ ≫ a₁) ◁ ((p₂ ≫ g ≫ k) ◁ n₆ ⊗≫ (p₂ ≫ g) ◁ n₈ ▷ j ⊗≫
              p₂ ◁ n₁₀ ▷ (k' ≫ j) ⊗≫ 𝟙 (p₂ ≫ pb ≫ g₁ ≫ k' ≫ j)) ≫
            (l₁ ◁ n₁₁ ⊗≫ F ▷ p₁) ▷ (p₂ ≫ pb ≫ g₁ ≫ k' ≫ j)) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ k' ≫ j) := by
        rw [whisker_exchange]
        bicategory
      _ = _ := by
        rw [whisker_exchange]
        bicategory
  · symm
    calc
      _ = 𝟙 (l₁ ≫ r₁ ≫ r₂ ≫ r₃ ≫ v₁ ≫ v₂ ≫ s₁) ⊗≫
          ((l₁ ◁ r₁ ◁ η₁ ⊗≫ l₁ ◁ n₁₁ ▷ a₁i ⊗≫ F ▷ (p₁ ≫ a₁i) ⊗≫ 𝟙 (p₁ ≫ a₁i)) ▷
              (r₂ ≫ r₃ ≫ v₁) ≫
            (p₁ ≫ a₁i) ◁ (r₂ ◁ n₇ ⊗≫ lm ▷ k ⊗≫ 𝟙 (a₁ ≫ p₂ ≫ g ≫ k))) ▷ (v₂ ≫ s₁) ⊗≫
          p₁ ◁ ε₁ ▷ (p₂ ≫ g ≫ k ≫ v₂ ≫ s₁) ⊗≫ (p₁ ≫ p₂ ≫ g ≫ k) ◁ n₆ ⊗≫
          (p₁ ≫ p₂ ≫ g) ◁ n₈ ▷ j ⊗≫ (p₁ ≫ p₂) ◁ n₁₀ ▷ (k' ≫ j) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ k' ≫ j) := by bicategory
      _ = 𝟙 (l₁ ≫ r₁ ≫ r₂ ≫ r₃ ≫ v₁ ≫ v₂ ≫ s₁) ⊗≫ (l₁ ≫ r₁ ≫ r₂) ◁ n₇ ▷ (v₂ ≫ s₁) ⊗≫
          (l₁ ≫ r₁) ◁ lm ▷ (k ≫ v₂ ≫ s₁) ⊗≫
          (l₁ ≫ r₁) ◁ η₁ ▷ (a₁ ≫ p₂ ≫ g ≫ k ≫ v₂ ≫ s₁) ⊗≫
          ((l₁ ◁ n₁₁ ⊗≫ F ▷ p₁ ⊗≫ 𝟙 p₁) ▷ (a₁i ≫ a₁) ≫ p₁ ◁ ε₁) ▷
            (p₂ ≫ g ≫ k ≫ v₂ ≫ s₁) ⊗≫ (p₁ ≫ p₂ ≫ g ≫ k) ◁ n₆ ⊗≫
          (p₁ ≫ p₂ ≫ g) ◁ n₈ ▷ j ⊗≫ (p₁ ≫ p₂) ◁ n₁₀ ▷ (k' ≫ j) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ k' ≫ j) := by
        rw [← whisker_exchange]
        bicategory
      _ = 𝟙 (l₁ ≫ r₁ ≫ r₂ ≫ r₃ ≫ v₁ ≫ v₂ ≫ s₁) ⊗≫ (l₁ ≫ r₁ ≫ r₂) ◁ n₇ ▷ (v₂ ≫ s₁) ⊗≫
          (l₁ ≫ r₁) ◁ lm ▷ (k ≫ v₂ ≫ s₁) ⊗≫
          (l₁ ≫ r₁) ◁ (η₁ ▷ a₁ ⊗≫ a₁ ◁ ε₁) ▷ (p₂ ≫ g ≫ k ≫ v₂ ≫ s₁) ⊗≫
          (l₁ ◁ n₁₁ ⊗≫ F ▷ p₁ ⊗≫ 𝟙 p₁) ▷ (p₂ ≫ g ≫ k ≫ v₂ ≫ s₁) ⊗≫
          (p₁ ≫ p₂ ≫ g ≫ k) ◁ n₆ ⊗≫
          (p₁ ≫ p₂ ≫ g) ◁ n₈ ▷ j ⊗≫ (p₁ ≫ p₂) ◁ n₁₀ ▷ (k' ≫ j) ⊗≫
          𝟙 (p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ k' ≫ j) := by
        rw [← whisker_exchange]
        bicategory
      _ = _ := by
        rw [htri]
        bicategory

/-- A cell on the left commutes with the pasting to the right of it. -/
theorem shuffleSide_prefix {x y : B} {z : B} {l : x ⟶ y} {f g : y ⟶ z} {m : x ⟶ y}
    (F : l ⟶ m) (Z : f ⟶ g) : l ◁ Z ≫ F ▷ g = F ▷ f ≫ m ◁ Z :=
  whisker_exchange F Z

/-- The last stretch of the long side: the cells over the third and fourth object meet the
pentagonator on inverses and its cancelling unit. -/
theorem shuffleSide_back {x₀ x₁ x₂ x₃ x₄ x₅ x₆ z₁ z₂ z₃ z₄ z₅ z₆ : B}
    {pp : x₀ ⟶ x₁} {g₁ : x₁ ⟶ x₂} {k : x₂ ⟶ x₃} {j : x₃ ⟶ x₄} {q₁ : x₄ ⟶ x₅} {q₂ : x₅ ⟶ x₆}
    {ji : x₃ ⟶ z₁} {w₄ : z₁ ⟶ z₂} {n : z₂ ⟶ x₅} {tq : x₅ ⟶ x₄} {w₅ : z₂ ⟶ z₃} {n' : z₃ ⟶ x₆}
    {gi : x₂ ⟶ z₄} {ga : z₄ ⟶ x₂} {k' : z₄ ⟶ z₁} {ja : z₁ ⟶ x₃} {tci : x₁ ⟶ z₅}
    {m₃ : z₅ ⟶ z₆} {w₁ : z₆ ⟶ z₄} {m₄₅ : z₆ ⟶ z₃} {m₁₂ : x₀ ⟶ z₅} {tc : z₅ ⟶ x₁}
    (h₁₈ : pp ⟶ m₁₂ ≫ tc) (sp : j ⟶ ji ≫ w₄ ≫ n ≫ tq) (qinv : tq ≫ q₁ ⟶ 𝟙 x₅)
    (n₁₃ : n ≫ q₂ ⟶ w₅ ≫ n') (ins : 𝟙 x₂ ⟶ gi ≫ ga) (nat : ga ≫ k ⟶ k' ≫ ja)
    (e : ja ≫ ji ⟶ 𝟙 z₁) (cj : g₁ ≫ gi ⟶ tci ≫ m₃ ≫ w₁) (t : tc ≫ tci ⟶ 𝟙 z₅)
    (h : w₁ ≫ k' ≫ w₄ ≫ w₅ ⟶ m₄₅) :
    𝟙 (pp ≫ g₁ ≫ k ≫ j ≫ q₁ ≫ q₂) ⊗≫ (pp ≫ g₁ ≫ k) ◁ sp ▷ (q₁ ≫ q₂) ⊗≫
      (pp ≫ g₁ ≫ k ≫ ji ≫ w₄ ≫ n) ◁ qinv ▷ q₂ ⊗≫ (pp ≫ g₁ ≫ k ≫ ji ≫ w₄) ◁ n₁₃ ⊗≫
      (pp ≫ g₁) ◁ ins ▷ (k ≫ ji ≫ w₄ ≫ w₅ ≫ n') ⊗≫
      (pp ≫ g₁ ≫ gi) ◁ nat ▷ (ji ≫ w₄ ≫ w₅ ≫ n') ⊗≫
      (pp ≫ g₁ ≫ gi ≫ k') ◁ e ▷ (w₄ ≫ w₅ ≫ n') ⊗≫ pp ◁ cj ▷ (k' ≫ w₄ ≫ w₅ ≫ n') ⊗≫
      (pp ≫ tci ≫ m₃) ◁ h ▷ n' ⊗≫ h₁₈ ▷ (tci ≫ m₃ ≫ m₄₅ ≫ n') ⊗≫
      m₁₂ ◁ t ▷ (m₃ ≫ m₄₅ ≫ n') ⊗≫ 𝟙 (m₁₂ ≫ m₃ ≫ m₄₅ ≫ n') =
    𝟙 (pp ≫ g₁ ≫ k ≫ j ≫ q₁ ≫ q₂) ⊗≫ h₁₈ ▷ (g₁ ≫ k ≫ j ≫ q₁ ≫ q₂) ⊗≫
      (m₁₂ ≫ tc ≫ g₁) ◁ ins ▷ (k ≫ j ≫ q₁ ≫ q₂) ⊗≫
      (m₁₂ ≫ tc) ◁ cj ▷ (ga ≫ k ≫ j ≫ q₁ ≫ q₂) ⊗≫
      m₁₂ ◁ t ▷ (m₃ ≫ w₁ ≫ ga ≫ k ≫ j ≫ q₁ ≫ q₂) ⊗≫
      (m₁₂ ≫ m₃ ≫ w₁) ◁ nat ▷ (j ≫ q₁ ≫ q₂) ⊗≫
      (m₁₂ ≫ m₃ ≫ w₁ ≫ k' ≫ ja) ◁ sp ▷ (q₁ ≫ q₂) ⊗≫
      (m₁₂ ≫ m₃ ≫ w₁ ≫ k') ◁ e ▷ (w₄ ≫ n ≫ tq ≫ q₁ ≫ q₂) ⊗≫
      (m₁₂ ≫ m₃ ≫ w₁ ≫ k' ≫ w₄ ≫ n) ◁ qinv ▷ q₂ ⊗≫
      (m₁₂ ≫ m₃ ≫ w₁ ≫ k' ≫ w₄) ◁ n₁₃ ⊗≫ (m₁₂ ≫ m₃) ◁ h ▷ n' ⊗≫
      𝟙 (m₁₂ ≫ m₃ ≫ m₄₅ ≫ n') := by
  calc
    _ = 𝟙 (pp ≫ g₁ ≫ k ≫ j ≫ q₁ ≫ q₂) ⊗≫
        (pp ◁ (𝟙 (g₁ ≫ k ≫ j ≫ q₁ ≫ q₂) ⊗≫ (g₁ ≫ k) ◁ sp ▷ (q₁ ≫ q₂) ⊗≫
            (g₁ ≫ k ≫ ji ≫ w₄ ≫ n) ◁ qinv ▷ q₂ ⊗≫ (g₁ ≫ k ≫ ji ≫ w₄) ◁ n₁₃ ⊗≫
            g₁ ◁ ins ▷ (k ≫ ji ≫ w₄ ≫ w₅ ≫ n') ⊗≫
            (g₁ ≫ gi) ◁ nat ▷ (ji ≫ w₄ ≫ w₅ ≫ n') ⊗≫
            (g₁ ≫ gi ≫ k') ◁ e ▷ (w₄ ≫ w₅ ≫ n') ⊗≫ cj ▷ (k' ≫ w₄ ≫ w₅ ≫ n') ⊗≫
            (tci ≫ m₃) ◁ h ▷ n' ⊗≫ 𝟙 (tci ≫ m₃ ≫ m₄₅ ≫ n')) ≫
          h₁₈ ▷ (tci ≫ m₃ ≫ m₄₅ ≫ n')) ⊗≫
        m₁₂ ◁ t ▷ (m₃ ≫ m₄₅ ≫ n') ⊗≫ 𝟙 (m₁₂ ≫ m₃ ≫ m₄₅ ≫ n') := by bicategory
    _ = 𝟙 (pp ≫ g₁ ≫ k ≫ j ≫ q₁ ≫ q₂) ⊗≫ h₁₈ ▷ (g₁ ≫ k ≫ j ≫ q₁ ≫ q₂) ⊗≫
        (m₁₂ ≫ tc ≫ g₁ ≫ k) ◁ sp ▷ (q₁ ≫ q₂) ⊗≫
        (m₁₂ ≫ tc ≫ g₁ ≫ k ≫ ji ≫ w₄ ≫ n) ◁ qinv ▷ q₂ ⊗≫
        (m₁₂ ≫ tc ≫ g₁ ≫ k ≫ ji ≫ w₄) ◁ n₁₃ ⊗≫
        (m₁₂ ≫ tc ≫ g₁) ◁ ins ▷ (k ≫ ji ≫ w₄ ≫ w₅ ≫ n') ⊗≫
        m₁₂ ◁ ((tc ≫ g₁ ≫ gi) ◁ (nat ▷ ji ⊗≫ k' ◁ e ⊗≫ 𝟙 k') ≫
          (tc ◁ cj ⊗≫ t ▷ (m₃ ≫ w₁) ⊗≫ 𝟙 (m₃ ≫ w₁)) ▷ k') ▷ (w₄ ≫ w₅ ≫ n') ⊗≫
        (m₁₂ ≫ m₃) ◁ h ▷ n' ⊗≫ 𝟙 (m₁₂ ≫ m₃ ≫ m₄₅ ≫ n') := by
      rw [whisker_exchange]
      calc
        _ = 𝟙 (pp ≫ g₁ ≫ k ≫ j ≫ q₁ ≫ q₂) ⊗≫ h₁₈ ▷ (g₁ ≫ k ≫ j ≫ q₁ ≫ q₂) ⊗≫
            (m₁₂ ≫ tc ≫ g₁ ≫ k) ◁ sp ▷ (q₁ ≫ q₂) ⊗≫
            (m₁₂ ≫ tc ≫ g₁ ≫ k ≫ ji ≫ w₄ ≫ n) ◁ qinv ▷ q₂ ⊗≫
            (m₁₂ ≫ tc ≫ g₁ ≫ k ≫ ji ≫ w₄) ◁ n₁₃ ⊗≫
            (m₁₂ ≫ tc ≫ g₁) ◁ ins ▷ (k ≫ ji ≫ w₄ ≫ w₅ ≫ n') ⊗≫
            m₁₂ ◁ ((tc ≫ g₁ ≫ gi) ◁ (nat ▷ ji ⊗≫ k' ◁ e ⊗≫ 𝟙 k')) ▷ (w₄ ≫ w₅ ≫ n') ⊗≫
            (m₁₂ ≫ tc) ◁ cj ▷ (k' ≫ w₄ ≫ w₅ ≫ n') ⊗≫
            m₁₂ ◁ ((tc ≫ tci) ◁ (m₃ ◁ h ▷ n') ≫ t ▷ (m₃ ≫ m₄₅ ≫ n')) ⊗≫
            𝟙 (m₁₂ ≫ m₃ ≫ m₄₅ ≫ n') := by bicategory
        _ = _ := by
          rw [whisker_exchange t]
          bicategory
    _ = 𝟙 (pp ≫ g₁ ≫ k ≫ j ≫ q₁ ≫ q₂) ⊗≫ h₁₈ ▷ (g₁ ≫ k ≫ j ≫ q₁ ≫ q₂) ⊗≫
        m₁₂ ◁ ((tc ≫ g₁) ◁ (k ◁ sp ▷ (q₁ ≫ q₂) ⊗≫ (k ≫ ji ≫ w₄ ≫ n) ◁ qinv ▷ q₂ ⊗≫
              (k ≫ ji ≫ w₄) ◁ n₁₃ ⊗≫ 𝟙 (k ≫ ji ≫ w₄ ≫ w₅ ≫ n')) ≫
          (𝟙 (tc ≫ g₁) ⊗≫ (tc ≫ g₁) ◁ ins ⊗≫ tc ◁ cj ▷ ga ⊗≫ t ▷ (m₃ ≫ w₁ ≫ ga) ⊗≫
              𝟙 (m₃ ≫ w₁ ≫ ga)) ▷ (k ≫ ji ≫ w₄ ≫ w₅ ≫ n')) ⊗≫
        (m₁₂ ≫ m₃ ≫ w₁) ◁ nat ▷ (ji ≫ w₄ ≫ w₅ ≫ n') ⊗≫
        (m₁₂ ≫ m₃ ≫ w₁ ≫ k') ◁ e ▷ (w₄ ≫ w₅ ≫ n') ⊗≫
        (m₁₂ ≫ m₃) ◁ h ▷ n' ⊗≫ 𝟙 (m₁₂ ≫ m₃ ≫ m₄₅ ≫ n') := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 (pp ≫ g₁ ≫ k ≫ j ≫ q₁ ≫ q₂) ⊗≫ h₁₈ ▷ (g₁ ≫ k ≫ j ≫ q₁ ≫ q₂) ⊗≫
        (m₁₂ ≫ tc ≫ g₁) ◁ ins ▷ (k ≫ j ≫ q₁ ≫ q₂) ⊗≫
        (m₁₂ ≫ tc) ◁ cj ▷ (ga ≫ k ≫ j ≫ q₁ ≫ q₂) ⊗≫
        m₁₂ ◁ t ▷ (m₃ ≫ w₁ ≫ ga ≫ k ≫ j ≫ q₁ ≫ q₂) ⊗≫
        (m₁₂ ≫ m₃ ≫ w₁) ◁ ((ga ≫ k) ◁ (sp ▷ (q₁ ≫ q₂) ⊗≫ (ji ≫ w₄ ≫ n) ◁ qinv ▷ q₂ ⊗≫
              (ji ≫ w₄) ◁ n₁₃ ⊗≫ 𝟙 (ji ≫ w₄ ≫ w₅ ≫ n')) ≫
          nat ▷ (ji ≫ w₄ ≫ w₅ ≫ n')) ⊗≫
        (m₁₂ ≫ m₃ ≫ w₁ ≫ k') ◁ e ▷ (w₄ ≫ w₅ ≫ n') ⊗≫
        (m₁₂ ≫ m₃) ◁ h ▷ n' ⊗≫ 𝟙 (m₁₂ ≫ m₃ ≫ m₄₅ ≫ n') := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 (pp ≫ g₁ ≫ k ≫ j ≫ q₁ ≫ q₂) ⊗≫ h₁₈ ▷ (g₁ ≫ k ≫ j ≫ q₁ ≫ q₂) ⊗≫
        (m₁₂ ≫ tc ≫ g₁) ◁ ins ▷ (k ≫ j ≫ q₁ ≫ q₂) ⊗≫
        (m₁₂ ≫ tc) ◁ cj ▷ (ga ≫ k ≫ j ≫ q₁ ≫ q₂) ⊗≫
        m₁₂ ◁ t ▷ (m₃ ≫ w₁ ≫ ga ≫ k ≫ j ≫ q₁ ≫ q₂) ⊗≫
        (m₁₂ ≫ m₃ ≫ w₁) ◁ nat ▷ (j ≫ q₁ ≫ q₂) ⊗≫
        (m₁₂ ≫ m₃ ≫ w₁ ≫ k' ≫ ja) ◁ sp ▷ (q₁ ≫ q₂) ⊗≫
        (m₁₂ ≫ m₃ ≫ w₁ ≫ k') ◁ ((ja ≫ ji) ◁ (w₄ ◁ n ◁ qinv ▷ q₂ ⊗≫ w₄ ◁ n₁₃ ⊗≫
              𝟙 (w₄ ≫ w₅ ≫ n')) ≫ e ▷ (w₄ ≫ w₅ ≫ n')) ⊗≫
        (m₁₂ ≫ m₃) ◁ h ▷ n' ⊗≫ 𝟙 (m₁₂ ≫ m₃ ≫ m₄₅ ≫ n') := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- The long side: the front, middle and back stretch put together, with the counit at the left
end moved from the end of the pasting to the middle stretch. -/
theorem shuffleSide_long
    {x₀ x₁ x₂ x₃ x₄ x₅ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉ y₁₀ y₁₁ y₁₂ y₁₃ z₁ z₂ z₃ z₄ z₅ z₆ : B}
    {l₁ : x₀ ⟶ x₁} {l₂₃ : x₁ ⟶ x₂} {l₄ : x₂ ⟶ x₃} {l₅ : x₃ ⟶ x₄} {q : x₄ ⟶ x₅} {m₇ : x₅ ⟶ x₄}
    {r₁ : x₁ ⟶ y₁} {r₂ : y₁ ⟶ y₂} {r₃ : y₂ ⟶ y₃} {r₄ : y₃ ⟶ x₂} {ta : x₃ ⟶ y₅} {tai : y₅ ⟶ x₃}
    {v₁ : y₃ ⟶ y₄} {v₂ : y₄ ⟶ y₅} {s₁ : y₅ ⟶ y₆} {s₂ : y₆ ⟶ y₇} {s₃ : y₇ ⟶ x₅}
    {u : y₂ ⟶ y₁₀} {k : y₁₀ ⟶ y₄} {s₁' : y₄ ⟶ y₁₁} {j : y₁₁ ⟶ y₆}
    {s₁'' : y₁₀ ⟶ y₁₂} {k' : y₁₂ ⟶ y₁₁} {a₁ : y₁ ⟶ y₈} {a₁i : y₈ ⟶ y₁} {p₂ : y₈ ⟶ y₉}
    {g : y₉ ⟶ y₁₀} {pb : y₉ ⟶ y₁₃} {g₁ : y₁₃ ⟶ y₁₂} {a₀ : x₁ ⟶ x₀} {p₁ : x₀ ⟶ y₈}
    {ji : y₁₁ ⟶ z₁} {w₄ : z₁ ⟶ z₂} {n : z₂ ⟶ y₇} {tq : y₇ ⟶ y₆} {w₅ : z₂ ⟶ z₃} {n' : z₃ ⟶ x₅}
    {gi : y₁₂ ⟶ z₄} {ga : z₄ ⟶ y₁₂} {k'' : z₄ ⟶ z₁} {ja : z₁ ⟶ y₁₁} {tci : y₁₃ ⟶ z₅}
    {m₃ : z₅ ⟶ z₆} {w₁ : z₆ ⟶ z₄} {m₄₅ : z₆ ⟶ z₃} {m₁₂ : x₀ ⟶ z₅} {tc : z₅ ⟶ y₁₃}
    (E : 𝟙 x₄ ⟶ q ≫ m₇) (f : l₂₃ ⟶ (r₁ ≫ r₂ ≫ r₃) ≫ r₄) (ins : 𝟙 x₃ ⟶ ta ≫ tai)
    (p : r₄ ≫ l₄ ≫ ta ⟶ v₁ ≫ v₂) (s : tai ≫ l₅ ≫ q ⟶ s₁ ≫ s₂ ≫ s₃)
    (n₆ : v₂ ≫ s₁ ⟶ s₁' ≫ j) (n₇ : r₃ ≫ v₁ ⟶ u ≫ k) (n₈ : k ≫ s₁' ⟶ s₁'' ≫ k')
    (lm : r₂ ≫ u ⟶ a₁ ≫ p₂ ≫ g) (n₁₀ : g ≫ s₁'' ⟶ pb ≫ g₁) (n₁₁ : r₁ ≫ a₁ ⟶ a₀ ≫ p₁)
    (F : l₁ ≫ a₀ ⟶ 𝟙 x₀) (η₁ : 𝟙 y₁ ⟶ a₁ ≫ a₁i) (ε₁ : a₁i ≫ a₁ ⟶ 𝟙 y₈)
    (htri : η₁ ▷ a₁ ⊗≫ a₁ ◁ ε₁ = (λ_ a₁).hom ≫ (ρ_ a₁).inv)
    (h₁₈ : p₁ ≫ p₂ ≫ pb ⟶ m₁₂ ≫ tc) (sp : j ⟶ ji ≫ w₄ ≫ n ≫ tq) (qinv : tq ≫ s₂ ⟶ 𝟙 y₇)
    (n₁₃ : n ≫ s₃ ⟶ w₅ ≫ n') (ins' : 𝟙 y₁₂ ⟶ gi ≫ ga) (nat : ga ≫ k' ⟶ k'' ≫ ja)
    (e : ja ≫ ji ⟶ 𝟙 z₁) (cj : g₁ ≫ gi ⟶ tci ≫ m₃ ≫ w₁) (t : tc ≫ tci ⟶ 𝟙 z₅)
    (h : w₁ ≫ k'' ≫ w₄ ≫ w₅ ⟶ m₄₅) :
    𝟙 (l₁ ≫ l₂₃ ≫ l₄ ≫ l₅) ⊗≫ (l₁ ≫ l₂₃ ≫ l₄ ≫ l₅) ◁ E ⊗≫
      l₁ ◁ f ▷ (l₄ ≫ l₅ ≫ q ≫ m₇) ⊗≫
      (l₁ ≫ r₁ ≫ r₂ ≫ r₃ ≫ r₄ ≫ l₄) ◁ ins ▷ (l₅ ≫ q ≫ m₇) ⊗≫
      (l₁ ≫ r₁ ≫ r₂ ≫ r₃) ◁ p ▷ (tai ≫ l₅ ≫ q ≫ m₇) ⊗≫
      (l₁ ≫ r₁ ≫ r₂ ≫ r₃ ≫ v₁ ≫ v₂) ◁ s ▷ m₇ ⊗≫
      (l₁ ≫ r₁ ≫ r₂ ≫ r₃ ≫ v₁) ◁ n₆ ▷ (s₂ ≫ s₃ ≫ m₇) ⊗≫
      (l₁ ≫ r₁ ≫ r₂) ◁ n₇ ▷ (s₁' ≫ j ≫ s₂ ≫ s₃ ≫ m₇) ⊗≫
      (l₁ ≫ r₁ ≫ r₂ ≫ u) ◁ n₈ ▷ (j ≫ s₂ ≫ s₃ ≫ m₇) ⊗≫
      (l₁ ≫ r₁) ◁ lm ▷ (s₁'' ≫ k' ≫ j ≫ s₂ ≫ s₃ ≫ m₇) ⊗≫
      (l₁ ≫ r₁ ≫ a₁ ≫ p₂) ◁ n₁₀ ▷ (k' ≫ j ≫ s₂ ≫ s₃ ≫ m₇) ⊗≫
      l₁ ◁ n₁₁ ▷ (p₂ ≫ pb ≫ g₁ ≫ k' ≫ j ≫ s₂ ≫ s₃ ≫ m₇) ⊗≫
      (l₁ ≫ a₀ ≫ p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ k') ◁ sp ▷ (s₂ ≫ s₃ ≫ m₇) ⊗≫
      (l₁ ≫ a₀ ≫ p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ k' ≫ ji ≫ w₄ ≫ n) ◁ qinv ▷ (s₃ ≫ m₇) ⊗≫
      (l₁ ≫ a₀ ≫ p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ k' ≫ ji ≫ w₄) ◁ n₁₃ ▷ m₇ ⊗≫
      (l₁ ≫ a₀ ≫ p₁ ≫ p₂ ≫ pb ≫ g₁) ◁ ins' ▷ (k' ≫ ji ≫ w₄ ≫ w₅ ≫ n' ≫ m₇) ⊗≫
      (l₁ ≫ a₀ ≫ p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ gi) ◁ nat ▷ (ji ≫ w₄ ≫ w₅ ≫ n' ≫ m₇) ⊗≫
      (l₁ ≫ a₀ ≫ p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ gi ≫ k'') ◁ e ▷ (w₄ ≫ w₅ ≫ n' ≫ m₇) ⊗≫
      (l₁ ≫ a₀ ≫ p₁ ≫ p₂ ≫ pb) ◁ cj ▷ (k'' ≫ w₄ ≫ w₅ ≫ n' ≫ m₇) ⊗≫
      (l₁ ≫ a₀ ≫ p₁ ≫ p₂ ≫ pb ≫ tci ≫ m₃) ◁ h ▷ (n' ≫ m₇) ⊗≫
      (l₁ ≫ a₀) ◁ h₁₈ ▷ (tci ≫ m₃ ≫ m₄₅ ≫ n' ≫ m₇) ⊗≫
      (l₁ ≫ a₀ ≫ m₁₂) ◁ t ▷ (m₃ ≫ m₄₅ ≫ n' ≫ m₇) ⊗≫
      F ▷ (m₁₂ ≫ m₃ ≫ m₄₅ ≫ n' ≫ m₇) ⊗≫ 𝟙 (m₁₂ ≫ m₃ ≫ m₄₅ ≫ n' ≫ m₇) =
    𝟙 (l₁ ≫ l₂₃ ≫ l₄ ≫ l₅) ⊗≫ l₁ ◁ f ▷ (l₄ ≫ l₅) ⊗≫
      (l₁ ≫ r₁ ≫ r₂ ≫ r₃ ≫ r₄ ≫ l₄) ◁ ins ▷ l₅ ⊗≫
      (l₁ ≫ r₁ ≫ r₂ ≫ r₃ ≫ r₄ ≫ l₄ ≫ ta ≫ tai ≫ l₅) ◁ E ⊗≫
      (l₁ ≫ r₁ ≫ r₂ ≫ r₃ ≫ r₄ ≫ l₄ ≫ ta) ◁ s ▷ m₇ ⊗≫
      (l₁ ≫ r₁ ≫ r₂ ≫ r₃) ◁ p ▷ (s₁ ≫ s₂ ≫ s₃ ≫ m₇) ⊗≫
      (l₁ ≫ r₁) ◁ η₁ ▷ (r₂ ≫ r₃ ≫ v₁ ≫ v₂ ≫ s₁ ≫ s₂ ≫ s₃ ≫ m₇) ⊗≫
      l₁ ◁ n₁₁ ▷ (a₁i ≫ r₂ ≫ r₃ ≫ v₁ ≫ v₂ ≫ s₁ ≫ s₂ ≫ s₃ ≫ m₇) ⊗≫
      F ▷ (p₁ ≫ a₁i ≫ r₂ ≫ r₃ ≫ v₁ ≫ v₂ ≫ s₁ ≫ s₂ ≫ s₃ ≫ m₇) ⊗≫
      (p₁ ≫ a₁i ≫ r₂) ◁ n₇ ▷ (v₂ ≫ s₁ ≫ s₂ ≫ s₃ ≫ m₇) ⊗≫
      (p₁ ≫ a₁i) ◁ lm ▷ (k ≫ v₂ ≫ s₁ ≫ s₂ ≫ s₃ ≫ m₇) ⊗≫
      p₁ ◁ ε₁ ▷ (p₂ ≫ g ≫ k ≫ v₂ ≫ s₁ ≫ s₂ ≫ s₃ ≫ m₇) ⊗≫
      (p₁ ≫ p₂ ≫ g ≫ k) ◁ n₆ ▷ (s₂ ≫ s₃ ≫ m₇) ⊗≫
      (p₁ ≫ p₂ ≫ g) ◁ n₈ ▷ (j ≫ s₂ ≫ s₃ ≫ m₇) ⊗≫
      (p₁ ≫ p₂) ◁ n₁₀ ▷ (k' ≫ j ≫ s₂ ≫ s₃ ≫ m₇) ⊗≫
      h₁₈ ▷ (g₁ ≫ k' ≫ j ≫ s₂ ≫ s₃ ≫ m₇) ⊗≫
      (m₁₂ ≫ tc ≫ g₁) ◁ ins' ▷ (k' ≫ j ≫ s₂ ≫ s₃ ≫ m₇) ⊗≫
      (m₁₂ ≫ tc) ◁ cj ▷ (ga ≫ k' ≫ j ≫ s₂ ≫ s₃ ≫ m₇) ⊗≫
      m₁₂ ◁ t ▷ (m₃ ≫ w₁ ≫ ga ≫ k' ≫ j ≫ s₂ ≫ s₃ ≫ m₇) ⊗≫
      (m₁₂ ≫ m₃ ≫ w₁) ◁ nat ▷ (j ≫ s₂ ≫ s₃ ≫ m₇) ⊗≫
      (m₁₂ ≫ m₃ ≫ w₁ ≫ k'' ≫ ja) ◁ sp ▷ (s₂ ≫ s₃ ≫ m₇) ⊗≫
      (m₁₂ ≫ m₃ ≫ w₁ ≫ k'') ◁ e ▷ (w₄ ≫ n ≫ tq ≫ s₂ ≫ s₃ ≫ m₇) ⊗≫
      (m₁₂ ≫ m₃ ≫ w₁ ≫ k'' ≫ w₄ ≫ n) ◁ qinv ▷ (s₃ ≫ m₇) ⊗≫
      (m₁₂ ≫ m₃ ≫ w₁ ≫ k'' ≫ w₄) ◁ n₁₃ ▷ m₇ ⊗≫ (m₁₂ ≫ m₃) ◁ h ▷ (n' ≫ m₇) ⊗≫
      𝟙 (m₁₂ ≫ m₃ ≫ m₄₅ ≫ n' ≫ m₇) := by
  have H₁ := shuffleSide_front (l₁ := l₁) E f ins p s
  have H₂ := shuffleSide_middle (l₁ := l₁) n₆ n₇ n₈ lm n₁₀ n₁₁ F η₁ ε₁ htri
  have H₃ := shuffleSide_back h₁₈ sp qinv n₁₃ ins' nat e cj t h
  let G := fun X Y Z => 𝟙 (l₁ ≫ l₂₃ ≫ l₄ ≫ l₅) ⊗≫
    (show l₁ ≫ l₂₃ ≫ l₄ ≫ l₅ ⟶ l₁ ≫ (r₁ ≫ r₂ ≫ r₃) ≫ (v₁ ≫ v₂) ≫ (s₁ ≫ s₂ ≫ s₃) ≫ m₇
      from X) ⊗≫
    (show l₁ ≫ r₁ ≫ r₂ ≫ r₃ ≫ v₁ ≫ v₂ ≫ s₁ ⟶ p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ k' ≫ j from Y) ▷
      (s₂ ≫ s₃ ≫ m₇) ⊗≫
    (show (p₁ ≫ p₂ ≫ pb) ≫ g₁ ≫ k' ≫ j ≫ s₂ ≫ s₃ ⟶ m₁₂ ≫ m₃ ≫ m₄₅ ≫ n' from Z) ▷ m₇ ⊗≫
    𝟙 (m₁₂ ≫ m₃ ≫ m₄₅ ≫ n' ≫ m₇)
  refine Eq.trans ?_ (Eq.trans (congr (congr (congrArg G H₁) H₂) H₃) ?_)
  · calc
      _ = 𝟙 (l₁ ≫ l₂₃ ≫ l₄ ≫ l₅) ⊗≫
          (𝟙 (l₁ ≫ l₂₃ ≫ l₄ ≫ l₅) ⊗≫ (l₁ ≫ l₂₃ ≫ l₄ ≫ l₅) ◁ E ⊗≫
            l₁ ◁ f ▷ (l₄ ≫ l₅ ≫ q ≫ m₇) ⊗≫
            (l₁ ≫ (r₁ ≫ r₂ ≫ r₃) ≫ r₄ ≫ l₄) ◁ ins ▷ (l₅ ≫ q ≫ m₇) ⊗≫
            (l₁ ≫ r₁ ≫ r₂ ≫ r₃) ◁ p ▷ (tai ≫ l₅ ≫ q ≫ m₇) ⊗≫
            (l₁ ≫ r₁ ≫ r₂ ≫ r₃ ≫ v₁ ≫ v₂) ◁ s ▷ m₇ ⊗≫
            (𝟙 (l₁ ≫ r₁ ≫ r₂ ≫ r₃ ≫ v₁ ≫ v₂ ≫ s₁) ⊗≫ (l₁ ≫ r₁ ≫ r₂ ≫ r₃ ≫ v₁) ◁ n₆ ⊗≫
              (l₁ ≫ r₁ ≫ r₂) ◁ n₇ ▷ (s₁' ≫ j) ⊗≫ (l₁ ≫ r₁ ≫ r₂ ≫ u) ◁ n₈ ▷ j ⊗≫
              (l₁ ≫ r₁) ◁ lm ▷ (s₁'' ≫ k' ≫ j) ⊗≫
              (l₁ ≫ r₁ ≫ a₁ ≫ p₂) ◁ n₁₀ ▷ (k' ≫ j) ⊗≫
              l₁ ◁ n₁₁ ▷ (p₂ ≫ pb ≫ g₁ ≫ k' ≫ j) ⊗≫
              𝟙 ((l₁ ≫ a₀) ≫ p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ k' ≫ j)) ▷ (s₂ ≫ s₃ ≫ m₇)) ⊗≫
          ((l₁ ≫ a₀) ◁ ((𝟙 ((p₁ ≫ p₂ ≫ pb) ≫ g₁ ≫ k' ≫ j ≫ s₂ ≫ s₃) ⊗≫
              (p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ k') ◁ sp ▷ (s₂ ≫ s₃) ⊗≫
              (p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ k' ≫ ji ≫ w₄ ≫ n) ◁ qinv ▷ s₃ ⊗≫
              (p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ k' ≫ ji ≫ w₄) ◁ n₁₃ ⊗≫
              (p₁ ≫ p₂ ≫ pb ≫ g₁) ◁ ins' ▷ (k' ≫ ji ≫ w₄ ≫ w₅ ≫ n') ⊗≫
              (p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ gi) ◁ nat ▷ (ji ≫ w₄ ≫ w₅ ≫ n') ⊗≫
              (p₁ ≫ p₂ ≫ pb ≫ g₁ ≫ gi ≫ k'') ◁ e ▷ (w₄ ≫ w₅ ≫ n') ⊗≫
              (p₁ ≫ p₂ ≫ pb) ◁ cj ▷ (k'' ≫ w₄ ≫ w₅ ≫ n') ⊗≫
              (p₁ ≫ p₂ ≫ pb ≫ tci ≫ m₃) ◁ h ▷ n' ⊗≫ h₁₈ ▷ (tci ≫ m₃ ≫ m₄₅ ≫ n') ⊗≫
              m₁₂ ◁ t ▷ (m₃ ≫ m₄₅ ≫ n') ⊗≫ 𝟙 (m₁₂ ≫ m₃ ≫ m₄₅ ≫ n')) ▷ m₇) ≫
            F ▷ ((m₁₂ ≫ m₃ ≫ m₄₅ ≫ n') ≫ m₇)) ⊗≫
          𝟙 (m₁₂ ≫ m₃ ≫ m₄₅ ≫ n' ≫ m₇) := by bicategory
      _ = _ := by
        rw [shuffleSide_prefix]
        simp only [G]
        bicategory
  · simp only [G]
    bicategory

/-- The pentagonator with three edges inverted, read backwards, is the conjugate on all the
inverse edges with two of them turned around again. -/
theorem mixed_inv_eq {a b c d e : B} {f₁ : a ⟶ b} {f₁' : b ⟶ a} {f₂ : b ⟶ c} {f₂' : c ⟶ b}
    {f₃ : c ⟶ d} {f₃' : d ⟶ c} {g₁ : a ⟶ e} {g₁' : e ⟶ a} {g₂ : e ⟶ d} {g₂' : d ⟶ e}
    (η₃ : 𝟙 c ≅ f₃ ≫ f₃') (ε₁ : f₁' ≫ f₁ ≅ 𝟙 b) (ε₂ : f₂' ≫ f₂ ≅ 𝟙 c) (ε₃ : f₃' ≫ f₃ ≅ 𝟙 d)
    (ηg₁ : 𝟙 a ≅ g₁ ≫ g₁') (εg₁ : g₁' ≫ g₁ ≅ 𝟙 e) (ηg₂ : 𝟙 e ≅ g₂ ≫ g₂')
    (π : f₁ ≫ f₂ ≫ f₃ ≅ g₁ ≫ g₂)
    (ht₃ : f₃ ◁ ε₃.inv ⊗≫ η₃.inv ▷ f₃ = (ρ_ f₃).hom ≫ (λ_ f₃).inv)
    (htg : g₁ ◁ εg₁.inv ⊗≫ ηg₁.inv ▷ g₁ = (ρ_ g₁).hom ≫ (λ_ g₁).inv) :
    𝟙 (f₃ ≫ g₂') ⊗≫ (f₃ ≫ g₂') ◁ εg₁.inv ⊗≫
      f₃ ◁ (𝟙 (g₂' ≫ g₁') ⊗≫ ε₃.inv ▷ (g₂' ≫ g₁') ⊗≫ f₃' ◁ ε₂.inv ▷ (f₃ ≫ g₂' ≫ g₁') ⊗≫
        (f₃' ≫ f₂') ◁ ε₁.inv ▷ (f₂ ≫ f₃ ≫ g₂' ≫ g₁') ⊗≫
        (f₃' ≫ f₂' ≫ f₁') ◁ π.hom ▷ (g₂' ≫ g₁') ⊗≫
        (f₃' ≫ f₂' ≫ f₁' ≫ g₁) ◁ ηg₂.inv ▷ g₁' ⊗≫ (f₃' ≫ f₂' ≫ f₁') ◁ ηg₁.inv ⊗≫
        𝟙 (f₃' ≫ f₂' ≫ f₁')) ▷ g₁ ⊗≫
      η₃.inv ▷ (f₂' ≫ f₁' ≫ g₁) ⊗≫ 𝟙 (f₂' ≫ f₁' ≫ g₁) =
    𝟙 (f₃ ≫ g₂') ⊗≫ ε₂.inv ▷ (f₃ ≫ g₂') ⊗≫ f₂' ◁ ε₁.inv ▷ (f₂ ≫ f₃ ≫ g₂') ⊗≫
      (f₂' ≫ f₁') ◁ π.hom ▷ g₂' ⊗≫ (f₂' ≫ f₁' ≫ g₁) ◁ ηg₂.inv ⊗≫ 𝟙 (f₂' ≫ f₁' ≫ g₁) := by
  calc
    _ = 𝟙 (f₃ ≫ g₂') ⊗≫
        f₃ ◁ (g₂' ◁ εg₁.inv ≫ (𝟙 g₂' ⊗≫ ε₃.inv ▷ g₂' ⊗≫ f₃' ◁ ε₂.inv ▷ (f₃ ≫ g₂') ⊗≫
          (f₃' ≫ f₂') ◁ ε₁.inv ▷ (f₂ ≫ f₃ ≫ g₂') ⊗≫ (f₃' ≫ f₂' ≫ f₁') ◁ π.hom ▷ g₂' ⊗≫
          (f₃' ≫ f₂' ≫ f₁' ≫ g₁) ◁ ηg₂.inv ⊗≫ 𝟙 (f₃' ≫ f₂' ≫ f₁' ≫ g₁)) ▷ (g₁' ≫ g₁)) ⊗≫
        (f₃ ≫ f₃' ≫ f₂' ≫ f₁') ◁ ηg₁.inv ▷ g₁ ⊗≫
        η₃.inv ▷ (f₂' ≫ f₁' ≫ g₁) ⊗≫ 𝟙 (f₂' ≫ f₁' ≫ g₁) := by bicategory
    _ = 𝟙 (f₃ ≫ g₂') ⊗≫ f₃ ◁ ε₃.inv ▷ g₂' ⊗≫
        ((f₃ ≫ f₃') ◁ (𝟙 (f₃ ≫ g₂') ⊗≫ ε₂.inv ▷ (f₃ ≫ g₂') ⊗≫
            f₂' ◁ ε₁.inv ▷ (f₂ ≫ f₃ ≫ g₂') ⊗≫ (f₂' ≫ f₁') ◁ π.hom ▷ g₂' ⊗≫
            (f₂' ≫ f₁' ≫ g₁) ◁ ηg₂.inv ⊗≫
            (f₂' ≫ f₁') ◁ (g₁ ◁ εg₁.inv ⊗≫ ηg₁.inv ▷ g₁) ⊗≫ 𝟙 (f₂' ≫ f₁' ≫ g₁)) ≫
          η₃.inv ▷ (f₂' ≫ f₁' ≫ g₁)) ⊗≫ 𝟙 (f₂' ≫ f₁' ≫ g₁) := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 (f₃ ≫ g₂') ⊗≫ (f₃ ◁ ε₃.inv ⊗≫ η₃.inv ▷ f₃) ▷ g₂' ⊗≫
        ε₂.inv ▷ (f₃ ≫ g₂') ⊗≫ f₂' ◁ ε₁.inv ▷ (f₂ ≫ f₃ ≫ g₂') ⊗≫
        (f₂' ≫ f₁') ◁ π.hom ▷ g₂' ⊗≫ (f₂' ≫ f₁' ≫ g₁) ◁ ηg₂.inv ⊗≫
        (f₂' ≫ f₁') ◁ (g₁ ◁ εg₁.inv ⊗≫ ηg₁.inv ▷ g₁) ⊗≫ 𝟙 (f₂' ≫ f₁' ≫ g₁) := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [ht₃, htg]
      bicategory

/-- The image of a cell moved to the other side of an edge. -/
theorem map₂_shift {C : Type*} [Bicategory C] (F : Pseudofunctor B C) {x y z z' w₁ w₂ : B}
    {a : x ⟶ y} {b : y ⟶ z} {ci : z ⟶ z'} {c : z' ⟶ z} {r₁ : x ⟶ w₁} {r₂ : w₁ ⟶ w₂}
    {r₃ : w₂ ⟶ z'} (e : 𝟙 z ⟶ ci ≫ c) (h : a ≫ b ≫ ci ⟶ r₁ ≫ r₂ ≫ r₃) :
    (F.mapComp a b).inv ≫ F.map₂ (a ◁ ((ρ_ b).inv ≫ b ◁ e) ⊗≫ h ▷ c) ≫
      (F.mapComp (r₁ ≫ r₂ ≫ r₃) c).hom ≫ (F.mapComp r₁ (r₂ ≫ r₃)).hom ▷ F.map c ≫
      (F.map r₁ ◁ (F.mapComp r₂ r₃).hom) ▷ F.map c =
    𝟙 (F.map a ≫ F.map b) ⊗≫
      (F.map a ≫ F.map b) ◁ ((F.mapId z).inv ≫ F.map₂ e ≫ (F.mapComp ci c).hom) ⊗≫
      (F.map a ◁ (F.mapComp b ci).inv ≫ (F.mapComp a (b ≫ ci)).inv ≫ F.map₂ h ≫
        (F.mapComp r₁ (r₂ ≫ r₃)).hom ≫ F.map r₁ ◁ (F.mapComp r₂ r₃).hom) ▷ F.map c ⊗≫
      𝟙 ((F.map r₁ ≫ F.map r₂ ≫ F.map r₃) ≫ F.map c) := by
  simp [bicategoricalComp, F.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right,
    F.map₂_associator, F.map₂_right_unitor, F.map₂_iso_inv]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, inv_hom_whiskerRight_assoc]
  simp

/-- The image of a cell with an edge inserted at the left end. -/
theorem map₂_split {C : Type*} [Bicategory C] (F : Pseudofunctor B C) {x y z : B}
    {a : x ⟶ y} {ai : y ⟶ x} {b : x ⟶ z} {X : y ⟶ z} (u : 𝟙 x ⟶ a ≫ ai) (θ : ai ≫ b ⟶ X) :
    F.map₂ ((λ_ b).inv ≫ u ▷ b ≫ (α_ a ai b).hom ≫ a ◁ θ) ≫ (F.mapComp a X).hom =
      𝟙 (F.map b) ⊗≫ ((F.mapId x).inv ≫ F.map₂ u ≫ (F.mapComp a ai).hom) ▷ F.map b ⊗≫
        F.map a ◁ ((F.mapComp ai b).inv ≫ F.map₂ θ) := by
  simp [bicategoricalComp, F.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right,
    F.map₂_associator, F.map₂_right_unitor, F.map₂_left_unitor, F.map₂_iso_inv]

end Canon.Bridge
