/-
Composites along an invertible square in a bicategory, and their loops.
-/
import Canon.Lemmas.Bicategory.Semistrict.PlanarTrace
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Composites along a square of 1-morphisms

Let `ψ` be an invertible 2-morphism from `f ≫ p'` to `p ≫ r`.  A 2-morphism `A ⟶ r ≫ g`, the
inverse of `ψ` and a 2-morphism `p' ≫ g ⟶ C` compose to a 2-morphism `p ≫ A ⟶ f ≫ C`.

## Main results

* `CategoryTheory.Bicategory.exists_eq_crossing`: every 2-morphism is such a composite when the
  square respects the units of adjunctions of `f` and of `r`.
* `CategoryTheory.Bicategory.partialLoop_crossing`: a loop of `p` around the square is the loop
  of `p'` below `r`.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c d e : B}

/-- The loop of a 2-morphism between composites with the first factor `p` around `p`. -/
def partialLoop {p : a ⟶ b} {q : b ⟶ a} (η : 𝟙 b ⟶ q ≫ p) (ε : q ≫ p ⟶ 𝟙 b) {g g' : b ⟶ c}
    (α : p ≫ g ⟶ p ≫ g') : g ⟶ g' :=
  𝟙 g ⊗≫ η ▷ g ⊗≫ q ◁ α ⊗≫ ε ▷ g' ⊗≫ 𝟙 g'

/-- The loop around a composite is the loop around the second factor of the partial loop around
the first. -/
theorem loopTrace_comp {p : a ⟶ b} {p' : b ⟶ a} {g : b ⟶ c} {g' : c ⟶ b}
    (ηp : 𝟙 b ⟶ p' ≫ p) (εp : p' ≫ p ⟶ 𝟙 b) (ηg : 𝟙 c ⟶ g' ≫ g) (εg : g' ≫ g ⟶ 𝟙 c)
    (α : p ≫ g ⟶ p ≫ g) :
    loopTrace (ηg ⊗≫ g' ◁ ηp ▷ g ⊗≫ 𝟙 ((g' ≫ p') ≫ p ≫ g))
        (𝟙 ((g' ≫ p') ≫ p ≫ g) ⊗≫ g' ◁ εp ▷ g ⊗≫ εg) α =
      loopTrace ηg εg (partialLoop ηp εp α) := by
  dsimp only [loopTrace, partialLoop]
  bicategory

/-- The partial loop commutes with a 2-morphism below the loop, after it. -/
theorem partialLoop_comp_whiskerLeft {p : a ⟶ b} {q : b ⟶ a} (η : 𝟙 b ⟶ q ≫ p)
    (ε : q ≫ p ⟶ 𝟙 b) {g g' g'' : b ⟶ c} (α : p ≫ g ⟶ p ≫ g') (β : g' ⟶ g'') :
    partialLoop η ε (α ≫ p ◁ β) = partialLoop η ε α ≫ β := by
  calc
    _ = 𝟙 g ⊗≫ η ▷ g ⊗≫ q ◁ α ⊗≫ ((q ≫ p) ◁ β ≫ ε ▷ g'') ⊗≫ 𝟙 g'' := by
      dsimp only [partialLoop]
      bicategory
    _ = 𝟙 g ⊗≫ η ▷ g ⊗≫ q ◁ α ⊗≫ (ε ▷ g' ≫ 𝟙 b ◁ β) ⊗≫ 𝟙 g'' := by rw [whisker_exchange]
    _ = _ := by
      dsimp only [partialLoop]
      bicategory

/-- The partial loop commutes with a 2-morphism below the loop, before it. -/
theorem partialLoop_whiskerLeft_comp {p : a ⟶ b} {q : b ⟶ a} (η : 𝟙 b ⟶ q ≫ p)
    (ε : q ≫ p ⟶ 𝟙 b) {g g' g'' : b ⟶ c} (β : g ⟶ g') (α : p ≫ g' ⟶ p ≫ g'') :
    partialLoop η ε (p ◁ β ≫ α) = β ≫ partialLoop η ε α := by
  calc
    _ = 𝟙 g ⊗≫ (η ▷ g ≫ (q ≫ p) ◁ β) ⊗≫ q ◁ α ⊗≫ ε ▷ g'' ⊗≫ 𝟙 g'' := by
      dsimp only [partialLoop]
      bicategory
    _ = 𝟙 g ⊗≫ (𝟙 b ◁ β ≫ η ▷ g') ⊗≫ q ◁ α ⊗≫ ε ▷ g'' ⊗≫ 𝟙 g'' := by rw [whisker_exchange]
    _ = _ := by
      dsimp only [partialLoop]
      bicategory

section Square

variable {p : a ⟶ b} {r : b ⟶ d} {f : a ⟶ c} {p' : c ⟶ d}

/-- The loop of `p` around the square turns a 2-morphism below `f` into one below `r`. -/
theorem partialLoop_crossing (ψ : f ≫ p' ⟶ p ≫ r) (ψ' : p ≫ r ⟶ f ≫ p') {q : b ⟶ a}
    (η : 𝟙 b ⟶ q ≫ p) (ε : q ≫ p ⟶ 𝟙 b) {q' : d ⟶ c} (η' : 𝟙 d ⟶ q' ≫ p')
    (ε' : q' ≫ p' ⟶ 𝟙 d) (χ : r ≫ q' ⟶ q ≫ f) (χ' : q ≫ f ⟶ r ≫ q') (hχ : χ ≫ χ' = 𝟙 _)
    (hη : 𝟙 r ⊗≫ η ▷ r ⊗≫ q ◁ ψ' ⊗≫ 𝟙 ((q ≫ f) ≫ p') =
      𝟙 r ⊗≫ r ◁ η' ⊗≫ χ ▷ p' ⊗≫ 𝟙 ((q ≫ f) ≫ p'))
    (hε : 𝟙 ((q ≫ f) ≫ p') ⊗≫ q ◁ ψ ⊗≫ ε ▷ r ⊗≫ 𝟙 r =
      𝟙 ((q ≫ f) ≫ p') ⊗≫ χ' ▷ p' ⊗≫ r ◁ ε' ⊗≫ 𝟙 r)
    {g g' : d ⟶ e} (γ : p' ≫ g ⟶ p' ≫ g') :
    partialLoop η ε
        (𝟙 (p ≫ r ≫ g) ⊗≫ ψ' ▷ g ⊗≫ f ◁ γ ⊗≫ ψ ▷ g' ⊗≫ 𝟙 (p ≫ r ≫ g')) =
      r ◁ partialLoop η' ε' γ := by
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 r ⊗≫ η ▷ r ⊗≫ q ◁ ψ' ⊗≫ 𝟙 ((q ≫ f) ≫ p')) ▷ g ⊗≫ (q ≫ f) ◁ γ ⊗≫
        (𝟙 ((q ≫ f) ≫ p') ⊗≫ q ◁ ψ ⊗≫ ε ▷ r ⊗≫ 𝟙 r) ▷ g' ⊗≫ 𝟙 _ := by
      dsimp only [partialLoop]
      bicategory
    _ = 𝟙 _ ⊗≫ (r ◁ η') ▷ g ⊗≫ (χ ▷ (p' ≫ g) ≫ (q ≫ f) ◁ γ) ⊗≫ χ' ▷ (p' ≫ g') ⊗≫
        (r ◁ ε') ▷ g' ⊗≫ 𝟙 _ := by
      rw [hη, hε]
      bicategory
    _ = 𝟙 _ ⊗≫ (r ◁ η') ▷ g ⊗≫ ((r ≫ q') ◁ γ ≫ (χ ≫ χ') ▷ (p' ≫ g')) ⊗≫
        (r ◁ ε') ▷ g' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = _ := by
      rw [hχ]
      dsimp only [partialLoop]
      bicategory

/-- Every 2-morphism `p ≫ A ⟶ f ≫ C` is a composite along the square when the square carries
the unit of an adjunction of `r` to that of an adjunction of `f`. -/
theorem exists_eq_crossing (ψ' : p ≫ r ⟶ f ≫ p') {fd : c ⟶ a} (adj : f ⊣ fd) {rd : d ⟶ b}
    (η' : 𝟙 b ⟶ r ≫ rd) (χ : p' ≫ rd ⟶ fd ≫ p)
    (hη : adj.unit ▷ p = 𝟙 _ ⊗≫ p ◁ η' ⊗≫ ψ' ▷ rd ⊗≫ f ◁ χ ⊗≫ 𝟙 _)
    {A : b ⟶ e} {C : c ⟶ e} (φ : p ≫ A ⟶ f ≫ C) :
    ∃ m : p' ≫ rd ≫ A ⟶ C,
      φ = p ◁ (𝟙 A ⊗≫ η' ▷ A ⊗≫ 𝟙 (r ≫ rd ≫ A)) ⊗≫ ψ' ▷ (rd ≫ A) ⊗≫ f ◁ m := by
  refine ⟨(α_ _ _ _).inv ≫ χ ▷ A ≫ (α_ _ _ _).hom ≫ adj.homEquiv₁ φ, ?_⟩
  conv_lhs => rw [← adj.homEquiv₁.symm_apply_apply φ]
  rw [Adjunction.homEquiv₁_symm_apply]
  calc
    _ = 𝟙 _ ⊗≫ (adj.unit ▷ p) ▷ A ⊗≫ f ◁ adj.homEquiv₁ φ := by bicategory
    _ = _ := by
      rw [hη]
      bicategory

end Square

end CategoryTheory.Bicategory
