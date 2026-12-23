/-
A handle between two segment twists.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Loops

/-!
# Handles between segment twists

For `m` and `d` adjoint in both directions, a cell of `m ≫ d` gives two bubbles on the torus
`d ≫ m`, opening a hole on either side.  Two cells with a hole between them give a cell of
`m ≫ d`, the handle between them; when this cuts through the counit `m ≫ d ⟶ 1`, a torus
inserted on either side, twisted between the two and then by a bubble, does not depend on the
side, and the bubbles are mutually inverse.

## Main results

* `Position.insert_left`, `Position.insert_right`: a torus inserted on either side.
* `Position.bubble_inverse`: the bubbles are inverse.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.MappingClass.Position

variable {B : Type u} [Bicategory.{w, v} B] {x y : B} {m : y ⟶ x} {d : x ⟶ y}
  (εd : 𝟙 x ⟶ d ≫ m) (ηd : m ≫ d ⟶ 𝟙 y) (ε : d ≫ m ⟶ 𝟙 x)

/-- The bubble of a cell of `m ≫ d`, opened before the torus and closed after it. -/
def torusBubble (t : m ≫ d ⟶ m ≫ d) : d ≫ m ⟶ d ≫ m :=
  𝟙 _ ⊗≫ εd ▷ (d ≫ m) ⊗≫ d ◁ t ▷ m ⊗≫ (d ≫ m) ◁ ε ⊗≫ 𝟙 _

/-- The bubble of a cell of `m ≫ d`, opened after the torus and closed before it. -/
def torusBubbleBack (t : m ≫ d ⟶ m ≫ d) : d ≫ m ⟶ d ≫ m :=
  𝟙 _ ⊗≫ (d ≫ m) ◁ εd ⊗≫ d ◁ t ▷ m ⊗≫ ε ▷ (d ≫ m) ⊗≫ 𝟙 _

/-- Two cells of `m ≫ d` on the two sides of an inserted handle. -/
def handleBetween (s t : m ≫ d ⟶ m ≫ d) : m ≫ d ⟶ m ≫ d :=
  𝟙 _ ⊗≫ m ◁ εd ▷ d ⊗≫ s ▷ (m ≫ d) ⊗≫ (m ≫ d) ◁ t ⊗≫ m ◁ ε ▷ d ⊗≫ 𝟙 _

/-- A torus inserted before, twisted in the middle, then a bubble on the first torus. -/
theorem slide_left (s t : m ≫ d ⟶ m ≫ d) :
    𝟙 (d ≫ m) ⊗≫ εd ▷ (d ≫ m) ⊗≫ d ◁ t ▷ m ⊗≫ torusBubble εd ε s ▷ (d ≫ m) ⊗≫
        𝟙 ((d ≫ m) ≫ d ≫ m) =
      𝟙 (d ≫ m) ⊗≫ εd ▷ (d ≫ m) ⊗≫ d ◁ handleBetween εd ε s t ▷ m ⊗≫
        𝟙 ((d ≫ m) ≫ d ≫ m) := by
  simp only [torusBubble, handleBetween]
  calc _ = 𝟙 _ ⊗≫ εd ▷ (d ≫ m) ⊗≫ (𝟙 x ◁ (d ◁ t ▷ m) ≫ εd ▷ (d ≫ ((m ≫ d) ≫ m))) ⊗≫
        d ◁ s ▷ (m ≫ d ≫ m) ⊗≫ (d ≫ m) ◁ ε ▷ (d ≫ m) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (εd ▷ 𝟙 x ≫ (d ≫ m) ◁ εd) ▷ (d ≫ m) ⊗≫
        d ◁ ((m ≫ d) ◁ t ≫ s ▷ (m ≫ d)) ▷ m ⊗≫
          (d ≫ m) ◁ ε ▷ (d ≫ m) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, ← whisker_exchange εd εd]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A torus inserted after, twisted in the middle, then a bubble on the second torus. -/
theorem slide_right (s t : m ≫ d ⟶ m ≫ d) :
    𝟙 (d ≫ m) ⊗≫ (d ≫ m) ◁ εd ⊗≫ d ◁ s ▷ m ⊗≫ (d ≫ m) ◁ torusBubbleBack εd ε t ⊗≫
        𝟙 ((d ≫ m) ≫ d ≫ m) =
      𝟙 (d ≫ m) ⊗≫ (d ≫ m) ◁ εd ⊗≫ d ◁ handleBetween εd ε s t ▷ m ⊗≫
        𝟙 ((d ≫ m) ≫ d ≫ m) := by
  simp only [torusBubbleBack, handleBetween]
  calc _ = 𝟙 _ ⊗≫ (d ≫ m) ◁ εd ⊗≫
        ((d ◁ s ▷ m) ▷ 𝟙 x ≫ (d ≫ (m ≫ d) ≫ m) ◁ εd) ⊗≫
          (d ≫ m ≫ d) ◁ t ▷ m ⊗≫ (d ≫ m) ◁ ε ▷ (d ≫ m) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (d ≫ m) ◁ (𝟙 x ◁ εd ≫ εd ▷ (d ≫ m)) ⊗≫
        d ◁ (s ▷ (m ≫ d) ≫ (m ≫ d) ◁ t) ▷ m ⊗≫
          (d ≫ m) ◁ ε ▷ (d ≫ m) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, whisker_exchange εd εd]; bicategory
    _ = _ := by bicategory

/-- A torus inserted before and cut through the counit. -/
theorem insert_left (h : leftZigzag εd ηd = (λ_ d).hom ≫ (ρ_ d).inv)
    {s t : m ≫ d ⟶ m ≫ d} {X : 𝟙 y ⟶ m ≫ d} (hst : handleBetween εd ε s t = ηd ≫ X) :
    𝟙 (d ≫ m) ⊗≫ εd ▷ (d ≫ m) ⊗≫ d ◁ t ▷ m ⊗≫ torusBubble εd ε s ▷ (d ≫ m) ⊗≫
        𝟙 ((d ≫ m) ≫ d ≫ m) =
      𝟙 (d ≫ m) ⊗≫ d ◁ X ▷ m ⊗≫ 𝟙 ((d ≫ m) ≫ d ≫ m) := by
  rw [slide_left, hst]
  calc _ = 𝟙 (d ≫ m) ⊗≫ leftZigzag εd ηd ▷ m ⊗≫ d ◁ X ▷ m ⊗≫ 𝟙 _ := by
        simp only [leftZigzag]; bicategory
    _ = _ := by rw [h]; bicategory

/-- A torus inserted after and cut through the counit. -/
theorem insert_right (h : rightZigzag εd ηd = (ρ_ m).hom ≫ (λ_ m).inv)
    {s t : m ≫ d ⟶ m ≫ d} {X : 𝟙 y ⟶ m ≫ d} (hst : handleBetween εd ε s t = ηd ≫ X) :
    𝟙 (d ≫ m) ⊗≫ (d ≫ m) ◁ εd ⊗≫ d ◁ s ▷ m ⊗≫ (d ≫ m) ◁ torusBubbleBack εd ε t ⊗≫
        𝟙 ((d ≫ m) ≫ d ≫ m) =
      𝟙 (d ≫ m) ⊗≫ d ◁ X ▷ m ⊗≫ 𝟙 ((d ≫ m) ≫ d ≫ m) := by
  rw [slide_right, hst]
  calc _ = 𝟙 (d ≫ m) ⊗≫ d ◁ rightZigzag εd ηd ⊗≫ d ◁ X ▷ m ⊗≫ 𝟙 _ := by
        simp only [rightZigzag]; bicategory
    _ = _ := by rw [h]; bicategory

/-- Bubbles of two cells with such a handle are inverse. -/
theorem bubble_inverse (h : leftZigzag εd ηd = (λ_ d).hom ≫ (ρ_ d).inv)
    {s t : m ≫ d ⟶ m ≫ d} {X : 𝟙 y ⟶ m ≫ d} (hst : handleBetween εd ε s t = ηd ≫ X)
    (hX : 𝟙 m ⊗≫ X ▷ m ⊗≫ m ◁ ε ⊗≫ 𝟙 m = 𝟙 m) :
    torusBubble εd ε t ≫ torusBubble εd ε s = 𝟙 (d ≫ m) := by
  calc _ = 𝟙 (d ≫ m) ⊗≫ εd ▷ (d ≫ m) ⊗≫ d ◁ t ▷ m ⊗≫
        ((d ≫ m) ◁ ε ≫ torusBubble εd ε s ▷ 𝟙 x) ⊗≫ 𝟙 (d ≫ m) := by
        generalize torusBubble εd ε s = S
        simp only [torusBubble]
        bicategory
    _ = (𝟙 (d ≫ m) ⊗≫ εd ▷ (d ≫ m) ⊗≫ d ◁ t ▷ m ⊗≫ torusBubble εd ε s ▷ (d ≫ m) ⊗≫
        𝟙 ((d ≫ m) ≫ d ≫ m)) ⊗≫ (d ≫ m) ◁ ε ⊗≫ 𝟙 (d ≫ m) := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 (d ≫ m) ⊗≫ d ◁ (𝟙 m ⊗≫ X ▷ m ⊗≫ m ◁ ε ⊗≫ 𝟙 m) ⊗≫ 𝟙 (d ≫ m) := by
        rw [insert_left εd ηd ε h hst]; bicategory
    _ = _ := by rw [hX]; bicategory

end BordismPresentation.MappingClass.Position
