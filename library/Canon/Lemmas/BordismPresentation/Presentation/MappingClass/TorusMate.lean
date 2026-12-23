/-
The dual of the bubble of a cell on the torus.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.PositionHandle

/-!
# The dual of a bubble

The torus `d ≫ m` is its own adjoint, with unit `εd` followed by `η` inside and counit `ηd`
inside followed by `ε`.  Bent by this adjunction, a bubble opened before the torus and closed
after it becomes the bubble of the same cell opened after the torus and closed before it.

## Main results

* `BordismPresentation.MappingClass.Position.mate_torusBubble`: the mate of a bubble.
-/

universe w v u

open CategoryTheory Bicategory

namespace BordismPresentation.MappingClass.Position

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {m : b ⟶ a} {d : a ⟶ b}

/-- The mate of a bubble, for the adjunction of the torus with itself, is the bubble opened on
the other side. -/
theorem mate_torusBubble (εd : 𝟙 a ⟶ d ≫ m) (ηd : m ≫ d ⟶ 𝟙 b) (η : 𝟙 b ⟶ m ≫ d)
    (ε : d ≫ m ⟶ 𝟙 a) (h' : rightZigzag η ε = (ρ_ d).hom ≫ (λ_ d).inv)
    (hd : rightZigzag εd ηd = (ρ_ m).hom ≫ (λ_ m).inv) (t : m ≫ d ⟶ m ≫ d) :
    𝟙 (d ≫ m) ⊗≫ (d ≫ m) ◁ (εd ⊗≫ d ◁ η ▷ m ⊗≫ 𝟙 ((d ≫ m) ≫ d ≫ m)) ⊗≫
        (d ≫ m) ◁ torusBubble εd ε t ▷ (d ≫ m) ⊗≫
        (𝟙 ((d ≫ m) ≫ d ≫ m) ⊗≫ d ◁ ηd ▷ m ⊗≫ ε) ▷ (d ≫ m) ⊗≫ 𝟙 (d ≫ m) =
      torusBubbleBack εd ε t := by
  simp only [torusBubble, torusBubbleBack]
  calc _ = 𝟙 _ ⊗≫ (d ≫ m) ◁ εd ⊗≫
        (d ≫ m) ◁ ((𝟙 a ◁ (d ◁ η) ≫ εd ▷ (d ≫ m ≫ d)) ▷ m) ⊗≫
        (d ≫ m) ◁ (d ◁ t ▷ (m ≫ d ≫ m)) ⊗≫ ((d ≫ m) ≫ d ≫ m) ◁ (ε ▷ (d ≫ m)) ⊗≫
        d ◁ ηd ▷ (m ≫ d ≫ m) ⊗≫ ε ▷ (d ≫ m) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (d ≫ m) ◁ εd ⊗≫ (d ≫ m) ◁ εd ▷ (d ≫ m) ⊗≫
        ((d ≫ m) ≫ d) ◁ (((m ≫ d) ◁ η ≫ t ▷ (m ≫ d))) ▷ m ⊗≫
        ((d ≫ m) ≫ d ≫ m) ◁ (ε ▷ (d ≫ m)) ⊗≫
        d ◁ ηd ▷ (m ≫ d ≫ m) ⊗≫ ε ▷ (d ≫ m) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange εd (d ◁ η)]; bicategory
    _ = 𝟙 _ ⊗≫ (d ≫ m) ◁ εd ⊗≫ (d ≫ m) ◁ εd ▷ (d ≫ m) ⊗≫
        ((d ≫ m) ≫ d) ◁ t ▷ m ⊗≫
        ((d ≫ m) ≫ d ≫ m) ◁ rightZigzag η ε ▷ m ⊗≫
        d ◁ ηd ▷ (m ≫ d ≫ m) ⊗≫ ε ▷ (d ≫ m) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange t η]; simp only [rightZigzag]; bicategory
    _ = 𝟙 _ ⊗≫ (d ≫ m) ◁ εd ⊗≫ (d ≫ m) ◁ εd ▷ (d ≫ m) ⊗≫
        d ◁ ((m ≫ d) ◁ t ≫ ηd ▷ (m ≫ d)) ▷ m ⊗≫ ε ▷ (d ≫ m) ⊗≫ 𝟙 _ := by
      rw [h']; bicategory
    _ = 𝟙 _ ⊗≫ (d ≫ m) ◁ εd ⊗≫ d ◁ rightZigzag εd ηd ▷ (d ≫ m) ⊗≫
        d ◁ t ▷ m ⊗≫ ε ▷ (d ≫ m) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange ηd t]; simp only [rightZigzag]; bicategory
    _ = _ := by rw [hd]; bicategory

end BordismPresentation.MappingClass.Position
