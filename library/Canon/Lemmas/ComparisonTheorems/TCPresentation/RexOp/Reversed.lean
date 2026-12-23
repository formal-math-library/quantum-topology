/-
The bicategory with the reversed composition of 1-cells.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.StringAlgebra

/-!
# Reversed composition

A bicategory with the reversed composition of 1-cells is a bicategory with the same categories of
1-cells.  Objects of a bicategory with right exact composition, in the reversed order, have right
exact composition in the reversed bicategory.

* `ComparisonTheorems.TCPresentation.Reversed B`: the bicategory with the reversed composition.
* `ComparisonTheorems.TCPresentation.HasRightExactComposition.reversed`: its right exact composition.
-/

universe w v u

open CategoryTheory Bicategory TensorCat

namespace ComparisonTheorems.TCPresentation

/-- The objects of a bicategory, as objects of the bicategory with the reversed composition. -/
def Reversed (B : Type u) : Type u := B

namespace Reversed

variable {B : Type u}

/-- The object of `B` that an object of the reversed bicategory is. -/
abbrev as (x : Reversed B) : B := x

/-- An object of `B`, as an object of the reversed bicategory. -/
abbrev of (x : B) : Reversed B := x

variable [Bicategory.{w, v} B]

/-- The 1-cells from `x` to `y` are those of `B` from `y` to `x`, composed in the other order. -/
instance : Bicategory.{w, v} (Reversed B) where
  Hom x y := y.as ⟶ x.as
  id x := 𝟙 x.as
  comp f g := g ≫ f
  homCategory x y := inferInstanceAs (Category (y.as ⟶ x.as))
  whiskerLeft f _ _ η := η ▷ f
  whiskerRight η h := h ◁ η
  associator f g h := (α_ h g f).symm
  leftUnitor f := ρ_ f
  rightUnitor f := λ_ f
  whisker_exchange η θ := (whisker_exchange θ η).symm

end Reversed

variable {k : Type w} [CommRing k] {E : Type u} [Bicategory.{w, w + 1} E]
  [∀ x y : E, Preadditive (x ⟶ y)] [∀ x y : E, Linear k (x ⟶ y)]

instance (x y : Reversed E) : Preadditive (x ⟶ y) :=
  inferInstanceAs (Preadditive (y.as ⟶ x.as))

instance (x y : Reversed E) : Linear k (x ⟶ y) :=
  inferInstanceAs (Linear k (y.as ⟶ x.as))

/-- Objects with right exact composition, in the reversed order, have right exact composition in the
reversed bicategory. -/
theorem HasRightExactComposition.reversed {N : ℕ} {x : Fin (N + 1) → E}
    (hx : HasRightExactComposition k x) :
    HasRightExactComposition k fun i => Reversed.of (x i.rev) :=
  ⟨fun i j h => hx.1 j.rev i.rev (Fin.rev_le_rev.2 h), fun i j l h h' =>
    have H := hx.2 l.rev j.rev i.rev (Fin.rev_le_rev.2 h') (Fin.rev_le_rev.2 h)
    ⟨H.2, H.1⟩⟩

end ComparisonTheorems.TCPresentation
