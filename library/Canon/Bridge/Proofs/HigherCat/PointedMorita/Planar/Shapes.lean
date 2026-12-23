import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Restrict
import Mathlib.Tactic.IntervalCases

/-!
# The curves of duality

The straight and the reversed curve over a point, two of them side by side, the cap and the cup
over an arrow, and the snakes over two composable arrows. Applied to an algebra these give the
opposite, the tensor product with it, evaluation, coevaluation and the zigzags; applied to a
bimodule with the other direction riding they give the same squares.

## Main definitions

* `Canon.Planar.Curve.straight`, `Canon.Planar.Curve.reversed`, `Canon.Planar.Curve.pair`
* `Canon.Planar.Curve.cap`, `Canon.Planar.Curve.cup`
* `Canon.Planar.Curve.snake`, `Canon.Planar.Curve.snakeReversed`
-/

open CategoryTheory Simplicial

namespace Canon.Planar.Curve

variable {p p' : SegalGamma}

/-- The curve through the point, upwards. -/
def straight (φ : p ⟶ p') : Curve p p' ⦋0⦌ := ⟨1, fun _ ↦ ⟨0, true, φ⟩⟩

/-- The curve through the point, downwards. -/
def reversed (φ : p ⟶ p') : Curve p p' ⦋0⦌ := ⟨1, fun _ ↦ ⟨0, false, φ⟩⟩

/-- The two directions side by side, the upward one first exactly when `b` is true. -/
def pair (b : Bool) (φ φ' : p ⟶ p') : Curve p p' ⦋0⦌ := ⟨2, ![⟨0, b, φ⟩, ⟨0, !b, φ'⟩]⟩

/-- The cap: up and down at the source. -/
def cap (φ : p ⟶ p') : Curve p p' ⦋1⦌ := ⟨2, ![⟨0, true, φ⟩, ⟨0, false, φ⟩]⟩

/-- The cup: down and up at the target. -/
def cup (φ : p ⟶ p') : Curve p p' ⦋1⦌ := ⟨2, ![⟨1, false, φ⟩, ⟨1, true, φ⟩]⟩

/-- The snake, from the bottom to the top. -/
def snake (φ : p ⟶ p') : Curve p p' ⦋2⦌ :=
  ⟨5, ![⟨0, true, φ⟩, ⟨1, true, φ⟩, ⟨1, false, φ⟩, ⟨1, true, φ⟩, ⟨2, true, φ⟩]⟩

/-- The snake, from the top to the bottom. -/
def snakeReversed (φ : p ⟶ p') : Curve p p' ⦋2⦌ :=
  ⟨5, ![⟨2, false, φ⟩, ⟨1, false, φ⟩, ⟨1, true, φ⟩, ⟨1, false, φ⟩, ⟨0, false, φ⟩]⟩

theorem isValid_straight (φ : p ⟶ p') : (straight φ).IsValid where
  start _ _ := Or.inl rfl
  step s t h := by
    have := t.isLt
    simp only [straight] at this
    omega

theorem isValid_reversed (φ : p ⟶ p') : (reversed φ).IsValid where
  start _ _ := Or.inr rfl
  step s t h := by
    have := t.isLt
    simp only [reversed] at this
    omega

theorem isValid_pair (b : Bool) (φ φ' : p ⟶ p') : (pair b φ φ').IsValid where
  start t h := by
    obtain rfl : t = (0 : Fin 2) := Fin.ext h
    cases b
    exacts [Or.inr rfl, Or.inl rfl]
  step s t h := by
    obtain rfl : s = (0 : Fin 2) := Fin.ext (by have := t.isLt; simp [pair] at this ⊢; omega)
    obtain rfl : t = (1 : Fin 2) := Fin.ext h
    cases b
    exacts [Or.inr ⟨Or.inl rfl, Or.inl rfl⟩, Or.inr ⟨Or.inr rfl, Or.inr rfl⟩]

theorem isValid_cap (φ : p ⟶ p') : (cap φ).IsValid where
  start t h := by
    obtain rfl : t = (0 : Fin 2) := Fin.ext h
    exact Or.inl rfl
  step s t h := by
    obtain rfl : s = (0 : Fin 2) := Fin.ext (by have := t.isLt; simp [cap] at this ⊢; omega)
    obtain rfl : t = (1 : Fin 2) := Fin.ext h
    exact Or.inl ⟨rfl, rfl⟩

theorem isValid_cup (φ : p ⟶ p') : (cup φ).IsValid where
  start t h := by
    obtain rfl : t = (0 : Fin 2) := Fin.ext h
    exact Or.inr rfl
  step s t h := by
    obtain rfl : s = (0 : Fin 2) := Fin.ext (by have := t.isLt; simp [cup] at this ⊢; omega)
    obtain rfl : t = (1 : Fin 2) := Fin.ext h
    exact Or.inl ⟨rfl, rfl⟩

theorem isValid_snake (φ : p ⟶ p') : (snake φ).IsValid where
  start t h := by
    obtain rfl : t = (0 : Fin 5) := Fin.ext h
    exact Or.inl rfl
  step s t h := by
    have hs : (s : ℕ) < 4 := by have := t.isLt; simp only [snake] at this; omega
    obtain ⟨s, hs'⟩ := s
    obtain ⟨t, ht'⟩ := t
    simp only at h hs
    subst h
    interval_cases s <;> exact Or.inl ⟨rfl, rfl⟩

theorem isValid_snakeReversed (φ : p ⟶ p') : (snakeReversed φ).IsValid where
  start t h := by
    obtain rfl : t = (0 : Fin 5) := Fin.ext h
    exact Or.inr rfl
  step s t h := by
    have hs : (s : ℕ) < 4 := by have := t.isLt; simp only [snakeReversed] at this; omega
    obtain ⟨s, hs'⟩ := s
    obtain ⟨t, ht'⟩ := t
    simp only at h hs
    subst h
    interval_cases s <;> exact Or.inl ⟨rfl, rfl⟩

/-- The cap restricts at the source to the pair, with one tag. -/
def Restricts.capSource (φ : p ⟶ p') :
    Restricts (pair true φ φ) (cap φ) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 p) (𝟙 p') where
  under := id
  vertex_eq t := by fin_cases t <;> rfl
  up_eq t := by fin_cases t <;> rfl
  tag_eq t := by fin_cases t <;> exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  order _ _ h := Or.inl h
  cover s u h := ⟨s, rfl, Subsingleton.elim (α := Fin 1) _ _⟩

/-- The cup restricts at the target to the pair, with one tag. -/
def Restricts.cupTarget (φ : p ⟶ p') :
    Restricts (pair false φ φ) (cup φ) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 p) (𝟙 p') where
  under := id
  vertex_eq t := by fin_cases t <;> rfl
  up_eq t := by fin_cases t <;> rfl
  tag_eq t := by fin_cases t <;> exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  order _ _ h := Or.inl h
  cover s u h := ⟨s, rfl, Subsingleton.elim (α := Fin 1) _ _⟩

/-- The empty curve. -/
def empty (p p' : SegalGamma) (A : SimplexCategory) : Curve p p' A := ⟨0, Fin.elim0⟩

theorem isValid_empty (A : SimplexCategory) : (empty p p' A).IsValid where
  start t := t.elim0
  step s := s.elim0

/-- The cap restricts at the target to the empty curve. -/
def Restricts.capTarget (φ : p ⟶ p') :
    Restricts (empty p p' ⦋0⦌) (cap φ) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 p) (𝟙 p') where
  under t := t.elim0
  vertex_eq t := t.elim0
  up_eq t := t.elim0
  tag_eq t := t.elim0
  order t := t.elim0
  cover s u h := by fin_cases s <;> exact absurd (congrArg Fin.val h) (show (1 : ℕ) ≠ 0 by omega)

/-- The cup restricts at the source to the empty curve. -/
def Restricts.cupSource (φ : p ⟶ p') :
    Restricts (empty p p' ⦋0⦌) (cup φ) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 p) (𝟙 p') where
  under t := t.elim0
  vertex_eq t := t.elim0
  up_eq t := t.elim0
  tag_eq t := t.elim0
  order t := t.elim0
  cover s u h := by fin_cases s <;> exact absurd (congrArg Fin.val h) (show (0 : ℕ) ≠ 1 by omega)

end Canon.Planar.Curve
