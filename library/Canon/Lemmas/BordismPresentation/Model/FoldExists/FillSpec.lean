/-
What is asked of the planar maps which fill a fold.
-/
import Canon.Lemmas.BordismPresentation.Model.FoldExists.Pieces
import Canon.Lemmas.BordismPresentation.Model.Fold.Basic
import Canon.Lemmas.BordismPresentation.Model.Fold.Planar

/-!
# Planar fillings of a fold

The map of points of a fold is given on the two collars of a surface by maps `(s, τ) ↦ (v, w)` of
the square: the part near the incoming end fills the square outside the U-turn of radius `3/16`,
the part near the outgoing end fills it inside the U-turn of radius `1/8`, collapsing `τ = 0`.

## Main definitions

* `BordismPresentation.Fold.IsEdgeFill`, `BordismPresentation.Fold.IsMidFill`: the two parts.
-/

open Set

noncomputable section

namespace BordismPresentation.Fold

/-- A filling of the square outside the U-turn of radius `3/16`. -/
structure IsEdgeFill (f : ℝ × ℝ → ℝ × ℝ) : Prop where
  continuousOn : ContinuousOn f unitSquare
  bijOn : BijOn f unitSquare (unitSquare ∩ {z | 3 / 16 ≤ bendRadius z})
  top : ∀ s ∈ Icc (0 : ℝ) 1,
    bendRadius (f (s, 1)) = 3 / 16 ∧ bendHeight (f (s, 1)) = 1 - s
  left : ∀ τ ∈ Icc (0 : ℝ) 1, f (0, τ) = (1, 5 * τ / 16)
  right : ∀ τ ∈ Icc (0 : ℝ) 1, f (1, τ) = (1, 1 - 5 * τ / 16)
  down : ∀ u : Icc (0 : ℝ) 1, f ((downArm u : ℝ), 0) = ((u : ℝ), 0)
  bottom : ∀ u : Icc (0 : ℝ) 1, f ((bottomArm u : ℝ), 0) = (0, (u : ℝ))
  up : ∀ u : Icc (0 : ℝ) 1, f ((upArm u : ℝ), 0) = ((u : ℝ), 1)

/-- A filling of the square inside the U-turn of radius `1/8`, collapsing the edge `τ = 0` to the
middle of the upper edge. -/
structure IsMidFill (g : ℝ × ℝ → ℝ × ℝ) : Prop where
  continuousOn : ContinuousOn g unitSquare
  bijOn : BijOn g {p ∈ unitSquare | 0 < p.2}
    ((unitSquare ∩ {z | bendRadius z ≤ 1 / 8}) \ {(1, 1 / 2)})
  zero : ∀ s ∈ Icc (0 : ℝ) 1, g (s, 0) = (1, 1 / 2)
  top : ∀ s ∈ Icc (0 : ℝ) 1,
    bendRadius (g (s, 1)) = 1 / 8 ∧ bendHeight (g (s, 1)) = 1 - s
  left : ∀ τ ∈ Icc (0 : ℝ) 1, g (0, τ) = (1, 1 / 2 - τ / 8)
  right : ∀ τ ∈ Icc (0 : ℝ) 1, g (1, τ) = (1, 1 / 2 + τ / 8)

end BordismPresentation.Fold
