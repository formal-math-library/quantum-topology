/-
A disc on three marked points with the lower circle of a pair already round.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCircles
import Canon.Lemmas.FloerAnalysis.BP.PairFrame

/-!
# Half round frames

After the exchanges of lower circles a disc of radius two shows the three marked points of the
pair to be split off, the left round circle is a lower circle, no other lower circle meets the
disc, and the upper circles meet it in one vertical line only.

## Main definitions

* `FloerAnalysis.BP.IsHalfRoundFrame D Z i l u w v ψ O x₀`: the position.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- The disc `ψ` on `O` shows the basepoint `w` at the origin and the further points `u` at `-1`
and `v` at `1` and no other marked point within radius two; its left round circle is the lower
circle `l` and meets no other one there; the upper circles meet this part only in the line
`Re = x₀` with `-1 < x₀ < -1 / 2`, on the circle `i`. -/
structure IsHalfRoundFrame (D : PointedDiagram) (Z : Set D.Surface) (i l : Fin D.d)
    (u w v : D.Surface) (ψ : ℂ → D.Surface) (O : Set ℂ) (x₀ : ℝ) : Prop where
  isDisc : IsDisc ψ O
  subset : closedBall (0 : ℂ) 2 ⊆ O
  left : ψ (-1) = u
  centre : ψ 0 = w
  right : ψ 1 = v
  circle : D.lower l = discCircle ψ (-(1 / 2))
  lower_only : ∀ z ∈ closedBall (0 : ℂ) 2, ∀ l', l' ≠ l → ψ z ∉ range (D.lower l')
  line_mem : x₀ ∈ Ioo (-1 : ℝ) (-(1 / 2))
  line_upper : ψ x₀ ∈ range (D.upper i)
  upper_only : ∀ z ∈ closedBall (0 : ℂ) 2, ψ z ∈ ⋃ j, range (D.upper j) →
    z.re = x₀ ∧ ψ z ∈ range (D.upper i)
  marked : ∀ z ∈ closedBall (0 : ℂ) 2, ψ z ∈ range D.w ∪ Z → z = -1 ∨ z = 0 ∨ z = 1

end FloerAnalysis.BP

end
