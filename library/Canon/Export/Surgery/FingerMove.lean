/-
Finger moves of one family of circles across another in a chart.
-/
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Finger moves

A finger move pushes a short arc of one circle `β j` along an arc `c`, leading from `β j` to a
circle of the other family, until it has crossed that circle.  The arc `c` and all that the move
touches lie in a chart onto the plane, in which `β j` is the line `y = 0`, the family `α` is the
line `y = 1` and `c` is the segment from `(0, 0)` to `(0, 1)`; the new circle replaces the line
`y = 0` by the graph of a fixed function that vanishes far out and exceeds `1` exactly on
`(-1, 1)`.

## Main definitions

* `Export.IsFingerChart o α β X j c`: the chart `c` admits a finger move of the circle `β j`
  across the circles `α` that avoids the points `X`.
* `Export.IsFingerMove o α β X j c α' β'`: the chart is such a chart, and the second pair is the
  first after the finger move of `β j` in it.
-/

open Set Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace Export

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {ι κ : Type*}

/-- The chart `c` is an *admissible chart for a finger move* of the circle `β j` across the
circles `α` avoiding the marked points `X`: a positive smooth chart onto the whole plane, free of
the marked points, in which the circle `β j` is the line `y = 0`, no other circle of `β` appears,
and the circles `α` are exactly the line `y = 1`.  The arc along which `β j` is pushed is the
preimage of the segment from `(0, 0)` to `(0, 1)`.

See more: sarkar-wang-algorithm-heegaard-floer p.9
Convention: the path of the move is the segment between the two lines of such a chart, so one move crosses one arc once. -/
structure IsFingerChart (o : Manifold.Orientation (𝓡 2) S) (α : ι → Circle → S)
    (β : κ → Circle → S) (X : Set S) (j : κ)
    (c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))) : Prop where
  /-- The chart is smooth. -/
  mem_maximalAtlas : c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S
  /-- The chart is positive. -/
  preservesAt : ∀ x ∈ c.source, o.PreservesAt (Manifold.Orientation.euclidean 2) c x
  /-- The chart is onto the plane. -/
  target_eq : c.target = univ
  /-- No marked point is in the chart. -/
  disjoint : Disjoint c.source X
  /-- In the chart the circles `α` are the line `y = 1`. -/
  mem_alpha_iff : ∀ x ∈ c.source, x ∈ circleSet α ↔ c x 1 = 1
  /-- In the chart the circle `β j` is the line `y = 0`, and no other circle of `β` appears. -/
  mem_beta_iff : ∀ x ∈ c.source, ∀ i, x ∈ range (β i) ↔ i = j ∧ c x 1 = 0

/-- The height of the finger over the abscissa `x`: it is `2 - x²` for `x² ≤ 36/25` and `0` for
`x² ≥ 49/25`. -/
def fingerHeight (x : ℝ) : ℝ :=
  (2 - x ^ 2) * Real.smoothTransition ((49 / 25 - x ^ 2) / (13 / 25))

/-- The circles `α'`, `β'` are the *result of the finger move* of the circle `β j` in the chart `c`
of the circles `α`, `β`: the chart is admissible for the move; the circles `α` and all circles of
`β` but `β j` are kept; the new `j`th circle is `β j` with its line in the chart, on which it
starts, replaced by the graph of the finger.

See more: sarkar-wang-algorithm-heegaard-floer p.9
Convention: one fixed profile is used, (2 - x²) times a smooth cut-off; only the images of the circles matter. -/
structure IsFingerMove (o : Manifold.Orientation (𝓡 2) S) (α : ι → Circle → S)
    (β : κ → Circle → S) (X : Set S) (j : κ)
    (c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))) (α' : ι → Circle → S)
    (β' : κ → Circle → S) : Prop extends IsFingerChart o α β X j c where
  /-- The circles `α` are kept. -/
  range_alpha : ∀ i, range (α' i) = range (α i)
  /-- The circles of `β` other than the moved one are kept. -/
  range_beta : ∀ i, i ≠ j → range (β' i) = range (β i)
  /-- The moved circle is the old one outside the chart and the graph of the finger inside. -/
  range_moved : range (β' j) =
    range (β j) \ c.source ∪ c.symm '' {q | q 1 = fingerHeight (q 0)}

end Export
