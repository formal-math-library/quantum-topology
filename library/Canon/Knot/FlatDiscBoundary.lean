/-
Circles that bound a flat disc.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# Circles bounding a flat disc

A topologically embedded disc of a 3-manifold is flat (bicollared) when it extends to an embedding
of the plane times the line onto an open set.  A knot of the 3-sphere with such a disc is
unknotted; a merely topological disc would admit wild knots.

## Main definition

* `Knot.BoundsFlatDisc C`: the set `C` is the boundary circle of a flat disc.
-/

open Topology

namespace Knot

/-- The subset `C` **bounds a flat disc**, that is an embedded disc without singularities: some
open embedding of `ℂ × ℝ` carries the unit circle of the plane `ℂ × {0}` onto `C`, so the image of
the closed unit disc of that plane is a disc with boundary `C` that has a product neighbourhood.
For a knot in the 3-sphere this says that it is unknotted.

See more: clay-rolfsen-ordered-groups p.57
Convention: discs are topological and flat, which is what nonsingular means in the smooth or piecewise linear setting, so that a knot bounding a disc is tame; the disc lies in an open copy of `ℂ × ℝ`, and the definition is stated for a subset of any space, meant to be a 3-manifold. -/
def BoundsFlatDisc {X : Type*} [TopologicalSpace X] (C : Set X) : Prop :=
  ∃ d : ℂ × ℝ → X, IsOpenEmbedding d ∧ d '' {p | ‖p.1‖ = 1 ∧ p.2 = 0} = C

end Knot
