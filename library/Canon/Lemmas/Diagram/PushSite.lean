/-
A straight segment across a face between two arcs of a plane diagram.
-/
import Canon.Diagram.Presents
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Sites for pushing one arc over another

Let a code be marked on a plane diagram and let `x` and `e` be two of its darts.  The walk from
`x` has the face of `x` on its right, for one step around a face goes along the arc and then
counterclockwise.  A push site for `x` and `e` is a straight segment that leaves the arc of `x` to
the right of this walk, meets the diagram nowhere, and reaches the arc of `e` from the right of
the walk from `e`; along it the one arc can be pushed over the other.

## Main definitions

* `Diagram.PlaneDiagram.IsPushSite`: the segment.
-/

namespace Diagram

namespace PlaneDiagram

open Set

variable {k : ℕ}

/-- The segment from the parameter `s` on the arc of the dart `x` to the parameter `t` on the arc
of the dart `e` lies off the diagram and leaves both arcs to the right of the walks from the two
darts. -/
structure IsPushSite (D : PlaneDiagram k) {P : PD} (o : P.Orientation)
    (comp : P.Dart → Fin k) (par : P.Dart → ℝ) (x e : P.Dart) (s t : ℝ) : Prop where
  /-- `s` lies on the arc of `x`, before its next crossing. -/
  mem_start : ∃ δ > 0, s = par x + (if o.out x then 1 else -1) * δ ∧
    ∀ θ ∈ Ioc 0 δ, D (comp x) (par x + (if o.out x then 1 else -1) * θ) ∉ D.crossings
  /-- `t` lies on the arc of `e`, before its next crossing. -/
  mem_stop : ∃ δ > 0, t = par e + (if o.out e then 1 else -1) * δ ∧
    ∀ θ ∈ Ioc 0 δ, D (comp e) (par e + (if o.out e then 1 else -1) * θ) ∉ D.crossings
  /-- The open segment misses the diagram. -/
  off : ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ l v,
    D l v ≠ AffineMap.lineMap (D (comp x) s) (D (comp e) t) θ
  /-- The segment leaves the arc of `x` to the right of the walk from `x`. -/
  right_start : 0 < (if o.out x then 1 else -1) *
    planeDet (D (comp e) t - D (comp x) s) (deriv (D (comp x)) s)
  /-- The segment reaches the arc of `e` from the right of the walk from `e`. -/
  right_stop : (if o.out e then 1 else -1) *
    planeDet (D (comp e) t - D (comp x) s) (deriv (D (comp e)) t) < 0

end PlaneDiagram

end Diagram
