/-
A torus knot and its parallel on the torus.
-/
import Canon.Knot.LinkingNumber

/-!
# The framing of a torus knot by its torus

The framing number of the framing by the torus is the linking number of this pair.

## Main definitions

* `Knot.IsTorusParallelPair m n P`: the two components of `P` are the curve of type `(m, n)` on
  the standard torus and its parallel on that torus.
-/

open scoped Manifold

namespace Knot

/-- The link `P` consists of the torus knot `T(m, n)` on the torus with core radius `2` and tube
radius `1` about the vertical axis, the curve that goes `m` times around the axis and `n` times
around the tube and starts at the top, and of its parallel, which is pushed along the torus
halfway to the next strand.

See more: morton-manchon-geometrical-relations-plethysms p.15
Convention: the tube angle grows from the top of the tube towards the outside; said for `m ≥ 1` and `n` coprime to it, and otherwise no link is such a pair, the two curves not being disjoint simple closed curves. -/
def IsTorusParallelPair (m : ℕ) (n : ℤ) (P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) : Prop :=
  ∀ (i : Fin 2) (t : ℝ), P i t =
    !₂[(2 + Real.sin (n * t + (i : ℕ) * Real.pi / m)) * Real.cos (m * t),
      (2 + Real.sin (n * t + (i : ℕ) * Real.pi / m)) * Real.sin (m * t),
      Real.cos (n * t + (i : ℕ) * Real.pi / m)]

end Knot
