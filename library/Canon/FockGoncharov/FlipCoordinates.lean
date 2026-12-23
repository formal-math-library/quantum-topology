import Canon.FockGoncharov.Flip
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The transition map of a flip on the graph coordinates of Teichmüller space

A trivalent ribbon graph `Γ` on a surface gives global coordinates on the Teichmüller space of
the surface: one real number for every edge of `Γ`. Two such graphs are joined by flips, and the
coordinates of the two graphs of a flip are related by an explicit map, built from the function
`φ(z) = log (e ^ z + 1)`. Every change of coordinates is a composition of these maps.

## Main definitions

* `FockGoncharov.flipShift`: the function `φ(z) = log (e ^ z + 1)`.
* `FockGoncharov.TrivalentRibbonGraph.flipCoordinates`: the transition map of the flip at an
  edge, from the coordinates of `Γ` to the coordinates of `Γ.flip k`.
-/

namespace FockGoncharov

/-- The function `φ(z) = log (e ^ z + 1)` of the transition maps of flips. -/
noncomputable def flipShift (z : ℝ) : ℝ :=
  Real.log (Real.exp z + 1)

namespace TrivalentRibbonGraph

variable {E : Type*} [DecidableEq E]

/-- The transition map of the flip of the trivalent ribbon graph `Γ` at the edge `k`, on the
coordinates that assign a real number to every edge: it sends the numbers `x` relative to `Γ` to
the numbers relative to `Γ.flip k`. Write `z = x k` and `φ(z) = log (e ^ z + 1)`.

Draw the two vertices of `k` in the plane, with the orientation of the surface counterclockwise
and `k` vertical. At the upper vertex the edge ends are, counterclockwise, the end of `k`, then
`b` (upper right), then `a` (upper left); at the lower vertex they are the end of `k`, then `d`
(lower left), then `c` (lower right). So `b` and `d` are the ends `Γ.rot (k, false)` and
`Γ.rot (k, true)` that follow an end of `k` in the cyclic order, and `a` and `c` are the ends
`Γ.rot (Γ.rot (k, false))` and `Γ.rot (Γ.rot (k, true))` that precede one.

The edge `k` receives `-z`. Every other edge receives its old number, plus `φ(z)` for each of
its ends among `a`, `c`, minus `φ(-z)` for each of its ends among `b`, `d`. When the five edges
are different these are the numbers `a + φ(z)`, `c + φ(z)`, `b - φ(-z)` and `d - φ(-z)`; an edge
with two of the four ends, as on a torus with one hole, receives both increments; an edge with
none of them keeps its number. At a loop, which cannot be flipped, nothing changes.

See more: chekhov-fock-quantum-teichmuller p.7
Convention: the cyclic order `Γ.rot` at a vertex is counterclockwise for the orientation of the surface, as in the picture of the source drawn with that orientation; a loop is not flipped (`Γ.flip k` is `Γ` there) and its transition map is the identity. -/
noncomputable def flipCoordinates (Γ : TrivalentRibbonGraph E) (k : E) (x : E → ℝ) : E → ℝ :=
  if Γ.IsLoop k then x
  else fun e =>
    if e = k then -x k
    else x e +
        ((if (Γ.rot (k, false)).1 = e then flipShift (x k) else 0) +
          (if (Γ.rot (k, true)).1 = e then flipShift (x k) else 0)) -
        ((if (Γ.rot (Γ.rot (k, false))).1 = e then flipShift (-x k) else 0) +
          (if (Γ.rot (Γ.rot (k, true))).1 = e then flipShift (-x k) else 0))

end TrivalentRibbonGraph

end FockGoncharov
