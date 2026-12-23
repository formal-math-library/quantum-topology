/-
Rasmussen's invariant of a knot of the three-sphere.
-/
import Canon.Diagram.Presents
import Canon.Khovanov.Rasmussen
import Canon.Lemmas.Diagram.ExistsCode

/-!
# Rasmussen's invariant of a knot

The Lee homology of an oriented diagram of a knot, with rational coefficients, is filtered by
the `q`-grading: a nonzero class has the grading `i` when it lies in the `i`-th term of the
filtration and not in the next one.  The gradings lie between two odd numbers `s_min` and
`s_max = s_min + 2`, and Rasmussen's invariant of the diagram is `s = s_max - 1`.  Every knot of
the three-sphere has an oriented diagram, and the invariant is the same for all of them, so it
is a number attached to the knot.

## Main definition

* `Knot.rasmussenInvariant K`: Rasmussen's invariant `s(K)` of the knot `K`.
-/

open scoped Manifold

namespace Knot

/-- Rasmussen's invariant `s(K)` of a knot `K` of the three-sphere: the number `s = s_max - 1`
of an oriented diagram `D` of `K`.  Here `s_max` is the greatest grading of a nonzero class of
the Lee homology of `D`, with rational coefficients, and a class `x` has the grading `i` when it
lies in the `i`-th term of the filtration of Lee homology induced by the `q`-grading of Lee's
complex and not in the `(i + 1)`-st term.

See more: rasmussen-slice-genus p.6
See more: rasmussen-slice-genus p.6
Convention: an oriented diagram code of the knot is chosen (every knot has one; all give the same number); the filtration decreases: term `i` is spanned by classes of cycles of `q`-grading at least `i`; the gradings of a knot diagram form a non-empty bounded set, so `sSup` is their maximum, not its default `0`. -/
noncomputable def rasmussenInvariant
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : ℤ :=
  have h : ∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K :=
    Diagram.PD.exists_isDiagramOfSphere_link K
  sSup {i | ∃ x : KhovanovB.LeeHomology h.choose, x ≠ 0 ∧
    x ∈ KhovanovB.leeFiltration h.choose h.choose_spec.choose i ∧
    x ∉ KhovanovB.leeFiltration h.choose h.choose_spec.choose (i + 1)} - 1

end Knot
