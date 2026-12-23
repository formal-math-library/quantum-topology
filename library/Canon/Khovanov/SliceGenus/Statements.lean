/-
Rasmussen's bound on the slice genus: statement.
-/
import Canon.Khovanov.Rasmussen
import Canon.Knot.Slice
import Canon.Diagram.Presents

/-!
# Rasmussen's bound on the slice genus

Rasmussen's invariant `s` of a knot in the 3-sphere, read off any oriented diagram of the knot,
bounds the slice genus from below: `|s(K)| ≤ 2 g*(K)`.
-/

open scoped Manifold

namespace KhovanovB

/-- **Rasmussen's slice genus bound** (Rasmussen, Theorem 1).  Let `K` be a knot in the 3-sphere
and `(D, o)` an oriented diagram of `K`, so that Rasmussen's invariant of the diagram is the
invariant `s(K)` of the knot.  Then `|s(K)| ≤ 2 g*(K)`, where `g*(K)` is the slice genus of `K`.

Catalogue: qt-thm-rasmussen-s-slice-genus-bound
First proved or stated (we believe): Rasmussen (2010), Khovanov homology and the slice genus. -/
theorem abs_rasmussenS_le_two_mul_sliceGenus
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o K) :
    |rasmussenS D o| ≤ 2 * (Knot.sliceGenus K : ℤ) :=
  sorry

end KhovanovB
