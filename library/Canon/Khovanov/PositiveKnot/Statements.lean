/-
Rasmussen's invariant of a positive knot: statement.
-/
import Canon.Khovanov.Rasmussen
import Canon.Knot.Positive
import Canon.Knot.Seifert
import Canon.Knot.Slice
import Canon.Diagram.Presents

/-!
# Rasmussen's invariant of positive knots

For a positive knot, a knot with a diagram all of whose crossings are positive, Rasmussen's
invariant is twice the slice genus, and the slice genus is the genus.
-/

open scoped Manifold

namespace KhovanovB

/-- **Rasmussen's invariant is sharp for positive knots** (Rasmussen, Theorem 4).  Let `K` be a
positive knot in the 3-sphere and `(D, o)` an oriented diagram of `K`, so that Rasmussen's
invariant of the diagram is the invariant `s(K)` of the knot.  Then `s(K) = 2 g*(K) = 2 g(K)`,
where `g*(K)` is the slice genus of `K` and `g(K)` its genus.

Catalogue: qt-thm-s-is-sharp-for-positive-knots
First proved or stated (we believe): Rudolph (1999), Positive links are strongly quasipositive; Rasmussen (2010), Khovanov homology and the slice genus. -/
theorem rasmussenS_eq_two_mul_genus_of_isPositive
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsPositive K) (D : Diagram.PD) (o : D.Orientation)
    (hD : D.IsDiagramOfSphere o K) :
    rasmussenS D o = 2 * (Knot.sliceGenus K : ℤ) ∧
      2 * (Knot.sliceGenus K : ℤ) = 2 * (Knot.genus K : ℤ) :=
  sorry

end KhovanovB
