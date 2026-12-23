/-
The slice genus of torus knots: statement.
-/
import Canon.Knot.Slice
import Canon.Knot.Torus

/-!
# The slice genus of torus knots

The Milnor conjecture, a theorem of Kronheimer and Mrowka reproved by Rasmussen with Khovanov
homology, computes the slice genus of the torus knot `T(p, q)` for coprime positive `p` and `q`:
it is `(p - 1)(q - 1) / 2`, the genus of the Milnor fibre of the singularity `z₁^p = z₂^q`.
-/

namespace Knot

/-- **Milnor conjecture**.  For coprime positive integers `p` and `q`, the slice genus of the
torus knot `T(p, q)` is `(p - 1)(q - 1) / 2`.

Catalogue: qt-cor-milnor-conjecture
First proved or stated (we believe): Kronheimer, Mrowka (1993), Gauge theory for embedded surfaces I. -/
theorem sliceGenus_torusKnot (p q : ℤ) (hp : 0 < p) (hq : 0 < q) (h : Int.gcd p q = 1) :
    (sliceGenus (torusKnot p q h) : ℚ) = ((p : ℚ) - 1) * ((q : ℚ) - 1) / 2 :=
  sorry

end Knot
