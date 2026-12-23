/-
The reduced coloured Jones polynomials of a knot.
-/
import Canon.Braid.Closure
import Canon.ColoredJones.Braid

/-!
# The reduced coloured Jones polynomials of a knot

The coloured Jones function `J_K(n)` of a knot `K` with the framing `0` has the value `[n]` on
the unknot.  Its quotient `J'_K(n) = J_K(n) / [n]` by this value is the reduced, or normalised,
coloured Jones polynomial of `K`; it has the value `1` on the unknot.

## Main definition

* `ColoredJones.reduced K n`: the reduced coloured Jones polynomial `J'_K(n)` of an oriented
  knot `K` in `ℝ³`, a Laurent polynomial in `T = q^{1/4}` with integer coefficients.
-/

open scoped Manifold

open LaurentPolynomial

namespace ColoredJones

open Classical in
/-- The **reduced coloured Jones polynomial** `J'_K(n) = J_K(n) / [n]` of an oriented knot `K`
in `ℝ³`, taken with the framing `0`, for the colour `n`: a Laurent polynomial in `T = q^{1/4}`
with integer coefficients.  Here `J_K(n)` is the coloured Jones function of `K`, the invariant
of quantum `sl₂` in which `K` carries the irreducible representation of dimension `n`, with the
value `[n] = (v^n - v^{-n}) / (v - v⁻¹)`, `v = q^{1/2}`, on the unknot.  The knot is presented by
a braid: for a braid word `w` on `m` strands whose braid has the closure `K`, the polynomial
`ColoredJones.normalized n m w` is the exact quotient by `[n]` of the coloured Jones function of
the closed braid with the framing `0`.  Then `J'_K(n)` is the Laurent polynomial `P` such that
every braid word whose braid has the closure `K` has the normalised polynomial `P`.  The
sequence `n ↦ J'_K(n)` is the reduced coloured Jones polynomial of `K`.

See more: garoufalidis-le-q-holonomic p.12
See more: gukov-a-polynomial p.45
See more: garoufalidis-le-q-holonomic p.12
See more: gukov-a-polynomial p.45
Convention: `T = q^{1/4}` with the `q` of `ColoredJones.normalized`, for which the right-handed trefoil has `J'(2) = q + q³ - q⁴`; `K` is a smooth oriented knot in `ℝ³`, with the framing `0`; the colour `0`, outside the source's range, has the value `0`; the value is `0` if no unique `P` fits all braid words (never the case). -/
noncomputable def reduced
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) :
    ℤ[T;T⁻¹] :=
  if h : ∃! P : ℤ[T;T⁻¹], ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K → normalized n m w = P
  then h.choose else 0

end ColoredJones
