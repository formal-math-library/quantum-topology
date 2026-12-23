import Canon.ColoredJones.Braid

/-!
# The coloured Jones polynomial of a closed braid with its framing, divided by the unknot

The coloured Jones polynomial of a framed link depends on the framing.  For the closure of a
braid, framed by the plane in which the closed braid is drawn, Garoufalidis and Lê compute it as
the quantum trace of the braid, and they divide the polynomial of a knot with the framing `0` by
the quantum integer of the colour, its value on the unknot with the framing `0`.  This file
gives that quotient for a word in the braid generators with all strands coloured by the same
dimension, for every framing: the framing of the closed braid is kept.

## Main definitions

* `ColoredJones.framedNormalized N m w`: the coloured Jones polynomial of the framed link that
  is the closure of the word `w` with the blackboard framing, every component coloured by the
  `N`-dimensional representation, divided by its value on the unknot with the framing `0`.  The
  polynomial `ColoredJones.normalized N m w` is this one times the power of `T` that takes off
  the framing.
-/

open LaurentPolynomial

namespace ColoredJones

open Classical in
/-- The coloured Jones polynomial of the framed link that is the closure of a braid word with
the blackboard framing, all components coloured by the `N`-dimensional representation of quantum
`sl₂`, divided by its value on the unknot with the framing `0`.  Let `w` be a braid word on `m`
strands all of which carry the colour `N`.  The coloured Jones polynomial `J` of the closure of
`w`, a link framed by the plane in which the closed braid is drawn, is the quantum trace
`ColoredJones.framed N m w` of the word.  The unknot with the framing `0` is the
closure of the empty word on one strand; there `J` is the quantum integer
`[N] = (v^N - v^{-N}) / (v - v⁻¹)`.  The value is the quotient `J' = J / [N]`: the Laurent
polynomial `P` whose product with the polynomial of that unknot is the polynomial of the closure
of `w`.  The division is exact: for `N ≥ 1` and a word on at least one strand there is exactly
one such `P`, and it is `1` on the unknot with the framing `0`.

The framing is kept.  No power of `T` is taken off for the writhe of the closed braid: a
positive kink, a new strand with one crossing `(i, true)` of the two last strands, multiplies
the value by `T ^ (1 - N²)`, and a negative kink, with `(i, false)`, by `T ^ (N² - 1)`.  For a
link the value carries no correction by linking numbers.  For a word with exponent sum `0`
whose closure is a knot, a knot with the framing `0`, it is the polynomial `J'` of that knot.

For the colour `0` and a word on at least one strand every `P` is a quotient, and on no strand
the polynomial `1` of the empty link is a multiple of `[N]` for `N = 1` only; where there is no
unique quotient the value is `0`.

See more: garoufalidis-le-q-holonomic p.12
Convention: `T = q^{1/4}`; a positive kink `(i, true)` multiplies the value by `T^(1 - N²)`; `J_K` is the quantum trace of a braid word, one colour `N`, blackboard framing kept, also for links and framings other than 0; with no unique quotient (`N = 0`; no strand, `N ≠ 1`) the value is 0. -/
noncomputable def framedNormalized (N m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    LaurentPolynomial ℤ :=
  if h : ∃! P : LaurentPolynomial ℤ,
      framed N 1 [] * P = framed N m w then h.choose
  else 0

end ColoredJones
