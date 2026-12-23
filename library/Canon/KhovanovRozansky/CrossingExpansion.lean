import Canon.KhovanovRozansky.LinkResolution
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The resolutions of a crossing and the exponent of a resolution of a link diagram

The polynomial `Pₙ` of an oriented link is computed from a diagram by writing every crossing as a
combination of two planar pictures with coefficients `± qᵏ`: the oriented resolution `Γ⁰` and the
resolution `Γ¹` with a wide edge.  Choosing one of the two pictures at every crossing gives a
resolution `Γ` of the diagram, a planar graph, and the exponents of `q` of the chosen pictures
add up to the exponent `α(Γ)` with which `Γ` enters the polynomial.

## Main definitions

* `KhovanovRozansky.crossingResolution`: the two coefficients `q¹⁻ⁿ`, `-q⁻ⁿ` of the resolution of
  a positive crossing, and the two coefficients `qⁿ⁻¹`, `-qⁿ` of that of a negative crossing.
* `KhovanovRozansky.crossingExpansion`: the combination `q¹⁻ⁿ Γ⁰ - q⁻ⁿ Γ¹` of the two pictures
  at a positive crossing of a diagram, and the combination `qⁿ⁻¹ Γ⁰ - qⁿ Γ¹` at a negative one.
* `KhovanovRozansky.diagramResolutionExponent`: the exponent `α(Γ)` of a resolution of a diagram.
-/

namespace KhovanovRozansky

/-- The local exponent of a resolution of a crossing, the power of `q` with which the resolution
enters the expansion of the crossing: `1 - n` for the oriented resolution and `-n` for the
resolution with a wide edge at a positive crossing, `n - 1` and `n` at a negative crossing. -/
def localExponent (n : ℕ) (positive wide : Bool) : ℤ :=
  if positive then (if wide then -(n : ℤ) else 1 - n) else (if wide then (n : ℤ) else n - 1)

/-- The resolution, in the calculus of Murakami, Ohtsuki and Yamada, of a positive or of a
negative crossing, as a formal combination of the two pictures that can replace the crossing: the
oriented resolution `Γ⁰`, two arcs that follow the orientation, and the resolution `Γ¹`, in which
the two arriving strands merge into a wide edge that splits into the two leaving strands.  The
combination is given by its two coefficients in `ℤ[q, q⁻¹]`, that of `Γ⁰` at `false` and that of
`Γ¹` at `true`: a positive crossing is `q¹⁻ⁿ Γ⁰ - q⁻ⁿ Γ¹` and a negative crossing is
`qⁿ⁻¹ Γ⁰ - qⁿ Γ¹`.  The power of `q` at a picture is its local exponent.

See more: khovanov-rozansky-matrix-factorizations-i p.3
See more: khovanov-rozansky-matrix-factorizations-i p.4
See more: khovanov-rozansky-matrix-factorizations-i p.9
See more: khovanov-rozansky-matrix-factorizations-i p.3
Convention: the two pictures are indexed by `Bool`, `false` for the oriented resolution `Γ⁰` and `true` for the resolution `Γ¹` with a wide edge; `positive` tells whether the crossing is positive in the source's sense (its figure 45); `q` is `LaurentPolynomial.T 1`; any natural `n` is allowed. -/
noncomputable def crossingResolution (n : ℕ) (positive : Bool) : Bool → LaurentPolynomial ℤ :=
  fun wide => (if wide then -1 else 1) * LaurentPolynomial.T (localExponent n positive wide)

/-- The incidence data of the two planar pictures that can replace a crossing whose strands carry
the marks `x 0`, `x 1` where they leave the crossing and `x 2`, `x 3` where they arrive, with
`x 0` and `x 3` on one side and `x 1` and `x 2` on the other: a list of wide edges, each given by
the four marks around it, and a list of arcs, the pair `(i, j)` being an arc from the mark `j` to
the mark `i`.  For `wide = false` this is the oriented resolution `Γ⁰`, without wide edge and with
the two arcs from `x 3` to `x 0` and from `x 2` to `x 1`; for `wide = true` it is the resolution
`Γ¹`, without arcs and with one wide edge, which the strands through `x 3` and `x 2` enter and the
strands through `x 0` and `x 1` leave. -/
def crossingPicture {M : Type} (x : Fin 4 → M) (wide : Bool) : List (Fin 4 → M) × List (M × M) :=
  if wide then ([x], []) else ([], [(x 0, x 3), (x 1, x 2)])

/-- The resolution, in the calculus of Murakami, Ohtsuki and Yamada, of the crossing `c` of an
oriented link diagram `D`: the formal combination, with coefficients in `ℤ[q, q⁻¹]`, of the two
planar pictures that can be put in the place of the crossing.  The oriented resolution `Γ⁰` joins
each arriving strand to the leaving strand on its side, by two arcs; in the resolution `Γ¹` the
two arriving strands merge into a wide edge, which then splits into the two leaving strands.  A
positive crossing is `q¹⁻ⁿ Γ⁰ - q⁻ⁿ Γ¹` and a negative crossing is `qⁿ⁻¹ Γ⁰ - qⁿ Γ¹`: the power
of `q` at a picture is its local exponent, `KhovanovRozansky.localExponent`.

The pictures are recorded by their incidence data `KhovanovRozansky.crossingPicture`, in the
manner of `KhovanovRozansky.ClosedGraph`: the diagram carries one mark on every arc, and a picture
is the list of its wide edges, each with the four marks around it, together with the list of its
arcs between marks.  The crossings that Khovanov and Rozansky call positive are those of local
writhe `-1`.

See more: khovanov-rozansky-matrix-factorizations-i p.3
See more: khovanov-rozansky-matrix-factorizations-i p.4
See more: khovanov-rozansky-matrix-factorizations-i p.9
See more: khovanov-rozansky-matrix-factorizations-i p.3
See more: khovanov-rozansky-matrix-factorizations-i p.9
Convention: positive crossing as in the source's figure 45 and in `KhovanovRozansky.complex`: the strand from lower left to upper right passes behind, so local writhe `-1` for `Diagram.PD.sign`, opposite to the usual sign; a picture is its incidence data: wide edges as 4-tuples of marks, arcs as pairs (end, start); `q` is `LaurentPolynomial.T 1`; any natural `n` is allowed. -/
noncomputable def crossingExpansion (n : ℕ) (D : Diagram.PD) (o : D.Orientation)
    (c : D.Crossing) :
    (List (Fin 4 → D.Edge) × List (D.Edge × D.Edge)) →₀ LaurentPolynomial ℤ :=
  Finsupp.single (crossingPicture (resolutionMarks D o c) false)
      (LaurentPolynomial.T (localExponent n (decide (D.sign o c = -1)) false))
    - Finsupp.single (crossingPicture (resolutionMarks D o c) true)
      (LaurentPolynomial.T (localExponent n (decide (D.sign o c = -1)) true))

/-- The exponent `α(Γ)` of the resolution `Γ` of an oriented link diagram `D` chosen by `s`, that
is, of the planar graph `KhovanovRozansky.resolution D o s` in which a crossing `c` is replaced by
its oriented resolution `Γ⁰` if `s c` is false and by its resolution `Γ¹` with a wide edge if
`s c` is true: the sum, over the crossings of `D`, of the local exponents of the pictures chosen.
A positive crossing contributes `1 - n` where its oriented resolution is chosen and `-n` where
its wide edge is chosen; a negative crossing contributes `n - 1` and `n`.  The polynomial `Pₙ` of
the diagram is the sum of the polynomials of its resolutions `Γ` with the coefficients
`± q ^ α(Γ)`.  The crossings that Khovanov and Rozansky call positive are those of local writhe
`-1`.

See more: khovanov-rozansky-matrix-factorizations-i p.3
See more: khovanov-rozansky-matrix-factorizations-i p.4
See more: khovanov-rozansky-matrix-factorizations-i p.9
See more: khovanov-rozansky-matrix-factorizations-i p.4
Convention: positive crossing as in the source's figure 45 and in `KhovanovRozansky.complex`: the strand from lower left to upper right passes behind, so local writhe `-1` for `Diagram.PD.sign`; the source's signs are opposite to the usual ones, its `H₂(L)` being Khovanov homology of the mirror image; `s c` true: wide edge at `c`; any natural `n` is allowed. -/
def diagramResolutionExponent (n : ℕ) (D : Diagram.PD) (o : D.Orientation)
    (s : Fin D.numCrossings → Bool) : ℤ :=
  ∑ c, localExponent n (decide (D.sign o c = -1)) (s c)

end KhovanovRozansky
