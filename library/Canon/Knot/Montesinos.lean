/-
Montesinos knots.
-/
import Canon.Diagram.Montesinos
import Canon.Diagram.Presents

/-!
# Montesinos knots

A Montesinos link is made of rational tangles placed in a row, followed by a band of horizontal
half twists, the row being closed up: it is the numerator closure of the sum of these tangles.
The rational tangle of a rational number is drawn here by the continued fraction of that number.
A Montesinos knot is a Montesinos link with exactly one component.

## Main definitions

* `Diagram.continuedFraction r`: the continued fraction of the rational number `r` whose entries
  all have the sign of `r`.
* `Diagram.montesinosOfRat e r`: the diagram of the Montesinos link `M(e; r₁, …, rₖ)`.
* `Knot.IsMontesinos K e r`: the knot `K` in the 3-sphere is the Montesinos knot
  `M(e; r₁, …, rₖ)`, the Montesinos link `M(e; r₁, …, rₖ)` when it has exactly one component.
-/

open scoped Manifold

namespace Diagram

/-- The first `n` partial quotients of the fraction `p / q` of two natural numbers, found by
division with remainder: the quotient of `p` by `q`, followed by the partial quotients of
`q / (p mod q)`; the list ends when the denominator is `0`. -/
def partialQuotients : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, p, q => if q = 0 then [] else (p / q) :: partialQuotients n q (p % q)

/-- The continued fraction `[a₀, a₁, …, aₘ]` of a rational number `r`, with
`r = a₀ + 1/(a₁ + 1/(… + 1/aₘ))`, all of whose entries have the sign of `r`: the partial
quotients of `|r|`, found by division with remainder from its numerator and its denominator,
with the sign of `r` put on each of them.  The continued fraction of an integer `a` is `[a]`. -/
def continuedFraction (r : ℚ) : List ℤ :=
  List.map (fun a : ℕ => if 0 ≤ r then (a : ℤ) else -(a : ℤ))
    (partialQuotients (r.den + 1) r.num.natAbs r.den)

/-- The diagram of the Montesinos link `M(e; r₁, …, rₖ)`: the numerator closure of the sum
`R(r₁) + ⋯ + R(rₖ) + R(e)`, where `R(rᵢ)` is the diagram of the rational tangle of the continued
fraction of `rᵢ` and `R(e)` is the horizontal band of `|e|` half twists, in which the overcrossing
strands have positive slope if `e > 0` and negative slope if `e < 0`. -/
def montesinosOfRat (e : ℤ) (r : List ℚ) : PD := closedRow (r.map continuedFraction ++ [[e]])

end Diagram

namespace Knot

/-- The knot `K` in the 3-sphere, a link with exactly one component, is the Montesinos knot
`M(e; r₁, …, rₖ)` of the integer `e` and the list `r = [r₁, …, rₖ]` of rational numbers: the list
is not empty, none of its entries is an integer, and the Montesinos link `M(e; r₁, …, rₖ)`, the
numerator closure of the sum `R(r₁) + ⋯ + R(rₖ) + R(e)`, has `K` as its only component: this
closure is a diagram of `K` for some direction of `K`.  Here the rational tangles `R(r₁)`, …,
`R(rₖ)` are placed in a row from left to right, followed by the band `R(e)` of `e` horizontal
half twists, and the closure joins the two top ends of the row, and its two bottom ends.  When
the closure has more than one component, no knot is `M(e; r₁, …, rₖ)`.

See more: standard textbooks
Convention: `R(r)` is drawn by the continued fraction of `r` whose entries all have the sign of `r`; a positive entry, and a positive `e` in the band `R(e)`, give crossings whose overcrossing strand has positive slope, so that `M(-1; -1/2)` and `M(0; -3/2)` are the left-handed trefoil. -/
def IsMontesinos (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (e : ℤ) (r : List ℚ) : Prop :=
  r ≠ [] ∧ (∀ x ∈ r, x.den ≠ 1) ∧
    ∃ o : (Diagram.montesinosOfRat e r).Orientation,
      (Diagram.montesinosOfRat e r).IsDiagramOfSphere o K

end Knot
