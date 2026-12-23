/-
Montesinos links with any number of components.
-/
import Canon.Knot.Montesinos

/-!
# Montesinos links

For an integer `e` and fractions `βⱼ/αⱼ` with `αⱼ ≥ 2`, the Montesinos link
`M(e; β₁/α₁, …, βₖ/αₖ)` is the unoriented link that closes up a row of rational tangles and a
band of `e` half twists.  Its standard diagram is `Diagram.montesinosOfRat`.  Here the number of
components is arbitrary; the case of one component is `Knot.IsMontesinos`.

## Main definition

* `Knot.IsMontesinosLink e r L`: the link `L` of the 3-sphere is, up to isotopy and forgetting
  directions, `M(e; r₁, …, rₖ)`.
-/

open scoped Manifold

namespace Knot

variable {n : ℕ}

/-- The link `L` of the 3-sphere, with any number `n` of components, is as an unoriented link the
Montesinos link `M(e; r₁, …, rₖ)` of the integer `e` and the list `r` of rational numbers
`rⱼ = βⱼ/αⱼ`: the list is not empty, every reduced denominator `αⱼ` is at least `2`, and for some
choice of directions the numerator closure of the row `R(r₁) + ⋯ + R(rₖ) + [e]` is a diagram of
`L`.  In the sum each tangle stands on the left of the next one, and the closure joins the two
outer top ends of the row and its two outer bottom ends.

See more: fkp-guts-surfaces-colored p.117
See more: standard textbooks
Convention: `R(βⱼ/αⱼ)` is drawn by the continued fraction whose entries all have the sign of the fraction, overcrossings of positive slope for positive entries and for positive `e`; the band `[e]` is written last in the row, a cyclic shift giving the same diagram on the 2-sphere; mirror images are kept apart. -/
def IsMontesinosLink (e : ℤ) (r : List ℚ)
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  r ≠ [] ∧ (∀ x ∈ r, 2 ≤ x.den) ∧
    ∃ o : (Diagram.montesinosOfRat e r).Orientation,
      (Diagram.montesinosOfRat e r).IsDiagramOfSphere o L

end Knot
