import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Fintype.Basic

/-!
# Based Gauss diagrams

A based Gauss diagram is a Gauss diagram on one oriented circle with a basepoint. Up to
orientation-preserving homeomorphisms of the circle that fix the basepoint, all that is left of the
points of the diagram is the order in which they are met from the basepoint, so the points are
stored as the positions `0, …, 2n - 1`, and the diagram as the pairing of the positions, the
choice of the second point of each pair, and the signs.

## Main definitions

* `BasedGaussDiagram`: based Gauss diagrams, with any number of arrows.
-/

/-- A based Gauss diagram with `arrows` arrows: an oriented circle with a basepoint and `2 * arrows`
further points, grouped into ordered pairs, each pair with a sign `±1`. The points are numbered
`0, …, 2 * arrows - 1` in the order in which they are met along the circle from the basepoint.
The diagram records, for each point, the other point of its pair, whether it is the second point
of its pair (the head of the arrow), and the sign of its pair.

Two such diagrams that differ by an orientation-preserving homeomorphism of the circle fixing the
basepoint have the same record, and are equal here; the arrows themselves carry no numbering.

See more: cdm-vassiliev-book p.34 -/
@[ext]
structure BasedGaussDiagram where
  /-- The number of arrows. -/
  arrows : ℕ
  /-- The other point of the pair of a point. -/
  partner : Fin (2 * arrows) → Fin (2 * arrows)
  /-- Whether a point is the second point of its pair, the head of its arrow. -/
  isHead : Fin (2 * arrows) → Bool
  /-- The sign of the pair of a point. -/
  sign : Fin (2 * arrows) → ℤˣ
  /-- The partner of the partner of a point is the point. -/
  partner_partner : ∀ i, partner (partner i) = i
  /-- Of the two points of a pair, exactly one is the head. -/
  isHead_partner : ∀ i, isHead (partner i) = !isHead i
  /-- The two points of a pair have the same sign. -/
  sign_partner : ∀ i, sign (partner i) = sign i
