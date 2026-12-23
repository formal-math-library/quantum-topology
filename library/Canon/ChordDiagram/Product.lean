/-
Connected sums of chord diagrams on circles.
-/
import Canon.Lemmas.ChordDiagram.Splice

/-!
# Connected sums of chord diagrams

A chord diagram on one circle can be joined to a chord diagram on `k` circles along the `i`-th
circle: both circles are cut open at a point away from the chords and the two arcs are glued into
one circle, respecting the orientations.  Modulo the four-term relations the result does not
depend on the points where the circles are cut.  This gives the action of the space of chord
diagrams on one circle on the space of chord diagrams on `k` circles, and for `k = 1` the product
of chord diagrams.

## Main definitions

* `ChordDiagram.Space.connectedSum i`: the connected sum along the `i`-th circle, as a bilinear
  map on the spaces of chord diagrams.
* `ChordDiagram.ReducedSpace.connectedSum i`: the same on the spaces of unframed chord diagrams.

The values on diagrams, independence of the cuts and the algebraic identities are in
`Canon.Lemmas.ChordDiagram.Product`.
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable {k : ℕ} {R : Type*} [CommRing R]

/-- A Gauss code of a connected sum along the `i`-th circle, from a Gauss code `u` of the diagram
on one circle and a Gauss code `w` of the diagram on `k` circles: the chords of `u` get odd names
and those of `w` even names, and the word of `u` is put in front of the `i`-th word of `w`. -/
def sumWords (i : Fin k) (u : Fin 1 → List ℕ) (w : Fin k → List ℕ) : Fin k → List ℕ :=
  spliceWords (fun a => 2 * a + 1) (fun a => 2 * a) i u w

/-- The connected sum along the `i`-th circle: the action of the chord diagrams on one circle on
the chord diagrams on `k` circles, as a bilinear map modulo the four-term relations.  The class
of a diagram `A` on one circle and the class of a diagram `D` on `k` circles are sent to the
class of the diagram obtained by cutting the circle of `A` and the `i`-th circle of `D` open and
gluing them into one circle: on Gauss codes, the word of `A` is put in front of the `i`-th word
of `D`.  Modulo the four-term relations this does not depend on the Gauss codes used, so that
the map is induced on the quotients (`LinearMap.liftQ₂OrZero`, which would give zero otherwise).
For `k = 1` it is the product of chord diagrams on a circle.

See more: cdm-vassiliev-book p.159
See more: cdm-vassiliev-book p.106
See more: cdm-vassiliev-book p.268
Convention: on Gauss codes the word of the first diagram is put in front of the `i`-th word of the second; the class obtained depends neither on the Gauss codes nor on the points where the circles are cut, so the zero defaults (a rule not passing to the quotient, a non-code) are never taken. -/
def Space.connectedSum (i : Fin k) : Space R 1 →ₗ[R] Space R k →ₗ[R] Space R k :=
  LinearMap.liftQ₂OrZero (fourTerm R 1) (fourTerm R k)
    (Finsupp.lift ((OnCircles k →₀ R) →ₗ[R] Space R k) R (OnCircles 1) fun A =>
      Finsupp.lift (Space R k) R (OnCircles k) fun D =>
        A.lift fun u => D.lift fun w => Space.ofWords R (sumWords i u w))

/-- The connected sum along the `i`-th circle on unframed chord diagrams: the bilinear map from
chord diagrams on one circle and chord diagrams on `k` circles to chord diagrams on `k` circles,
all modulo the four-term and one-term relations, that sends the classes of two diagrams to the
class of the diagram obtained by cutting the circle of the first and the `i`-th circle of the
second open and gluing them into one circle.  It is induced on the quotients by the same rule
on Gauss codes as `ChordDiagram.Space.connectedSum`.

See more: le-murakami-universal-vk p.12
See more: cdm-vassiliev-book p.159
See more: cdm-vassiliev-book p.106
Convention: on Gauss codes the word of the first diagram is put in front of the `i`-th word of the second; the class obtained depends neither on the Gauss codes nor on the points where the circles are cut, so the zero defaults (a rule not passing to the quotient, a non-code) are never taken. -/
def ReducedSpace.connectedSum (i : Fin k) :
    ReducedSpace R 1 →ₗ[R] ReducedSpace R k →ₗ[R] ReducedSpace R k :=
  LinearMap.liftQ₂OrZero (fourTerm R 1 ⊔ oneTerm R 1) (fourTerm R k ⊔ oneTerm R k)
    (Finsupp.lift ((OnCircles k →₀ R) →ₗ[R] ReducedSpace R k) R (OnCircles 1) fun A =>
      Finsupp.lift (ReducedSpace R k) R (OnCircles k) fun D =>
        A.lift fun u => D.lift fun w => ReducedSpace.ofWords R (sumWords i u w))

end ChordDiagram

end
