/-
Graded completions of the spaces of chord diagrams on circles.
-/
import Canon.ChordDiagram.Space
import Mathlib.LinearAlgebra.Pi

/-!
# Completed spaces of chord diagrams

The spaces of chord diagrams on `k` circles are graded by the number of chords.  Their graded
completions consist of the formal infinite sums `x₀ + x₁ + x₂ + ⋯` in which `x_d` is homogeneous
of degree `d`; this is where the Kontsevich integral of a link with `k` components takes its
values.

## Main definitions

* `ChordDiagram.Completed R k`: the completion of the space of unframed chord diagrams.
* `ChordDiagram.Space.Completed R k`: the completion of the space of framed chord diagrams.

Both are modules over `R`, with the operations taken term by term; `Completed.term x d` and
`Space.Completed.term x d` read off the term of degree `d`.  The connected sum, the algebra
structure for `k = 1` and rationality are in `Canon.ChordDiagram.Completion`.
-/

noncomputable section

namespace ChordDiagram

variable {k : ℕ}

/-- The graded completion of the space of unframed chord diagrams on `k` circles over `R`: the
formal infinite sums `x₀ + x₁ + x₂ + ⋯`, recorded as the sequence of their terms, in which the
term `x d` lies in the part of degree `d` of the space of chord diagrams modulo the four-term and
one-term relations.  It is a module over `R`: sums and multiples are taken term by term.

See more: cdm-vassiliev-book p.230
See more: cdm-vassiliev-book p.478
See more: chmutov-duzhin-kontsevich-integral p.2
Convention: a series is kept as the sequence of its terms, the term of degree `d` lying in the part of degree `d` of the space of unframed chord diagrams on `k` numbered oriented circles; coefficients in any commutative ring, the sources take a field of characteristic zero. -/
def Completed (R : Type*) [CommRing R] (k : ℕ) : Type _ :=
  (d : ℕ) → ReducedSpace.degree R k d
deriving AddCommGroup, Module R

/-- The graded completion of the space of framed chord diagrams on `k` circles over `R`: the
formal infinite sums `x₀ + x₁ + x₂ + ⋯`, recorded as the sequence of their terms, in which the
term `x d` lies in the part of degree `d` of the space of chord diagrams modulo the four-term
relations.  It is a module over `R`: sums and multiples are taken term by term.

See more: chmutov-duzhin-kontsevich-integral p.2
See more: le-murakami-universal-vk p.3
See more: cdm-vassiliev-book p.478
Convention: a series is kept as the sequence of its terms, the term of degree `d` lying in the part of degree `d` of the space of framed chord diagrams on `k` numbered oriented circles; coefficients in any commutative ring, the sources take a field of characteristic zero. -/
def Space.Completed (R : Type*) [CommRing R] (k : ℕ) : Type _ :=
  (d : ℕ) → Space.degree R k d
deriving AddCommGroup, Module R

variable {R : Type*} [CommRing R]

/-- The term of degree `d` of a series of unframed chord diagrams, as an element of the space of
unframed chord diagrams. -/
def Completed.term (x : Completed R k) (d : ℕ) : ReducedSpace R k :=
  x d

/-- The term of degree `d` of a series of framed chord diagrams, as an element of the space of
chord diagrams. -/
def Space.Completed.term (x : Space.Completed R k) (d : ℕ) : Space R k :=
  x d

end ChordDiagram

end
