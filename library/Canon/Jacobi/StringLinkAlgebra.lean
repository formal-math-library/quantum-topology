import Canon.Jacobi.Stack
import Canon.Lemmas.Jacobi.StackLaws
import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# The algebra of closed Jacobi diagrams for string links

The skeleton of a string link on `n` strands consists of `n` oriented intervals, each of which
runs from a point of the top boundary to the point of the bottom boundary below it. The bottom
of this skeleton is its top, so two Jacobi diagrams on it can be placed one above the other, and
the result is again a diagram on the same skeleton. This product makes the space of closed
Jacobi diagrams on the skeleton, modulo the STU relations, an algebra.

## Main definitions

* `Jacobi.stringLinkAlgebra k n`: the algebra of closed Jacobi diagrams for string links on `n`
  strands over the ring `k`.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

/-- The `n` strands of the skeleton of a string link, numbered from left to right from `0` to
`n - 1`. -/
abbrev StringLinkStrand (n : ℕ) : Type :=
  Fin n

/-- The kinds of the sites of a diagram on the skeleton of a string link on `n` strands: the
sites are the strands, and each of them is an oriented interval, along which the legs are ordered
and subject to the STU relations. -/
def stringLinkKinds (n : ℕ) : StringLinkStrand n → SiteKind :=
  fun _ => SiteKind.interval

theorem stringLinkKinds_free (n : ℕ) :
    ∀ s, stringLinkKinds n s = SiteKind.interval ∨ stringLinkKinds n s = SiteKind.asterisk :=
  fun _ => by
    unfold stringLinkKinds
    decide

variable (k : Type*) [CommRing k] (n : ℕ)

/-- The ring of closed Jacobi diagrams on the skeleton of a string link on `n` strands: the
product of the classes of two diagrams is the class of the first diagram placed above the second,
on every strand of which the legs of the first come before the legs of the second, and the unit
is the class of the empty diagram. -/
instance stringLinkRing : Ring (TangleSpace k (stringLinkKinds n)) :=
  { (inferInstance : AddCommGroup (TangleSpace k (stringLinkKinds n))) with
    mul := fun a b => stack k (stringLinkKinds n) (stringLinkKinds_free n) a b
    one := of k (stringLinkKinds n) (empty _)
    left_distrib := fun a b c => map_add _ b c
    right_distrib := fun a b c => LinearMap.map_add₂ _ a b c
    zero_mul := fun a => LinearMap.map_zero₂ _ a
    mul_zero := fun a => map_zero _
    mul_assoc := fun a b c => stack_assoc k _ _ a b c
    one_mul := fun a => stack_empty_left k _ _ a
    mul_one := fun a => stack_empty_right k _ _ a }

/-- The product of closed Jacobi diagrams on the skeleton of a string link is bilinear over the
ring of scalars. -/
instance stringLinkScalars : Algebra k (TangleSpace k (stringLinkKinds n)) :=
  Algebra.ofModule (fun r a b => LinearMap.map_smul₂ _ r a b) (fun r _ b => map_smul _ r b)

/-- The algebra of closed Jacobi diagrams for string links on `n` strands, over the ring `k`.
The skeleton `X` consists of `n` disjoint oriented intervals, the strands: the strand `i` runs
from the `i`-th point of the top boundary to the `i`-th point of the bottom boundary, the points
of both boundaries being numbered from left to right. So the bottom of `X` is its top, and `X`
placed above itself is `X` again.

A closed Jacobi diagram with skeleton `X` is a uni-trivalent graph that contains `X`, with a
cyclic order of the half-edges at every vertex outside `X`, whose only univalent vertices are the
end points of the strands and every connected component of which contains a strand. It is given
as a diagram `Jacobi.TangleDiagram` on the strands `Jacobi.StringLinkStrand n` as sites: the
graph without the skeleton, whose legs are the vertices on the strands, listed on each strand in
the order in which they are met from its top point to its bottom point.

As a module, the algebra is the space `C(X)` of these diagrams modulo the STU relations, the
space `Jacobi.TangleSpace` on `n` intervals: two diagrams have the same class when a bijection
of their vertices carries the edges, the cyclic orders and the lists of legs on the strands of
the first to those of the second. The product of the classes of two diagrams `D` and `E` is the
class of `D` placed above `E`: the graph is the disjoint union of the two graphs and, on every
strand, the legs of `D` are followed by the legs of `E` (`Jacobi.TangleSpace.stack`). The unit is
the class of the diagram without vertices.

See more: cdm-vassiliev-book p.158
See more: cdm-vassiliev-book p.158
Convention: the strands are `0` to `n - 1`, oriented from top to bottom; `n = 0` is allowed and gives the scalars; any commutative ring; the algebra is an object of the category of algebras over `k`. AS and IHX are imposed together with STU, from which they follow as in Lemmas 5.2.5, 5.2.6 of the book. -/
abbrev stringLinkAlgebra : AlgCat k :=
  AlgCat.of k (TangleSpace k (stringLinkKinds n))

end Jacobi

end
