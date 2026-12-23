/-
The Khovanov functor of a link diagram in one quantum degree.
-/
import Canon.Khovanov.BurnsideFunctor

/-!
# The Khovanov functor in a quantum degree

The Khovanov functor of Lawson, Lipshitz and Sarkar sends the cube of resolutions of an oriented
link diagram to the Burnside category.  Its correspondences only join Khovanov generators of the
same quantum grading, so it is the disjoint union of its parts in the single quantum degrees.
The part in the quantum degree `j` is what is realised as the Khovanov spectrum in that degree.

## Main definition

* `KhovanovB.IsKhovanovFunctor D o j F`: the functor `F` on the cube of the oriented diagram
  `(D, o)` is a Khovanov functor in the quantum degree `j`.
-/

namespace KhovanovB

open CategoryTheory

/-- The functor `F`, lax and strictly unitary, from the cube `2^n` of the oriented diagram
`(D, o)` with `n` crossings to the Burnside category is a *Khovanov functor in the quantum
degree `j`*, the functor `F^j_Kh` of the diagram.  Up to bijections of its sets this means:

* the set of `F` at a vertex `v` of the cube is the set of the Khovanov generators over `v`
  whose quantum grading is `j`, a generator over `v` being a labelling of the circles of the
  resolution at `v` by `x₊` and `x₋`;
* the correspondence of `F` along an edge from `u` to `v` of the cube has exactly one element
  over a pair `(x, y)` of generators when `x` occurs in the Khovanov differential of `y`, and no
  element otherwise;
* on a two-dimensional face of the cube that is a ladybug configuration, the bijection of `F`
  between the composites of the correspondences along the two ways round the face is the one
  given by the ladybug matching.

On the other faces two generators are joined, through each of the two intermediate vertices, by
at most one pair, so that the edges leave one bijection only.  The crossings are ordered by
their indices.  This is the case of one quantum degree of `KhovanovB.IsBurnsideFunctor`, which
takes a set of quantum degrees.

See more: standard textbooks
See more: lawson-lipshitz-sarkar-burnside p.65
Convention: the functor is named by its values on vertices, edges and ladybug faces, which fix it up to natural isomorphism, as a property of a functor on the cube; the quantum grading carries the shift by the numbers of positive and negative crossings, and the ladybug matching is that of the right pair. -/
def IsKhovanovFunctor (D : Diagram.PD) (o : D.Orientation) (j : ℤ)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}) : Prop :=
  IsBurnsideFunctor D o {j} F

end KhovanovB
