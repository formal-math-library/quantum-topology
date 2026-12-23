/-
The closure of a bottom tangle diagram as a framed link in the 3-sphere.
-/
import Canon.Diagram.BottomTangle
import Canon.Diagram.Presents
import Canon.Diagram.Sliced
import Canon.Knot.IntFramed

/-!
# The closure link of a bottom tangle diagram

The closure of an `n`-component bottom tangle is the framed link with `n` numbered and directed
components obtained by joining the two end points of each component by an arc below the tangle.
For a bottom tangle given by a sliced word, this file says when a framed link in the 3-sphere is
that closure.

## Main definitions

* `Diagram.Sliced.closureDartEnd w n d`: the end of a crossing piece of the word at which the dart
  `d` of the code of the closed word sits.
* `Diagram.Sliced.IsClosureLink w n K`: the framed link `K` in the 3-sphere is the closure of the
  bottom tangle drawn by `w`.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace Sliced

/-- The end of a piece of the closed word at which a dart of its code sits: the dart `(c, i)` is
the end number `4 * c + i` in the list `Diagram.Sliced.dartEnds` of the ends of the crossings. -/
def closureDartEnd (w : List (List Elementary)) (n : ℕ) (d : (toPD (closure w n)).Dart) :
    ℕ × Bool × ℕ :=
  (dartEnds (closure w n)).getD (4 * d.1.val + d.2.val) (0, false, 0)

/-- The framed link `K` with `n` numbered and directed components in the 3-sphere is the closure
of the `n`-component bottom tangle drawn by the sliced word `w`, framed by its diagram.  In
detail: `w` is a diagram of an `n`-component bottom tangle; the framing of the `i`-th component of
`K` is the `i`-th diagonal entry of the linking matrix `Diagram.Sliced.bottomLinkingMatrix` of the
word, the sum of the signs of the crossings of the `i`-th component with itself; and the code
`Diagram.Sliced.toPD` of the closed word, with some direction `o`, is read off a plane diagram of a
link in `ℝ³` whose image in the 3-sphere is isotopic to the link of `K`, in such a way that every
dart on the `i`-th component of the tangle lies on the `i`-th curve of the plane diagram, and that
the direction of the curves is the direction of the components of the tangle, each of which runs
from its right end point to its left end point.

See more: habiro-le-unified-simple-lie p.19
Convention: a framing is an integer, the self-linking number of the component, as in `Knot.IntFramedLink`; the tangle carries the blackboard framing of its diagram, so that the framing of a component of the closure is the writhe of that component of the closed diagram. -/
def IsClosureLink (w : List (List Elementary)) (n : ℕ)
    (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  IsBottomTangle w n ∧ (∀ i : Fin n, K.framing i = bottomLinkingMatrix w n i i) ∧
    ∃ (o : (toPD (closure w n)).Orientation) (D : PlaneDiagram n)
      (comp : (toPD (closure w n)).Dart → Fin n) (par : (toPD (closure w n)).Dart → ℝ)
      (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      (toPD (closure w n)).IsMarking o D comp par ∧ D.IsDiagramOf L' ∧
        K.toLink.IsotopicB L'.toSphere ∧
        ∀ d : (toPD (closure w n)).Dart,
          (∀ i : Fin n,
            (closureDartEnd w n d ∈ bottomPath w i ∨
              closureDartEnd w n d ∈ (bottomPath w i).map (exit w)) → comp d = i) ∧
          (o.out d = true ↔ ∃ i : Fin n, closureDartEnd w n d ∈ bottomPath w i)

end Sliced

end Diagram
