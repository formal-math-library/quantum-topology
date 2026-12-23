/-
The flyping theorem.
-/
import Canon.Diagram.Flype
import Canon.Diagram.Alternating
import Canon.Diagram.Reduced
import Canon.Diagram.Presents
import Canon.Knot.PrimeLink

/-!
# The flyping theorem

Any two reduced alternating diagrams of a prime link are related by flypes (Tait's flyping
conjecture, proved by Menasco and Thistlethwaite).
-/

open scoped Manifold

namespace Diagram

namespace PD

/-- Let `L` be a prime link in the 3-sphere and let `D` and `D'` be two reduced alternating
diagrams of `L`.  Then `D` and `D'` are flype-related: one is obtained from the other by finitely
many flypes and isotopies of the sphere.

The link is not oriented: each diagram, with some direction, is a diagram of a link that agrees
with `L` up to the numbering and the directions of the components.

Catalogue: qt-thm-tait-flyping-theorem
First proved or stated (we believe): Menasco, Thistlethwaite (1993), The classification of alternating links. -/
theorem flypeRelated_of_isReduced_of_isAlternating {n : ℕ}
    (L K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hL : L.IsPrime) (hK : K.UnorientedEquivalent L) (hK' : K'.UnorientedEquivalent L)
    (D D' : PD) (o : D.Orientation) (o' : D'.Orientation)
    (hD : D.IsDiagramOfSphere o K) (hD' : D'.IsDiagramOfSphere o' K')
    (hr : D.IsReduced) (ha : D.IsAlternating) (hr' : D'.IsReduced) (ha' : D'.IsAlternating) :
    D.FlypeRelated D' :=
  sorry

end PD

end Diagram
