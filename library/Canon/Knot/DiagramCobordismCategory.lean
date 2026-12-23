/-
The category of based oriented link diagrams and embedded cobordisms up to isotopy.
-/
import Canon.Knot.CobordismCategory
import Canon.Diagram.Projection
import Mathlib.CategoryTheory.InducedCategory

/-!
# Link diagrams and embedded cobordisms up to isotopy

The last coordinate of `ℝ³ × [0, 1]` is the time, and `ℝ³` is projected to the plane along the
vertical direction.  A link whose vertical projection is a link diagram is drawn by that diagram,
and a surface in `ℝ³ × [0, 1]` from one such link to another is a cobordism between the two
diagrams.  These cobordisms, up to isotopy relative to the boundary, are the morphisms of a
category of link diagrams, which receives the invariants of link cobordisms that are computed
from diagrams.  Its diagrams are based: one crossing is starred.

## Main definitions

* `Knot.BasedLinkDiagram`: an oriented based link diagram, kept with a link above it.
* `Knot.DiagramCob`: the category of oriented based link diagrams and embedded cobordisms up to
  isotopy.
-/

open scoped Manifold

namespace Knot

/-- An oriented based link diagram in the plane: a plane diagram with `n` components, each
directed by its parametrization, with one of its crossings starred.  A diagram with crossings has
a starred crossing; a diagram without crossings, as the empty diagram with `n = 0`, has none.
The diagram is kept together with a link of `ℝ³` that it draws: `diagram` is the vertical
projection of `link`.

See more: bar-natan-tangles-cobordisms p.29
Convention: a diagram is kept with a link of `ℝ³` above it, the link that cobordisms between diagrams join; the star is a point of the plane that is a crossing, and a diagram without crossings is based with no star. -/
structure BasedLinkDiagram where
  /-- The number of components. -/
  n : ℕ
  /-- The link of `ℝ³` that the diagram draws. -/
  link : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n
  /-- The link diagram in the plane. -/
  diagram : Diagram.PlaneDiagram n
  /-- The diagram is the vertical projection of the link. -/
  isProjectionOf : diagram.IsProjectionOf link
  /-- The starred crossing, if there is one. -/
  star : Option diagram.crossings
  /-- A diagram with no starred crossing has no crossing. -/
  crossings_eq_empty : star = none → diagram.crossings = ∅

/-- The link above a based link diagram, as an object of the category of link cobordisms. -/
def BasedLinkDiagram.toLinkCob (D : BasedLinkDiagram) : LinkCob := ⟨D.n, D.link⟩

/-- The category of oriented based link diagrams and embedded cobordisms up to isotopy.

* An object is an oriented based link diagram in the plane.
* A morphism from `D` to `D'` is a class of oriented link cobordisms in `ℝ³ × [0, 1]` from the
  link of `D` to the link of `D'`: two such surfaces are the same morphism as soon as one is
  carried to the other by an isotopy of `ℝ³ × [0, 1]` that fixes the boundary.
* Identities and composites are those of link cobordisms: the class of the product cobordism,
  and the class of the stack of two representatives.

It is the category induced from `Knot.LinkCob`, the category of oriented links and link
cobordisms up to isotopy, along the function that takes a diagram to its link.  The star of a
diagram plays no role in the morphisms.

See more: bar-natan-tangles-cobordisms p.29
See more: bar-natan-tangles-cobordisms p.32
See more: bar-natan-tangles-cobordisms p.55
See more: bar-natan-tangles-cobordisms p.29
Convention: the cobordisms between two diagrams are the link cobordisms between the links kept above them; no condition of general position is put on the surfaces, which are taken up to isotopy relative to the boundary. -/
noncomputable def DiagramCob : CategoryTheory.Cat.{0, 0} :=
  CategoryTheory.Cat.of (CategoryTheory.InducedCategory LinkCob BasedLinkDiagram.toLinkCob)

end Knot
