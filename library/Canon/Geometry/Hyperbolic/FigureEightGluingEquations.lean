import Canon.Geometry.Hyperbolic.FigureEight
import Canon.Topology.ThreeManifold.TuraevViro.Coloring

/-!
# Shape parameters of the ideal triangulation of the figure-eight knot complement

The complement of the figure-eight knot is glued from two ideal tetrahedra by the face pairings
`FigureEightKnot.gluing`. When the two tetrahedra are realised in hyperbolic space, each of them
is described by three shape parameters, one for each pair of opposite edges, and the two
realisations fit together around the edges of the glued complex when the edge-gluing equations
hold. `FigureEightKnot.ShapedIdealTriangulation` is the triangulation with such parameters.
-/

open TuraevViro

namespace FigureEightKnot

/-- The place, `0`, `1` or `2` for the first, second or third, that the parameter attached to an
edge has in the triple of shape parameters of its tetrahedron. In the tetrahedron `0` the edges
`01` and `23` carry `z₁`, the edges `03` and `12` carry `z₂`, and the edges `02` and `13` carry
`z₃`. In the tetrahedron `1` the edges `03` and `12` carry `w₁`, the edges `02` and `13` carry
`w₂`, and the edges `01` and `23` carry `w₃`. -/
def edgeLabel : Fin 2 → TetrahedronEdge → Fin 3
  | 0, e =>
    if e.1 = s(0, 1) ∨ e.1 = s(2, 3) then 0 else if e.1 = s(0, 3) ∨ e.1 = s(1, 2) then 1 else 2
  | 1, e =>
    if e.1 = s(0, 3) ∨ e.1 = s(1, 2) then 0 else if e.1 = s(0, 2) ∨ e.1 = s(1, 3) then 1 else 2

open Classical in
/-- The ideal triangulation of the figure-eight knot complement with its shape parameters. The
two ideal tetrahedra `T`, the tetrahedron `0`, and `T′`, the tetrahedron `1`, have their faces
paired by `gluing`. `T` carries the shape parameters `(z₁, z₂, z₃) = shape 0` and `T′` carries
`(w₁, w₂, w₃) = shape 1`: complex numbers with positive imaginary part, attached to the pairs of
opposite edges as `edgeLabel` says, with `z₂ = 1 - 1/z₁`, `z₃ = 1 - 1/z₂`, `z₁ = 1 - 1/z₃`, and
the same for the `w`. The edge-gluing equations hold: for each edge of the glued complex, that
is, for each class of edges of the two tetrahedra under the face pairings, the product of the
parameters of the edges in the class is `1`.

See more: thurston-gt3m-notes p.61
See more: thurston-gt3m-notes p.62
See more: thurston-gt3m-notes p.62
Convention: the indices `0`, `1`, `2` of `shape t` stand for the subscripts `1`, `2`, `3`. -/
structure ShapedIdealTriangulation where
  /-- The shape parameters `(z₁, z₂, z₃)` of `T` and `(w₁, w₂, w₃)` of `T′`. -/
  shape : Fin 2 → Fin 3 → ℂ
  /-- The shape parameters have positive imaginary part. -/
  im_pos : ∀ t i, 0 < (shape t i).im
  /-- In each tetrahedron the parameter after `z` is `1 - 1/z`, cyclically. -/
  shape_succ : ∀ t i, shape t (i + 1) = 1 - 1 / shape t i
  /-- The edge-gluing equations. -/
  edge_prod : ∀ e : gluing.Edge,
    ∏ x ∈ Finset.univ.filter fun x : Fin 2 × TetrahedronEdge => Quot.mk gluing.EdgeGlued x = e,
      shape x.1 (edgeLabel x.1 x.2) = 1

end FigureEightKnot
