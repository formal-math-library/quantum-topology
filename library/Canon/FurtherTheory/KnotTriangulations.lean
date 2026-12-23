import Canon.QuantumTeichmuller.OrderedTriangulation

/-!
# Triangulations of the knots `4₁` and `5₂`

The ordered triangulations on which the partition function of the Teichmüller TQFT is computed for
the first two hyperbolic knots.  An H-triangulation arises from an ideal triangulation of the
complement by opening one face and inserting a tetrahedron whose first two sides are glued to each
other: the edge that joins the last two vertices of that tetrahedron is the knot.

## Main definitions

* `FurtherTheory.figureEightHTriangulation`: the one-vertex H-triangulation of the 3-sphere with
  the figure-eight knot, by three tetrahedra.
* `FurtherTheory.fiveTwoTriangulation`: the ideal triangulation of the complement of `5₂`, by three
  tetrahedra.
* `FurtherTheory.fiveTwoHTriangulation`: the one-vertex H-triangulation of the 3-sphere with `5₂`,
  by four tetrahedra.
-/

open QuantumTeichmuller

namespace FurtherTheory

/-- The **one-vertex H-triangulation of the 3-sphere with the figure-eight knot**, by the central
tetrahedron `0`, the left one `1` and the right one `2`, of signs `1`, `1` and `-1`.  The central
tetrahedron has its sides opposite to the vertices `0` and `1` glued to each other, that opposite
to `2` glued to the side `1` of the left tetrahedron and that opposite to `3` to the side `3` of
the right one.  The sides `0`, `2`, `3` of the left tetrahedron are glued to the sides `2`, `0`,
`1` of the right one.  The knot is the edge from `2` to `3` of the central tetrahedron.

See more: andersen-kashaev-tqft-quantum-teichmuller p.27
See more: andersen-kashaev-tqft-quantum-teichmuller p.24
Convention: the edge that is the knot, from `2` to `3` of the central tetrahedron, is not part of the data; the sides of the left tetrahedron of the diagram are read from top to bottom and those of the right one from bottom to top, as in the integral for `f_X`. -/
def figureEightHTriangulation : OrderedTriangulation where
  Tet := Fin 3
  sign := ![1, 1, -1]
  partner s := ![![(0, 1), (0, 0), (1, 1), (2, 3)], ![(2, 2), (0, 2), (2, 0), (2, 1)],
    ![(1, 2), (1, 3), (1, 0), (0, 3)]] s.1 s.2
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by decide

/-- The **ideal triangulation of the complement of the knot `5₂`**, by the left tetrahedron `0`,
the right one `1` and the top one `2`, all positive.  The sides `0`, `1`, `2`, `3` of the left
tetrahedron are glued to the sides `3`, `2` of the top one and `3`, `0` of the right one, and the
sides `1`, `2` of the right tetrahedron to the sides `0`, `1` of the top one.

See more: andersen-kashaev-tqft-quantum-teichmuller p.27
See more: andersen-kashaev-tqft-quantum-teichmuller p.24
Convention: the sides of the top tetrahedron of the diagram are read from right to left, as in the integral for `f_X`; tetrahedra are counted from `0`. -/
def fiveTwoTriangulation : OrderedTriangulation where
  Tet := Fin 3
  sign _ := 1
  partner s := ![![(2, 3), (2, 2), (1, 3), (1, 0)], ![(0, 3), (2, 0), (2, 1), (0, 2)],
    ![(1, 1), (1, 2), (0, 1), (0, 0)]] s.1 s.2
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by decide

/-- The **one-vertex H-triangulation of the 3-sphere with the knot `5₂`**, by the central
tetrahedron `0`, which is negative, and the left, right and top ones `1`, `2`, `3`, which are
positive.  The central tetrahedron has its sides opposite to the vertices `0` and `1` glued to each
other and those opposite to `2` and `3` glued to the side `0` of the right tetrahedron and to the
side `3` of the left one.  The other sides are glued as in the ideal triangulation
`FurtherTheory.fiveTwoTriangulation`.  The knot is the edge from `2` to `3` of the central
tetrahedron.

See more: andersen-kashaev-tqft-quantum-teichmuller p.28
See more: andersen-kashaev-tqft-quantum-teichmuller p.24
Convention: the edge that is the knot, from `2` to `3` of the central tetrahedron, is not part of the data; the sides of the central and of the top tetrahedron of the diagram are read from right to left. -/
def fiveTwoHTriangulation : OrderedTriangulation where
  Tet := Fin 4
  sign := ![-1, 1, 1, 1]
  partner s := ![![(0, 1), (0, 0), (2, 0), (1, 3)], ![(3, 3), (3, 2), (2, 3), (0, 3)],
    ![(0, 2), (3, 0), (3, 1), (1, 2)], ![(2, 1), (2, 2), (1, 1), (1, 0)]] s.1 s.2
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by decide

end FurtherTheory
