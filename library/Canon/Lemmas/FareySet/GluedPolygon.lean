/-
The triangle and the square cut by a diagonal as ideal triangulations of the spaces glued from
their faces, each of which is its own universal cover.
-/
import Canon.FareySet.IdealTriangulation
import Canon.Lemmas.FareySet.FiniteDisc
import Canon.Lemmas.FareySet.FiniteWitness

/-!
# The glued triangle and the glued square

The space glued from one ideal triangle, or from two ideal triangles along a side, is a disc
with three or four points removed from its boundary.  It is simply connected, so it is its own
universal cover, with the identity as covering map and a group of deck transformations with one
element; its cusps are the removed points, with the neighbourhood filters of
`Canon/Lemmas/Surface/IdealRealization/Cusp.lean`, and its Farey set is `Fin 3` or `Fin 4`: the
space is drawn in the disc with its cusps on the boundary circle in this cyclic order
(`Canon/Lemmas/FareySet/FiniteDisc.lean`).

This file records the triangulations of these two spaces by their faces as terms of
`FareySet.IdealTriangulation` over this marking, which is given in advance and not chosen:

* `FareySet.gluedTriangle`: the triangle with its three sides;
* `FareySet.gluedSquare`: the square with its four sides and its diagonal from `0` to `2`.
-/

namespace FareySet

open Filter Surface Surface.IdealRealization FiniteMarking

/-- The triangle with its three sides, as an ideal triangulation of the space glued from one
ideal triangle.  The glued triangle is its own universal cover: the covering map is the
identity, the group has one element, and the cusps `0`, `1`, `2` are the three removed
vertices. -/
noncomputable def gluedTriangle :
    IdealTriangulation Unit (id : IdealRealization triangleSide → IdealRealization triangleSide)
      isVertexLabelling_triangle.cusp (Fin 3) where
  disjoint_cusp := fun _ _ h => isVertexLabelling_triangle.disjoint_cusp h
  cusp_neBot := cusp_neBot_triangle
  tendsto_cusp := isVertexLabelling_triangle.tendsto_cusp fun f _ => ⟨f, rfl⟩
  exists_isPreconnected_cusp := exists_isPreconnected_cusp_triangle
  map_smul_cusp := fun g _ => map_smul_of_subsingleton g _
  exists_le_cusp := fun _ _ hl hc =>
    isVertexLabelling_triangle.exists_le_cusp (fun f _ => ⟨f, rfl⟩) hc hl
  isQuotientCoveringMap := isQuotientCoveringMap_id Unit
  exists_disc := exists_disc_triangle
  eq_one_of_smul_eq := fun _ _ _ _ _ _ => rfl
  eq_one_of_pow_eq_one := fun _ _ _ _ => rfl
  btw_smul := fun _ _ _ _ h => h
  label := triangleLabel
  label_smul := label_smul_of_subsingleton triangleLabel
  exists_smul_eq := fun _ _ _ hs ht => exists_smul_eq_of_eq (eq_of_triangleLabel_eq hs ht)
  exists_label_eq := exists_triangleLabel_eq
  label_eq_none_of_isDiag := triangleLabel_eq_none_of_isDiag
  not_crosses := fun s t _ _ => not_crosses_fin_three s t
  finite_crosses := fun _ => Set.toFinite _
  exists_crosses := fun s hs hn => absurd hn (triangleLabel_ne_none s hs)
  exists_three := ⟨0, 1, 2, by decide, by decide, by decide⟩
  exists_surface := triangleLabel_lift Unit

/-- The lifted edges of the glued triangle are given by the labelling of the triangle. -/
@[simp]
theorem gluedTriangle_label : gluedTriangle.label = triangleLabel :=
  rfl

/-- The square cut by the diagonal from `0` to `2`, as an ideal triangulation of the space glued
from two ideal triangles along a side.  The glued square is its own universal cover: the
covering map is the identity, the group has one element, and the cusps `0`, `1`, `2`, `3` are
the four removed vertices. -/
noncomputable def gluedSquare :
    IdealTriangulation Unit (id : IdealRealization squareSide → IdealRealization squareSide)
      isVertexLabelling_square.cusp (Fin 5) where
  disjoint_cusp := fun _ _ h => isVertexLabelling_square.disjoint_cusp h
  cusp_neBot := cusp_neBot_square
  tendsto_cusp := isVertexLabelling_square.tendsto_cusp fun f _ => ⟨f, rfl⟩
  exists_isPreconnected_cusp := exists_isPreconnected_cusp_square
  map_smul_cusp := fun g _ => map_smul_of_subsingleton g _
  exists_le_cusp := fun _ _ hl hc =>
    isVertexLabelling_square.exists_le_cusp (fun f _ => ⟨f, rfl⟩) hc hl
  isQuotientCoveringMap := isQuotientCoveringMap_id Unit
  exists_disc := exists_disc_square
  eq_one_of_smul_eq := fun _ _ _ _ _ _ => rfl
  eq_one_of_pow_eq_one := fun _ _ _ _ => rfl
  btw_smul := fun _ _ _ _ h => h
  label := squareLabel
  label_smul := label_smul_of_subsingleton squareLabel
  exists_smul_eq := fun _ _ _ hs ht => exists_smul_eq_of_eq (eq_of_squareLabel_eq hs ht)
  exists_label_eq := exists_squareLabel_eq
  label_eq_none_of_isDiag := squareLabel_eq_none_of_isDiag
  not_crosses := not_crosses_squareLabel
  finite_crosses := fun _ => Set.toFinite _
  exists_crosses := exists_crosses_squareLabel
  exists_three := ⟨0, 1, 2, by decide, by decide, by decide⟩
  exists_surface := squareLabel_lift Unit

/-- The lifted edges of the glued square are given by the labelling of the square. -/
@[simp]
theorem gluedSquare_label : gluedSquare.label = squareLabel :=
  rfl

end FareySet
