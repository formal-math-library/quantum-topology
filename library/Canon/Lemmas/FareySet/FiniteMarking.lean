/-
Surfaces glued from explicit triangles as their own universal covers, with their cusps.
-/
import Canon.Lemmas.Surface.IdealRealization.Cusp
import Canon.Lemmas.Surface.IdealRealization.SimplyConnected
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.Topology.Covering.Quotient

/-!
# Discs glued from explicit triangles, with their cusps

A simply connected surface is its own universal cover: the covering map is the identity and the
group of deck transformations has one element.  For the space glued from finitely many ideal
triangles whose missing vertices are named by cusps (`Surface.IdealRealization.IsVertexLabelling`)
this file gives what an ideal triangulation of the Farey set of such a surface asks of the
universal cover, from conditions on the finitely many triangles that are decidable for explicit
data: the identity is the quotient map of the action of the group with one element, and every
face is its own lift, tending to the cusps at its three vertices.  The neighbourhoods of the
cusps are the filters of `Canon/Lemmas/Surface/IdealRealization/Cusp.lean`.

It also gives the two smallest cases with all their data: the triangle and the square cut by a
diagonal.  Nothing here depends on a labelling of the pairs of cusps, so the statements serve
for examples in which a law of an ideal triangulation fails.

## Main definitions and statements

* `isQuotientCoveringMap_id`: the identity of a space is the quotient map of the action of a
  group with one element.
* `Surface.IdealRealization.IsVertexLabelling.exists_lift`: a face of the glued space is its own
  lift through the identity and tends to the cusps at its three vertices.
* `FareySet.FiniteMarking.triangleSide`, `FareySet.FiniteMarking.triangleVertex`,
  `FareySet.FiniteMarking.isVertexLabelling_triangle`: the triangle with cusps `0`, `1`, `2`.
* `FareySet.FiniteMarking.squareSide`, `FareySet.FiniteMarking.squareVertex`,
  `FareySet.FiniteMarking.isVertexLabelling_square`: the square with cusps `0`, `1`, `2`, `3` cut
  by the diagonal from `0` to `2`.
-/

open Filter Topology Surface Surface.IdealRealization

/-- The identity of a space is the quotient map of the action of a group with one element: a
space is a covering space of itself with trivial group of deck transformations. -/
theorem isQuotientCoveringMap_id {X : Type*} [TopologicalSpace X] (G : Type*) [Group G]
    [MulAction G X] [Subsingleton G] : IsQuotientCoveringMap (id : X → X) G where
  toIsQuotientMap := IsQuotientMap.id
  continuous_const_smul g := by
    have h : (fun x : X => g • x) = id := funext fun x => by
      rw [Subsingleton.elim g 1, one_smul]
      rfl
    rw [h]
    exact continuous_id
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    constructor
    · rintro rfl
      exact MulAction.mem_orbit_self _
    · rintro ⟨g, rfl⟩
      rw [Subsingleton.elim g 1]
      exact one_smul G e₂
  disjoint _ := ⟨Set.univ, univ_mem, fun g _ => Subsingleton.elim g 1⟩

namespace Surface.IdealRealization.IsVertexLabelling

variable {F E C : Type*} {side : F → Fin 3 → E} {vert : F → Fin 3 → C}

/-- **A face is its own lift.**  In the space glued from finitely many ideal triangles with named
vertices, the characteristic map of the face `f` is continuous, and it tends to the cusps that
name the vertices `k`, `k + 1`, `k + 2` of `f` as the barycentric coordinate at that vertex
tends to `1`. -/
theorem exists_lift [Finite F] (h : IsVertexLabelling side vert)
    (hsurj : ∀ e : E, ∃ f k, side f k = e) (hle : SideLeTwo side) {f : F} {k : Fin 3}
    {v x y : C} (hv : vert f k = v) (hx : vert f (k + 1) = x) (hy : vert f (k + 2) = y) :
    ∃ L : idealTriangle → IdealRealization side, Continuous L ∧
      (∀ z, L z = (IdealTriangulation.ofSide side hsurj hle).faceMap f z) ∧
      Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k) (𝓝 1)) (h.cusp v) ∧
      Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k + 1)) (𝓝 1)) (h.cusp x) ∧
      Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k + 2)) (𝓝 1)) (h.cusp y) :=
  ⟨IdealRealization.mk side f, continuous_mk side f, fun _ => rfl, h.tendsto_mk_cusp hv,
    h.tendsto_mk_cusp hx, h.tendsto_mk_cusp hy⟩

end Surface.IdealRealization.IsVertexLabelling

namespace FareySet.FiniteMarking

/-- The sides of the triangle with the cusps `0`, `1`, `2`: the side from the cusp `a` to the
cusp `b` has the index `a + b`, so that the sides `0, 1, 2` of the triangle, from `0` to `1`,
from `1` to `2` and from `2` to `0`, have the indices `1`, `0`, `2`. -/
def triangleSide : Fin 1 → Fin 3 → Fin 3 := fun _ k => 2 * k + 1

/-- The vertices of the triangle with the cusps `0`, `1`, `2`. -/
def triangleVertex : Fin 1 → Fin 3 → Fin 3 := fun _ k => k

/-- The names of the vertices of the triangle are compatible with the gluing: nothing is
glued. -/
theorem isVertexLabelling_triangle : IsVertexLabelling triangleSide triangleVertex :=
  ⟨by decide, by decide⟩

/-- No index is the index of three sides of the triangle. -/
theorem sideLeTwo_triangleSide : SideLeTwo triangleSide :=
  isVertexLabelling_triangle.sideLeTwo

/-- The triangle is simply connected. -/
instance simplyConnectedSpace_triangle : SimplyConnectedSpace (IdealRealization triangleSide) :=
  simplyConnectedSpace_of_rank sideLeTwo_triangleSide (fun _ => 0) (by decide) (by decide)
    (by decide) (by decide)

/-- Every cusp of the triangle has neighbourhoods. -/
theorem cusp_neBot_triangle (c : Fin 3) : (isVertexLabelling_triangle.cusp c).NeBot :=
  isVertexLabelling_triangle.cusp_neBot ((by decide : ∀ c, ∃ f k, triangleVertex f k = c) c)

/-- The sides of the two triangles of the square with the cusps `0`, `1`, `2`, `3` cut by the
diagonal from `0` to `2`: the side from the cusp `k` to the cusp `k + 1` has the index `k` and
the diagonal has the index `4`. -/
def squareSide : Fin 2 → Fin 3 → Fin 5 := ![![0, 1, 4], ![2, 3, 4]]

/-- The vertices of the two triangles of the square cut by the diagonal from `0` to `2`: the
triangles `0`, `1`, `2` and `2`, `3`, `0`. -/
def squareVertex : Fin 2 → Fin 3 → Fin 4 := ![![0, 1, 2], ![2, 3, 0]]

/-- The names of the vertices of the square are compatible with the gluing along the
diagonal. -/
theorem isVertexLabelling_square : IsVertexLabelling squareSide squareVertex :=
  ⟨by decide, by decide⟩

/-- No index is the index of three sides of the two triangles of the square. -/
theorem sideLeTwo_squareSide : SideLeTwo squareSide :=
  isVertexLabelling_square.sideLeTwo

/-- The square is simply connected. -/
instance simplyConnectedSpace_square : SimplyConnectedSpace (IdealRealization squareSide) :=
  simplyConnectedSpace_of_rank sideLeTwo_squareSide (fun f => (f : ℕ)) (by decide) (by decide)
    (by decide) (by decide)

/-- Every cusp of the square has neighbourhoods. -/
theorem cusp_neBot_square (c : Fin 4) : (isVertexLabelling_square.cusp c).NeBot :=
  isVertexLabelling_square.cusp_neBot ((by decide : ∀ c, ∃ f k, squareVertex f k = c) c)

end FareySet.FiniteMarking
