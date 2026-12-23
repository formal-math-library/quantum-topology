/-
Normal loops on the cusps of ideal triangulations and the gluing and completeness equations.
-/
import Canon.Geometry.Hyperbolic.TetrahedronShape
import Canon.TuraevViro.GluedTetrahedra
import Canon.TuraevViro.IdealTriangulation
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Topology.Path

/-!
# Cusp loops of ideal triangulations

In an ideal triangulation by glued tetrahedra the truncation triangles triangulate the boundary.
A normal loop there passes from triangle to neighbouring triangle, and in each triangle it cuts
off one corner, which lies on an edge of the tetrahedron and so carries one of the three edge
parameters.  The signed count of these corners gives the exponents of the holonomy of the loop,
and so of the completeness equations.

## Main definitions

* `TuraevViro.GluedTetrahedra.IsOrientedIdeal`: all vertices are ideal and the gluings respect
  the orientations given by the numbering of the vertices.
* `TuraevViro.GluedTetrahedra.IsOneCusped`: oriented ideal triangulations with one torus cusp.
* `TuraevViro.GluedTetrahedra.CuspLoop`: normal loops on the truncation triangles.
* `TuraevViro.GluedTetrahedra.CuspLoop.holonomy`: the product of the parameters of the corners.
* `TuraevViro.GluedTetrahedra.IsCompleteShape`: shapes solving the gluing and completeness
  equations.
* `TuraevViro.GluedTetrahedra.IsCombinatorialFlattening`: integers solving the additive equations.
-/

noncomputable section

open Finset UpperHalfSpace

namespace TuraevViro

/-- The index of the parameter of an edge of a tetrahedron with shape `z`: `0` for `{0,1}` and
`{2,3}` (parameter `z`), `1` for `{0,2}` and `{1,3}` (`1/(1-z)`), `2` for `{0,3}` and `{1,2}`
(`1 - 1/z`), as for the tetrahedron with vertices `∞, 0, 1, z`. -/
def TetEdge.parameterIndex (s : TetEdge) : Fin 3 :=
  if s.1 = {0, 1} ∨ s.1 = {2, 3} then 0 else if s.1 = {0, 2} ∨ s.1 = {1, 3} then 1 else 2

/-- The edge of a tetrahedron from the first to the second vertex of an ordering of its vertices. -/
def leadingEdge (π : Equiv.Perm (Fin 4)) : TetEdge :=
  ⟨{π 0, π 1}, Finset.card_pair (π.injective.ne (by decide))⟩

namespace GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- An **oriented ideal triangulation**: every vertex is ideal, and every gluing, extended by
sending the apex of one side to the apex of the other, is an odd permutation of the vertices, so
that the orientations given by the numbering of the vertices agree across the faces. In an oriented
3-manifold these are the ideal triangulations in which the numberings of glued tetrahedra give the
same orientation (`TuraevViro.GluedTetrahedra.isOrientedIdeal_iff_localSign_eq`). On an orientable
3-manifold every ideal triangulation is one after the vertices of its tetrahedra are renumbered
(`TuraevViro.GluedTetrahedra.exists_isOrientedIdeal_relabel`).

See more: standard textbooks
Convention: in the truncated model; the orientation of the space is the one of the numbering, no other is compared with it. -/
def IsOrientedIdeal : Prop :=
  (∀ t a, T.ideal t a) ∧ ∀ f, Equiv.Perm.sign (T.perm f) = -1

/-- A **one-cusped oriented ideal triangulation**: an oriented ideal triangulation of a manifold,
no edge being glued to itself with its ends exchanged, in which all vertices of the tetrahedra are
glued to a single ideal vertex and which has as many edges as tetrahedra.  Each edge then has two
ends on the cusp, whose Euler characteristic is twice the number of edges minus twice the number of
tetrahedra, so the cusp is a torus.  An oriented ideal triangulation is one-cusped exactly when the
boundary of the manifold is homeomorphic to a torus, by
`ComparisonTheorems.OneCusped.isOneCusped_iff_nonempty_homeomorph`.  Every ideal triangulation of a
compact connected oriented 3-manifold is one-cusped, for some numbering of the vertices of its
tetrahedra, exactly when the manifold is
(`ComparisonTheorems.OneCusped.isOneCuspedManifold_iff_exists_relabel`).

See more: dimofte-garoufalidis-quantum-content-gluing p.10
Convention: the torus is recognised by the count of edges and tetrahedra, both numbers `N` in the source; that the glued space is a manifold is, as for `IsIdeal`, the absence of a reversed edge, which the odd gluings already give. -/
def IsOneCusped : Prop :=
  T.IsOrientedIdeal ∧ (∃ x, ∀ y, Relation.EqvGen T.VertexStep x y) ∧
    Fintype.card T.Edge = Fintype.card T.Tet ∧ ¬T.HasReversedEdge

/-- The side glued to the side `(t, b)`. -/
def neighbourSide (t : T.Tet) (b : Fin 4) : T.Tet × Fin 4 :=
  T.side ((T.side.symm (t, b)).1, !(T.side.symm (t, b)).2)

/-- The map of vertices by which the side `(t, b)` is glued to its neighbour. -/
def gluingPerm (t : T.Tet) (b : Fin 4) : Equiv.Perm (Fin 4) :=
  if (T.side.symm (t, b)).2 then (T.perm (T.side.symm (t, b)).1).symm
  else T.perm (T.side.symm (t, b)).1

/-- A **normal loop on the cusps**: a closed curve on the boundary in general position with the
cusp triangulation, running monotonically through each triangle it meets, as a cyclic sequence of
steps `(t, π)`.  The step crosses the truncation triangle at the ideal vertex `π 0` of `t`,
entering through the side opposite to `π 2` and leaving through the side opposite to `π 3`, so it
cuts off the corner on the edge `{π 0, π 1}`.  Each step enters where the previous one leaves.  By
`Checks.KnotResurgence.exists_cutsOff_iff` these are exactly the sequences of corners that are cut
off by a closed curve which runs through each triangle from the inside of one side to the inside of
another.

See more: purcell-hyperbolic-knot-theory p.87
See more: dimofte-garoufalidis-quantum-content-gluing p.10
Convention: the loop is recorded by the triangles and corners it meets; it need not be simple. The number `H` of a loop is `CuspLoop.holonomy`. -/
structure CuspLoop where
  /-- One less than the number of steps. -/
  n : ℕ
  /-- The steps. -/
  step : Fin (n + 1) → T.Tet × Equiv.Perm (Fin 4)
  /-- Each step is at an ideal vertex, where the tetrahedron has a truncation triangle. -/
  ideal_step : ∀ i, T.ideal (step i).1 ((step i).2 0)
  /-- The next step enters the neighbour of the side through which this one leaves. -/
  tet_step_succ : ∀ i, ((step (i + 1)).1, (step (i + 1)).2 2) =
    T.neighbourSide (step i).1 ((step i).2 3)
  /-- The next step is at the ideal vertex glued to this one. -/
  vertex_step_succ : ∀ i, (step (i + 1)).2 0 =
    T.gluingPerm (step i).1 ((step i).2 3) ((step i).2 0)

variable {T}

namespace CuspLoop

variable (L : T.CuspLoop)

open Classical in
/-- The signed number of corners with the parameter `j` of the tetrahedron `t` cut off by the
loop.  On an oriented triangulation a corner counts `+1` where the loop turns counterclockwise
around it as viewed from the cusp, which is the case when the ordering of the four vertices of
its step is odd, and `-1` where it turns clockwise. -/
def cornerCount (t : T.Tet) (j : Fin 3) : ℤ :=
  ∑ i, if (L.step i).1 = t ∧ (leadingEdge (L.step i).2).parameterIndex = j
    then -(Equiv.Perm.sign (L.step i).2 : ℤ) else 0

/-- The **holonomy** `H` of a normal loop at the shapes `z`: the product, over the corners that
it cuts off, of the edge parameters to the power `±1` by the side of the loop on which they lie, one
factor for each step of the loop (`TuraevViro.IdealDeveloping.holonomy_eq_prod`). If the tetrahedra
develop in hyperbolic space, it is the factor by which the holonomy of the loop rotates and scales
the triangles as they are seen from the cusp: `Published3.Links.CuspHolonomy.holonomy_scaling`.
Where the edge equations hold it depends only on the homotopy class of the loop on the cusp tori, by
`Checks.PeripheralHolonomy.holonomy_eq_of_represents`.

See more: purcell-hyperbolic-knot-theory p.88
See more: dimofte-garoufalidis-quantum-content-gluing p.10
Convention: the exponent is `+1` where the loop turns counterclockwise as viewed from the cusp, the corner to its left, for the orientation given by the numbering; meant for oriented triangulations and shapes other than `0`, `1`. -/
def holonomy (z : T.Tet → ℂ) : ℂ :=
  ∏ t, ∏ j, edgeParameters (z t) j ^ L.cornerCount t j

/-- The point at the parameter `s` of the straight segment of the step ordered by `π`, in
barycentric coordinates: from the middle of the side opposite to `π 2` to the middle of the side
opposite to `π 3` of the truncation triangle at `π 0`. -/
def segmentPoint (π : Equiv.Perm (Fin 4)) (s : unitInterval) : Fin 4 → ℝ :=
  ![2 / 3, 1 / 6, (s : ℝ) / 6, (1 - (s : ℝ)) / 6] ∘ π.symm

theorem segmentPoint_mem (π : Equiv.Perm (Fin 4)) (s : unitInterval) (I : Fin 4 → Prop) :
    segmentPoint π s ∈ truncatedTetrahedron I := by
  obtain ⟨s, h0, h1⟩ := s
  refine ⟨⟨fun a => ?_, ?_⟩, fun a _ => ?_⟩
  · generalize hb : π.symm a = b
    simp only [segmentPoint, Function.comp_apply, hb]
    fin_cases b <;> simp <;> linarith
  · simp only [segmentPoint, Function.comp_apply]
    rw [Equiv.sum_comp π.symm ![2 / 3, 1 / 6, s / 6, (1 - s) / 6], Fin.sum_univ_four]
    simp
    ring
  · generalize hb : π.symm a = b
    simp only [segmentPoint, Function.comp_apply, hb]
    fin_cases b <;> simp <;> linarith

/-- The path `γ` **realises** the loop: on each of its equal time intervals it runs linearly
through the truncation triangle of that step, carried into the space by the triangulation. -/
def IsRealization {x : M} (γ : Path x x) : Prop :=
  ∀ (i : Fin (L.n + 1)) (s : unitInterval),
    γ.extend (((i : ℕ) + (s : ℝ)) / (L.n + 1)) =
      T.homeo (Quot.mk _ ⟨(L.step i).1, ⟨segmentPoint (L.step i).2 s,
        segmentPoint_mem _ s _⟩⟩)

/-- The point at the parameter `s` of the chord of the step ordered by `π` from the point at the
fraction `a` of the side opposite to `π 2` to the point at the fraction `b` of the side opposite to
`π 3` of the truncation triangle at `π 0`, the fractions measured from the corner on `{π 0, π 1}`,
in barycentric coordinates. -/
def chordPoint (π : Equiv.Perm (Fin 4)) (a b : Set.Ioo (0 : ℝ) 1) (s : unitInterval) :
    Fin 4 → ℝ :=
  ![2 / 3, (1 - (1 - (s : ℝ)) * a - s * b) / 3, (s : ℝ) * b / 3, (1 - (s : ℝ)) * a / 3] ∘ π.symm

theorem chordPoint_mem (π : Equiv.Perm (Fin 4)) (a b : Set.Ioo (0 : ℝ) 1) (s : unitInterval)
    (I : Fin 4 → Prop) : chordPoint π a b s ∈ truncatedTetrahedron I := by
  obtain ⟨s, h0, h1⟩ := s
  obtain ⟨a, ha, ha'⟩ := a
  obtain ⟨b, hb, hb'⟩ := b
  refine ⟨⟨fun c => ?_, ?_⟩, fun c _ => ?_⟩
  · generalize hi : π.symm c = i
    simp only [chordPoint, Function.comp_apply, hi]
    fin_cases i <;> simp <;> nlinarith
  · simp only [chordPoint, Function.comp_apply]
    rw [Equiv.sum_comp π.symm
      ![2 / 3, (1 - (1 - s) * a - s * b) / 3, s * b / 3, (1 - s) * a / 3], Fin.sum_univ_four]
    simp
    ring
  · generalize hi : π.symm c = i
    simp only [chordPoint, Function.comp_apply, hi]
    fin_cases i <;> simp <;> nlinarith

/-- The path `γ` is a **simple curve of the loop**: a closed curve without self-intersections in
general position with the cusp triangulation which, on each of its equal time intervals, crosses
the truncation triangle of that step straight between interior points of the two sides of the step.
Every simple closed curve that cuts off the corners of the loop is homotopic on the cusps to such a
straight curve through the same points of the sides
(`Checks.KnotResurgence.exists_isSimpleRealization_homotopy`). -/
def IsSimpleRealization {x : M} (γ : Path x x) : Prop :=
  Set.InjOn γ {s | (s : ℝ) < 1} ∧ ∃ a b : Fin (L.n + 1) → Set.Ioo (0 : ℝ) 1,
    ∀ (i : Fin (L.n + 1)) (s : unitInterval),
      γ.extend (((i : ℕ) + (s : ℝ)) / (L.n + 1)) =
        T.homeo (Quot.mk _ ⟨(L.step i).1, ⟨chordPoint (L.step i).2 (a i) (b i) s,
          chordPoint_mem _ _ _ s _⟩⟩)

end CuspLoop

variable (T)

open Classical in
/-- The number of edges of `t` with parameter `j` that form the edge `e` of the triangulation. -/
def edgeCount (e : T.Edge) (t : T.Tet) (j : Fin 3) : ℕ :=
  #{s : TetEdge | T.edge t s = e ∧ s.parameterIndex = j}

/-- The shapes `z` of an oriented ideal triangulation solve the **gluing and completeness
equations**: they are a point of its gluing variety at which the cusps have trivial holonomy.
None is `0` or `1`, the parameters of the tetrahedra around each edge multiply to `1`, and every
normal loop of the cusps has holonomy `1`.  The last equations have to be asked only of two normal
loops at each cusp, in the classes of any two generators of the fundamental group of the cusp torus:
`TuraevViro.GluedTetrahedra.isCompleteShape_iff_two_generators`.

See more: purcell-hyperbolic-knot-theory p.88
See more: purcell-hyperbolic-knot-theory p.324
Convention: all normal loops instead of two generators of each cusp, the same by homotopy invariance of the holonomy; algebraic equations as in the gluing variety, the sums of arguments around edges not prescribed, so conjugates and negatively oriented tetrahedra are included. -/
def IsCompleteShape (z : T.Tet → ℂ) : Prop :=
  T.IsOrientedIdeal ∧ (∀ t, z t ≠ 0 ∧ z t ≠ 1) ∧
  (∀ e, ∏ t, ∏ j, edgeParameters (z t) j ^ T.edgeCount e t j = 1) ∧
  ∀ L : T.CuspLoop, L.holonomy z = 1

/-- A **combinatorial flattening** of an oriented ideal triangulation with respect to a
peripheral loop `L`: integers at the three pairs of opposite edges of each tetrahedron with sum
`1` in each, sum `2` around each edge of the triangulation, and signed sum `0` along `L`.  With one
torus cusp these are exactly the integer solutions of the Neumann–Zagier equation `A f + B f'' = η`
of the source, the curve `L` in place of any one of the edges
(`TuraevViro.GluedTetrahedra.isCombinatorialFlattening_iff_mulVec`); with more cusps, see
`TuraevViro.GluedTetrahedra.isCombinatorialFlattening_iff_neumannZagier`.  Every peripheral simple
closed curve of an ideal triangulation with torus cusps has one, as Neumann proved:
`ComplementaryLemmas.PeripheralFlattening.exists_isCombinatorialFlattening`.

See more: dimofte-garoufalidis-quantum-content-gluing p.11
Convention: `L` is the peripheral curve of the source's last row, a meridian for a knot complement; the orientation of the triangulation fixes its signs. -/
def IsCombinatorialFlattening (L : T.CuspLoop) (f : T.Tet → Fin 3 → ℤ) : Prop :=
  T.IsOrientedIdeal ∧ (∀ t, ∑ j, f t j = 1) ∧
  (∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℤ) * f t j = 2) ∧
    ∑ t, ∑ j, L.cornerCount t j * f t j = 0

end GluedTetrahedra

end TuraevViro

end
