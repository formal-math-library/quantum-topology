/-
Ideal triangulations of oriented 3-manifolds with their shapes, and strong flattenings.
-/
import Canon.KnotResurgence.CuspLoop
import Canon.KnotResurgence.ShapeHolonomy
import Canon.Manifold.Orientation.LocalSign
import Canon.RingTheory.KTheory.FlattenedBloch
import Mathlib.Algebra.Field.ZMod

/-!
# Ideal triangulations with shapes and their strong flattenings

An ideal triangulation of an oriented 3-manifold is glued from tetrahedra by affine maps of their
faces.  The vertices of each tetrahedron are numbered by its orientation alone; the orders of the
numbers need not agree across a face, and for some gluings no numbering makes them agree.  The
shapes solve the gluing equations and develop with the holonomy of a representation, such as that of
a hyperbolic structure.  A strong flattening solves the gluing and completeness equations
additively, in logarithms of the shapes, with a condition on their parities.

## Main definitions

* `FurtherNotions.IsNormalPath`: closed normal paths.
* `FurtherNotions.IsStrongFlattening`: strong flattenings of shapes.
* `FurtherNotions.ShapedTriangulation`: ideal triangulations of an oriented 3-manifold with shapes.
-/

noncomputable section

open TuraevViro UpperHalfSpace
open scoped Manifold

namespace FurtherNotions

variable {N : Type*} [TopologicalSpace N]

/-- A **closed normal path** of the triangulation `T`, recorded by its passages through tetrahedra
in cyclic order.  The passage `(t, π)` runs through `t` from the face opposite to the vertex `π 2`
to the one opposite to `π 3`, two different faces, and passes the edge `{π 0, π 1}` between them.
The next passage begins at the other side of the face through which this one leaves.  These are the
records of the closed paths in the space that meet no vertex and no edge and cross every face they
meet: `FurtherNotions.isNormalPath_iff_exists_loop`.  Paths that return through the triangle by which
they entered a tetrahedron are left out of necessity: no flattening has even parity along all of
them (`FurtherNotions.exists_returning_path_parity`).

See more: neumann-extended-bloch-group p.12
Convention: a path is recorded by the faces it crosses, in order; it never returns through the face by which it entered a tetrahedron, as then it passes no edge, and it crosses a face, so a path inside one tetrahedron is left out, with no edge passed. -/
def IsNormalPath (T : GluedTetrahedra N) {m : ℕ} (γ : Fin (m + 1) → T.Tet × Equiv.Perm (Fin 4)) :
    Prop :=
  ∀ k, ((γ (k + 1)).1, (γ (k + 1)).2 2) = T.neighbourSide (γ k).1 ((γ k).2 3)

/-- The flattenings `F` of the tetrahedra of the oriented ideal triangulation `T` are a **strong
flattening** of the shapes `z`.  When the vertices of the tetrahedra have orders that agree across
the faces, these are the strong flattenings of the ordered complex, which the source defines first:
`FurtherNotions.exists_equiv_isStrongFlattening`.  The log-parameters `w₀`, `w₁`, `w₂` of a tetrahedron
are attached to its pairs of opposite edges as its shape parameters `z`, `1/(1 - z)`, `1 - 1/z` are.
The sum of those attached to the tetrahedron edges that form an edge of `T` is `0`; the sum along
each normal loop in the link of a vertex, an edge passed counting with the sign of its side, is `0`;
and the sum of the parities of the edges passed by each closed normal path is even.  Every ideal
triangulation of a complete hyperbolic manifold of finite volume has one:
`FurtherNotions.ShapedTriangulation.exists_isStrongFlattening`.

See more: neumann-extended-bloch-group p.13 ; neumann-extended-bloch-group p.39 ; neumann-extended-bloch-group p.42
Convention: vertices are numbered by the orientation alone, as on p.39, so no signs `ε` occur; left and right of a path are defined in the link of a vertex only, where the source asks for the sum of log-parameters; `w₂` has the parity `p + q + 1`. -/
def IsStrongFlattening (T : GluedTetrahedra N) (z : T.Tet → ℂ)
    (F : T.Tet → FlattenedBloch.Flattening) : Prop :=
  T.IsOrientedIdeal ∧ (∀ t, (F t).z.1 = z t) ∧
  (∀ e : T.Edge, ∑ t, ∑ j, (T.edgeCount e t j : ℂ) * (F t).logParam j = 0) ∧
  (∀ L : T.CuspLoop, ∑ t, ∑ j, (L.cornerCount t j : ℂ) * (F t).logParam j = 0) ∧
  ∀ (m : ℕ) (γ : Fin (m + 1) → T.Tet × Equiv.Perm (Fin 4)), IsNormalPath T γ →
    ∑ k, (F (γ k).1).parity (leadingEdge (γ k).2).parameterIndex = 0

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M]

/-- An **ideal triangulation, with its shapes, of the oriented 3-manifold** `(M, o)` for a
representation `ρ` of its fundamental group in `PSL(2, ℂ)`: oriented tetrahedra with their corners
cut off, glued in pairs of faces to a space which is `M` when the triangles left at the corners are
taken away, and shapes, other than `0` and `1`, which solve the gluing equations and have a
developing map with the holonomy `ρ`. Tetrahedra may be flat or negatively oriented. On an oriented
ideal triangulation of a path-connected space, shapes other than `0` and `1` solve the gluing
equations exactly if they have such a representation, which is then unique up to conjugation
(`TuraevViro.GluedTetrahedra.gluingEquations_iff_exists_conj`). If `ρ` is the holonomy of a
hyperbolic structure of finite volume, the volume is the sum of the values of the Bloch–Wigner
dilogarithm at the shapes (`FurtherNotions.ShapedTriangulation.sum_blochWigner`).

See more: dimofte-garoufalidis-quantum-content-gluing p.19 ; dimofte-garoufalidis-quantum-content-gluing p.9 ; purcell-hyperbolic-knot-theory p.77
Convention: the gluing equations are those of p.19, algebraic in the shapes, with no logarithms chosen; the triangulation is oriented (p.9): seen from the vertex `0` the vertices `1`, `2`, `3` run anticlockwise, as `0`, `1`, `z` do from `∞` for `Im z > 0`, so the edges to them are a negative frame. -/
structure ShapedTriangulation (o : Manifold.Orientation (𝓡 3) M) {x : M}
    (ρ : FundamentalGroup M x →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) where
  /-- The space glued from the tetrahedra with their corners cut off. -/
  space : Type v
  [topologicalSpace : TopologicalSpace space]
  /-- The tetrahedra and their gluing. -/
  tri : GluedTetrahedra space
  /-- All corners are cut off, and the gluing respects the orientations of the tetrahedra. -/
  isOrientedIdeal : tri.IsOrientedIdeal
  /-- Without the triangles at the corners the space is `M`. -/
  homeo : ↥(⋃ h, tri.cuspTorus h)ᶜ ≃ₜ M
  /-- The tetrahedra are numbered by the orientation of `M`. -/
  oriented : ∀ t : tri.Tet, ∃ g : EuclideanSpace ℝ (Fin 3) → M,
    (∀ (y : EuclideanSpace ℝ (Fin 3)) (x : truncatedTetrahedron (tri.ideal t))
        (hx : tri.homeo (Quot.mk _ ⟨t, x⟩) ∈ (⋃ h, tri.cuspTorus h)ᶜ),
      (∀ i : Fin 3, (x : Fin 4 → ℝ) i.succ = y i) → g y = homeo ⟨_, hx⟩) ∧
    o.HasLocalSign g (WithLp.toLp 2 fun _ => 1 / 4) (-1)
  /-- The shapes. -/
  shape : tri.Tet → ℂ
  /-- They solve the gluing equations: around each edge their parameters multiply to `1`. -/
  gluing_equation : ∀ e, ∏ t, ∏ j, edgeParameters (shape t) j ^ tri.edgeCount e t j = 1
  /-- Their developing map has the holonomy `ρ`. -/
  holonomy : ∃ σ : FundamentalGroup space (homeo.symm x : space) →*
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
    tri.HasDevelopingHolonomy shape σ ∧ σ.comp (FundamentalGroup.map
      ⟨fun y => (homeo.symm y : space), continuous_subtype_val.comp homeo.symm.continuous⟩ x) = ρ

/-- The topology of the triangulated space. -/
instance {o : Manifold.Orientation (𝓡 3) M} {x : M}
    {ρ : FundamentalGroup M x →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (K : ShapedTriangulation.{u, v} o ρ) : TopologicalSpace K.space :=
  K.topologicalSpace

end FurtherNotions

end
