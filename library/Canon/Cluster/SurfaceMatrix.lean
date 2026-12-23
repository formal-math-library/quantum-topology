/-
Signed adjacency matrices of triangulated bordered surfaces with marked points.
-/
import Canon.Lemmas.Surface.PuncturedTriangulation
import Canon.Surface.IdealTriangulation.SkewAdjacency
import Canon.Topology.Surface.MarkedSurface.Bordered
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Quivers of triangulated bordered surfaces

An ideal triangulation of a bordered surface with marked points `(S, M)` cuts `S` into triangles
with vertices in `M`; it is given here by these triangles, glued along their sides onto `S` with
their corners going onto `M` (Fomin, Shapiro and Thurston, Remark 2.8), that is, as a
`Surface.PuncturedIdealTriangulation`.  Self-folded triangles are allowed.  Its signed adjacency
matrix, indexed by its arcs, is that of its restriction to the complement of the marked points.

## Main definitions

* `Surface.PuncturedIdealTriangulation.Arc`: the arcs of a triangulation.
* `Surface.PuncturedIdealTriangulation.signedAdjacency`: the matrix `B(T)`.
* `Cluster.IsSurfaceMatrix B`: a relabelling of `B` is the matrix `B(T)` of an ideal
  triangulation `T` of a bordered surface with marked points.
-/

open scoped Manifold

/-- The *arcs* that an ideal triangulation `T` of a surface with marked points consists of.  As `T`
is given by closed triangles glued onto the surface, they are the edges that are sides twice, not
those on the boundary.

See more: fomin-shapiro-thurston-triangulated-surfaces p.6
Convention: the arcs of a triangulation, only those that the given `T` consists of (Definition 2.6), each named by its edge in `E`, not all arcs of the surface up to isotopy (Definition 2.2); the segments of the boundary between marked points are edges of `T` and no arcs. -/
def Surface.PuncturedIdealTriangulation.Arc {S : Type*} [TopologicalSpace S] {P : Set S}
    {F E : Type*} (T : Surface.PuncturedIdealTriangulation S P F E) : Type _ :=
  {e : E // ¬ T.toIdealTriangulation.IsBoundaryEdge e}

instance Surface.PuncturedIdealTriangulation.instDecidableEqArc {S : Type*} [TopologicalSpace S]
    {P : Set S} {F E : Type*} [DecidableEq E]
    (T : Surface.PuncturedIdealTriangulation S P F E) : DecidableEq T.Arc :=
  fun a b => decidable_of_iff (a.val = b.val) Subtype.ext_iff.symm

/-- The *signed adjacency matrix* `B(T)` of an ideal triangulation `T` of a surface `S` with
marked points `P`, given by closed triangles glued onto `S`.  It is indexed by the arcs of `T`
and is the signed adjacency matrix of Fomin, Shapiro and
Thurston of the restriction of `T` to `S \ P`: the sum over the triangles that are not
self-folded, the folded side of a self-folded triangle standing for the loop around it.

See more: fomin-shapiro-thurston-triangulated-surfaces p.14
Convention: the sides `0, 1, 2` of each triangle are read counterclockwise, which orients the glued surface; an orientation given beforehand on `S` is not used, and for the opposite one the matrix changes sign. -/
noncomputable def Surface.PuncturedIdealTriangulation.signedAdjacency {S : Type*}
    [TopologicalSpace S] {P : Set S} {F E : Type*} [Fintype F] [DecidableEq E]
    (T : Surface.PuncturedIdealTriangulation S P F E) :
    Matrix T.Arc T.Arc ℤ :=
  T.toIdealTriangulation.signedAdjacency

namespace Cluster

open Classical in
/-- The matrix `B` is the *adjacency matrix of a triangulated bordered surface*, and its quiver a
surface quiver: there are a bordered surface with marked points `(S, M)` and an ideal
triangulation `T` of it such that `B` becomes `B(T)` when the indices of `B` are identified
with the arcs of `T`.

See more: fst-skew-symmetric-cluster p.3
See more: fomin-shapiro-thurston-triangulated-surfaces p.14
Convention: the surface is a compact connected `C¹` manifold charted on the closed half-plane, with some orientation; which sides follow clockwise is read in the orientation that the triangles induce, which is that one or its opposite, and with the opposite one `(S, M)` is again bordered. -/
def IsSurfaceMatrix {V : Type*} (B : Matrix V V ℤ) : Prop :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
    ⟨finrank_euclideanSpace_fin⟩
  ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
    (_ : ConnectedSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
    (_ : IsManifold (𝓡∂ 2) 1 S) (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S)
    (F E : Type) (_ : Fintype F) (T : Surface.PuncturedIdealTriangulation S (M : Set S) F E),
    MarkedSurface.IsBordered o M ∧
      ∃ e : V ≃ T.Arc,
        Matrix.reindex e e B = T.signedAdjacency

end Cluster
