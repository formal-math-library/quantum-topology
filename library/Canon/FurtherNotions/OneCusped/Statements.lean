/-
One-cusped manifolds in terms of their ideal triangulations.
-/
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Quinn.EulerChar
import Canon.KnotResurgence.CuspLoop
import Canon.KnotResurgence.CuspLoop.CuspTriangulation
import Canon.KnotResurgence.CuspLoop.OneCuspedManifold
import Canon.TopManifold.Closed

/-!
# One-cusped manifolds and their ideal triangulations

The truncation triangles of an ideal triangulation make up the boundary of the manifold, and
counting them shows from the triangulation alone whether the boundary is a single torus.
-/

open TopManifold TuraevViro

namespace ComparisonTheorems.OneCusped

/-- **One-cusped manifolds by their ideal triangulations.**  Let `T` be an ideal triangulation of a
compact connected oriented 3-manifold `M` with boundary, with `e` edges and `t` tetrahedra, the
faces being glued by orientation-reversing maps.

* The `4t` truncation triangles triangulate the boundary of `M`.  This cusp triangulation has `6t`
  sides, and its `2e` vertices are the ends of the edges of `T`.
* The boundary is a closed orientable surface of Euler characteristic `2e - 2t`.  It is connected
  exactly when the gluings identify all vertices of the tetrahedra.
* The manifold `M` is one-cusped, its boundary being a single torus, exactly when `T` is: all
  vertices of the tetrahedra are identified, and `e = t`.

Catalogue: qt-thm-w-std-bridge-1-12-is-one-cusped
First proved or stated (we believe): Standard. -/
theorem isOneCuspedManifold_iff_isOneCusped {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (hM : IsTopologicalManifold 3 M) (o : Orientation 3 M)
    (T : GluedTetrahedra M) (hT : T.IsOrientedIdeal) :
    (∃ (S : Type) (C : CuspTriangulation T S),
      (Set.range C.vertex).ncard = 2 * Fintype.card T.Edge ∧
      Nat.card S = 6 * Fintype.card T.Tet) ∧
    IsClosedManifold 2 (boundary 3 M) ∧ Nonempty (Orientation 2 (boundary 3 M)) ∧
    AlgebraicTopology.eulerChar (boundary 3 M) =
      2 * Fintype.card T.Edge - 2 * Fintype.card T.Tet ∧
    (ConnectedSpace (boundary 3 M) ↔ Nat.card T.Cusp = 1) ∧
    (IsOneCuspedManifold M ↔ T.IsOneCusped) := by
  sorry

end ComparisonTheorems.OneCusped
