/-
The library's ideal triangulations are those of the source.
-/
import Canon.Surface.ProjectivePlane
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Canon.TuraevViro.IdealTriangulation
import Canon.TuraevViro.IdealTriangulation.ConeNeighbourhood
import Canon.TuraevViro.IdealTriangulation.Coordinates
import Canon.TuraevViro.IdealTriangulation.Euclidean
import Canon.TuraevViro.IdealTriangulation.ReversedEdge

/-!
# Ideal triangulations of 3-manifolds

The library presents an ideal triangulation by a finite set of tetrahedra, their sides matched in
pairs, and a permutation of the four vertices for each pair.  The source glues truncated Euclidean
tetrahedra by affine homeomorphisms of their hexagonal faces and asks that the space obtained is a
3-manifold.  The theorem of this file says that the two notions agree.

* `ComparisonTheorems.isIdeal_iff_exists_idealTriangulation`
-/

open Topology TopManifold TuraevViro

namespace ComparisonTheorems

open IdealTriangulation

/-- **Ideal triangulations of 3-manifolds** (after Detcherry, Kalfagianni and Yang, Section 2).  Let
the space `M` be glued from tetrahedra as the data `T` say.  If every vertex of every tetrahedron is
truncated, then:

1. `M` is compact, Hausdorff and second countable;
2. `M` is a 3-manifold with boundary if and only if no edge is reversed;
3. the image `p` of the midpoint of a reversed edge has arbitrarily small neighbourhoods
   homeomorphic to the open cone on the projective plane, and no neighbourhood homeomorphic to an
   open subset of the closed half-space of `ℝ³`;
4. if no edge is reversed, the boundary of `M` is made of the truncation triangles;
5. the boundary of `M` is not empty as soon as there is a tetrahedron.

The data `T` are ideal in the sense of the library if and only if they present `M` as an ideal
triangulation in the sense of the source: the tetrahedra of `T` are those of an ideal triangulation
`S` of `M` by truncated Euclidean tetrahedra, with the same barycentric coordinates of the points of
`M`.

Catalogue: qt-thm-w-std-bridge-2-27-is-ideal
First proved or stated (we believe): Standard. -/
theorem isIdeal_iff_exists_idealTriangulation {M : Type*} [TopologicalSpace M]
    (T : GluedTetrahedra M) :
    ((∀ t a, T.ideal t a) →
      (CompactSpace M ∧ T2Space M ∧ SecondCountableTopology M) ∧
      (IsTopologicalManifold 3 M ↔ ∀ t b c, ¬ IsReversedEdge T t b c) ∧
      (∀ t b c, IsReversedEdge T t b c →
        ∀ x p, HasCoordinates T t x p → x b = 1 / 2 → x c = 1 / 2 →
          (∃ (P : Type) (_ : TopologicalSpace P), Surface.IsProjectivePlane P ∧
            ∀ U ∈ 𝓝 p, ∃ V ⊆ U, IsOpenConeNeighbourhood p V P) ∧
          ∀ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), p ∉ Φ.source) ∧
      ((∀ t b c, ¬ IsReversedEdge T t b c) →
        boundary 3 M = {p | ∃ t x a, HasCoordinates T t x p ∧ x a = 2 / 3}) ∧
      (Nonempty T.Tet → (boundary 3 M).Nonempty)) ∧
    (T.IsIdeal ↔ ∃ (S : IdealTriangulation M) (e : T.Tet ≃ S.Tet), ∀ t x p,
      HasCoordinates T t x p ↔
        ∃ y : S.piece (e t), (∀ a, (S.vertex (e t)).coord a y = x a) ∧ S.proj ⟨e t, y⟩ = p) :=
  sorry

end ComparisonTheorems
