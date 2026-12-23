/-
1-efficient ideal triangulations and the vectors of normal surfaces: statement.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.ThreeDIndex.NormalSurface.Efficiency
import Canon.TopManifold.Basic
import Canon.TopManifold.Orientation
import Canon.TopManifold.Submanifold
import Canon.TuraevViro.IdealTriangulation.ReversedEdge

/-!
# 1-efficient triangulations and normal coordinates

An ideal triangulation is 1-efficient when it has no normal spheres, projective planes, Klein
bottles or tori except the links of the ideal vertices.  Normal surfaces are given, up to normal
isotopy, by the vectors that solve the matching equations, and the types of these surfaces can be
read from their Euler characteristics.  So 1-efficiency is a condition on vectors.

* `ComparisonTheorems.NormalEfficiency.isOneEfficient_iff`.
-/

namespace ComparisonTheorems.NormalEfficiency

open AlgebraicTopology Manifold3 Surface TopManifold TuraevViro

/-- **1-efficiency in terms of normal coordinates.**  Let `T` be an ideal triangulation of an
orientable 3-manifold `M`, its tetrahedra numbered compatibly with an orientation.  Then `T` is
1-efficient, as a condition on the normal surfaces embedded in `M`, if and only if every connected
admissible integer solution of the matching equations whose Euler characteristic is not negative has
Euler characteristic zero and is the link of an ideal vertex.  This rests on the following facts:

* every normal surface has exactly one vector, every vector is that of a normal surface, and two
  normal surfaces are normally isotopic exactly when their vectors are equal;
* the Euler characteristic and the connectedness of a normal surface are those of its vector;
* a closed surface in an orientable 3-manifold is two-sided exactly when it is orientable, so
  projective planes and Klein bottles are one-sided there;
* a connected closed surface has Euler characteristic at most 2, with equality for the sphere only;
  it is 1 for the projective plane only and 0 for the torus and the Klein bottle only;
* the vertex-linking surfaces in `M` are orientable, so they are no Klein bottles.

Catalogue: qt-thm-w-std-bridge-2-16-is-one-efficient

Convention: a closed surface embedded in a 3-manifold is locally flat; otherwise it may be orientable without being two-sided.  That no edge is glued to itself reversed is a hypothesis of the source; here it also follows from the numbering.
First proved or stated (we believe): This library. -/
theorem isOneEfficient_iff {M : Type} [TopologicalSpace M] (T : GluedTetrahedra M)
    (hT : T.IsOrientedIdeal) (hr : ∀ t b c, ¬IdealTriangulation.IsReversedEdge T t b c) :
    (IsOneEfficient T ↔ T.IsOneEfficient) ∧
      (∀ S : Set M, IsNormalSurface T S → ∃! N, HasCoordinates T S N) ∧
      (∀ N : T.NormalSurface, ∃ S, HasCoordinates T S N) ∧
      (∀ S S' N N', HasCoordinates T S N → HasCoordinates T S' N' →
        (IsNormallyIsotopic T S S' ↔ N = N')) ∧
      (∀ S N, HasCoordinates T S N →
        eulerCharacteristic S = N.eulerChar ∧ (IsConnected S ↔ N.IsConnected)) ∧
      (∀ (X : Type) [TopologicalSpace X], IsTopologicalManifold 3 X → Nonempty (Orientation 3 X) →
        ∀ F : Set X, IsClosedManifold 2 F → IsProperSubmanifold 3 2 F →
          (IsTwoSided F ↔ Nonempty (Orientation 2 F)) ∧
            (IsProjectivePlane F ∨ IsNonorientableOfGenus F 2 → ¬IsTwoSided F)) ∧
      (∀ (X : Type) [TopologicalSpace X] [ConnectedSpace X], IsClosedManifold 2 X →
        eulerCharacteristic X ≤ 2 ∧
          (eulerCharacteristic X = 2 ↔
            Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
          (eulerCharacteristic X = 1 ↔ IsProjectivePlane X) ∧
          (eulerCharacteristic X = 0 ↔
            Nonempty (X ≃ₜ Circle × Circle) ∨ IsNonorientableOfGenus X 2)) ∧
      ∀ S, IsVertexLinking T S → Nonempty (Orientation 2 S) ∧ ¬IsNonorientableOfGenus S 2 :=
  sorry

end ComparisonTheorems.NormalEfficiency
