/-
1-efficient ideal triangulations and the vectors of normal surfaces: proof.
-/
import Canon.Lemmas.NormalEfficiency.Dictionary
import Canon.Lemmas.NormalEfficiency.Proofs.TwoSidedOrientable
import Canon.Lemmas.NormalEfficiency.TruncatedIsotopy
import Canon.FurtherNotions.NormalEfficiency.Statements

/-!
# 1-efficient triangulations and normal coordinates: proof

* `ComparisonTheorems.NormalEfficiency.isOneEfficient_iff_proved`.
-/

namespace ComparisonTheorems.NormalEfficiency

open AlgebraicTopology Manifold3 Surface TopManifold TuraevViro

/-- **1-efficiency in terms of normal coordinates**: the condition on embedded normal surfaces is
the condition on vectors.

Route: Haken's correspondence is `IsNormalSurface.exists_hasCoordinates`, `HasCoordinates.unique`,
`exists_hasCoordinates` and `HasCoordinates.isNormallyIsotopic_iff`.  The Euler characteristic and
the connectedness of a normal surface are `HasCoordinates.eulerCharacteristic_eq` and
`HasCoordinates.connectedSpace_iff`.  Two-sided surfaces are `isTwoSided_iff_of_isClosedManifold`,
the classification of closed surfaces is `types_of_isClosedManifold`, and vertex links are
`IsVertexLinking.nonempty_orientation`.  As in the source, normal spheres and tori suffice
(`isOneEfficient_of_spheres_of_tori`), because a one-sided projective plane or Klein bottle has a
neighbourhood whose boundary is a normal sphere or torus (`isConnected_double`).  Departure: the
twisted interval bundle over the Klein bottle is no exception, because the vector of that boundary
has even entries, so it is not that of a vertex link (`not_isVertexLink_double`). -/
theorem isOneEfficient_iff_proved {M : Type} [TopologicalSpace M] (T : GluedTetrahedra M)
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
  ⟨⟨fun h => isOneEfficient_of_spheres_of_tori hT (fun S hS => (h.1 S hS).1)
      fun S hS => (h.2 S hS).1, isOneEfficient_of_vectors hT⟩,
    fun _ hS => hS.exists_hasCoordinates.imp fun _ hN => ⟨hN, fun _ h => h.unique hN⟩,
    exists_hasCoordinates, fun _ _ _ _ h h' => h.isNormallyIsotopic_iff hT h',
    fun _ _ h => ⟨h.eulerCharacteristic_eq fun ⟨t, b, c, hbc, e⟩ => hr t b c ⟨hbc, e⟩,
      isConnected_iff_connectedSpace.trans h.connectedSpace_iff⟩,
    fun _ _ hX o _ hF hs => isTwoSided_iff_of_isClosedManifold hX o hF hs,
    fun _ _ _ hX => types_of_isClosedManifold hX, fun _ hS => hS.nonempty_orientation hT⟩

end ComparisonTheorems.NormalEfficiency
