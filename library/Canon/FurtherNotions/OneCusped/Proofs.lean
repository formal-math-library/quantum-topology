/-
One-cusped manifolds in terms of their ideal triangulations: proof.
-/
import Canon.Lemmas.ComparisonTheorems.OneCusped.CuspTriangulation
import Canon.Lemmas.ComparisonTheorems.OneCusped.Proofs.BoundarySurface
import Canon.Lemmas.ComparisonTheorems.OneCusped.Proofs.BoundaryTorus
import Canon.Lemmas.Links3.Proofs.SingularHomology.EulerChar
import Canon.FurtherNotions.OneCusped.Statements

/-!
# Proof that one-cusped manifolds are those with one-cusped ideal triangulations
-/

open TopManifold TuraevViro

namespace ComparisonTheorems.OneCusped

/-- One-cusped manifolds by their ideal triangulations.

Route: the count of the source text.  The truncation triangles make up the boundary
(`ComparisonTheorems.OneCusped.exists_homeomorph_boundary`); with `2e` vertices, `6t` sides and `4t`
triangles it has the Euler characteristic `2e - 2t`
(`ComparisonTheorems.OneCusped.hasEulerChar_boundary`), which vanishes for a torus, so that `e = t`.
Conversely one class of vertices gives a connected boundary
(`ComparisonTheorems.OneCusped.isConnected_boundary_iff`), and the classification of the surfaces glued
from triangles makes it a torus when `e = t`
(`SpineCalculus.Peripheral.nonempty_homeomorph_cuspTorus`). -/
theorem isOneCuspedManifold_iff_isOneCusped_proved {M : Type} [TopologicalSpace M] [CompactSpace M]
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
  obtain ⟨C, -, hC, -⟩ := exists_cuspTriangulation hT
  obtain ⟨h2, ho⟩ := isClosedManifold_boundary hM o
  refine ⟨⟨_, C, ?_, card_triangleSide⟩, h2, ho,
    (Published3.Links.ReducedEuler.hasEulerChar_iff.1 (hasEulerChar_boundary hT)).2.2, ?_,
    fun h => (isOneCusped_iff_nonempty_homeomorph hT).2 h.torus,
    fun h => ⟨hM, inferInstance, inferInstance, ⟨o⟩, (isOneCusped_iff_nonempty_homeomorph hT).1 h⟩⟩
  · rw [← Set.image_univ, Set.ncard_image_of_injective _ hC, Set.ncard_univ,
      Nat.card_eq_fintype_card, GluedTetrahedra.card_cuspVertex hT]
  rw [← isConnected_iff_connectedSpace, isConnected_boundary_iff hT, Nat.card_eq_one_iff_exists]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨Quot.mk _ x, Quot.ind fun y => (Quot.eqvGen_sound (hx y)).symm⟩
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := Quot.exists_rep x
    exact ⟨x, fun y => Quot.eqvGen_exact (hx (Quot.mk _ y)).symm⟩

end ComparisonTheorems.OneCusped
