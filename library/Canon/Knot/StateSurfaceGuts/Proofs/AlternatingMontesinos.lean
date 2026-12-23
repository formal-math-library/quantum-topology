/-
The guts of alternating and Montesinos state surfaces: proof.
-/
import Canon.Knot.StateSurfaceGuts.Statements
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.Alternating
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.Coloured
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.GutsCount
import Canon.Lemmas.Diagram.PresentsPlanar

/-!
# Guts of alternating and Montesinos state surfaces

In both classes no complex disc is needed, so the count of the guts gives the penultimate
coefficient alone.

## Main result

* `Knot.negEulerCharacteristic_guts_of_alternating_or_montesinos_proved`
-/

open scoped Manifold
open Metric AlgebraicTopology Manifold3 SkeinStructure SkeinStructure.Guts
open StatementNotions.StateSurfaceGuts

noncomputable section

-- so that the charts of `EuclideanSpace` are the model space itself, as in the statements
attribute [local instance 2000] chartedSpaceSelf

namespace Knot

/-- **Guts of alternating and Montesinos state surfaces.**

Route: Futer, Kalfagianni and Purcell, from their formula for all adequate diagrams,
`StatementNotions.StateSurfaceGuts.negEulerCharacteristic_guts_add_eq`.  Their theorems that no
complex disc is needed, for alternating diagrams because each two-edge loop lies in a twist region
(`FurtherTheory.IsTwistReduced.twoEdgeLoopsInTwistRegions`) and for Montesinos diagrams, are
`StatementNotions.StateSurfaceGuts.complexDiscNumber_eq_zero`.  The lemma of Dasbach and Lin, with
the loop through the positive tangles, is `SkeinStructure.Guts.diagram_clauses`; that `|β'_N|` does
not depend on the colour is `SkeinStructure.Guts.exists_isLowestNormalisation_abs_coeff`.

Departures: no bigon is removed from the diagram.  Instead, strips of the upper ball between the
same two upper faces are joined to each other through white bigons
(`SkeinStructure.Guts.StateMap.hasJoinedStrips_of_hypotheses`), so discs parallel to bigons suffice.
The characteristic submanifold is not taken from Jaco, Shalen and Johannson but built from discs
(`SkeinStructure.Guts.DiscSystem.exists_isNormalFibred_realises`), and a diagram without crossings
is treated by itself (`SkeinStructure.Guts.exists_drawing_of_crossingless`). -/
theorem negEulerCharacteristic_guts_of_alternating_or_montesinos_proved {n : ℕ}
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (P : Diagram.PD) (o : P.Orientation) (hK : P.IsDiagramOfSphere o K)
    (hP : (P.IsConnected ∧ P.IsPrime ∧ P.IsReduced ∧ FurtherTheory.IsTwistReduced P ∧
        P.IsAlternating) ∨
      ∃ r : List ℚ, FurtherTheory.IsAdmissibleMontesinos P r ∧ 3 ≤ r.countP (fun q => 0 < q)) :
    P.IsAAdequate ∧ FurtherTheory.complexDiscNumber P = 0 ∧
    (∃ k : ℤ, IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k) ∧
    (∃ (D : Diagram.PlaneDiagram n)
        (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (F : Set (EuclideanSpace ℝ (Fin 3))),
      K.IsotopicB L.toSphere ∧ P.Presents o D ∧ D.IsAllAStateSurface L F) ∧
    ∀ k : ℤ, IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k →
      ((LinkPoly.jones P o).coeff (k + 2) = 0 ↔
        (P.reducedStateGraph fun _ : Fin P.numCrossings => false).Loopless ∧
          (P.reducedStateGraph fun _ : Fin P.numCrossings => false).toSimpleGraph.IsTree) ∧
      |(LinkPoly.jones P o).coeff (k + 2)| =
        1 + ((P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard : ℤ) -
          Nat.card (P.Circle fun _ : Fin P.numCrossings => false) ∧
      ((∃ r : List ℚ, FurtherTheory.IsAdmissibleMontesinos P r ∧
          3 ≤ r.countP (fun q => 0 < q)) →
        (LinkPoly.jones P o).coeff (k + 2) ≠ 0) ∧
      (∀ N : ℕ, 2 ≤ N → ∃ J : Polynomial ℤ,
        LinkPoly.IsLowestNormalisation (LinkPoly.coloredJonesRatio P o N) J ∧
        |J.coeff 1| = |(LinkPoly.jones P o).coeff (k + 2)|) ∧
      ∀ D : Diagram.PlaneDiagram n, P.Presents o D →
        (∃ (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
            (F : Set (EuclideanSpace ℝ (Fin 3))), D.IsAllAStateSurface L F) ∧
        ∀ (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
          (F : Set (EuclideanSpace ℝ (Fin 3))), D.IsAllAStateSurface L F →
          (∀ U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
            IsOpen U → L.toSphere.carrier ⊆ U →
              ∃ E, L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E ∧ Eᶜ ⊆ U) ∧
          ∀ E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
            L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E →
            (∃ (X : Type) (_ : TopologicalSpace X) (π : X → E),
              IsCutAlongSurface (Subtype.val ⁻¹' (stereoInv '' F)) π) ∧
            ∀ (X : Type) [TopologicalSpace X] (π : X → E),
              IsCutAlongSurface (Subtype.val ⁻¹' (stereoInv '' F)) π →
                (∃ C, IsCharacteristicSubmanifold
                  (π ⁻¹' (Subtype.val ⁻¹' (stereoInv '' F))) C) ∧
                ∀ (C : Set X)
                  (hC : IsCharacteristicSubmanifold
                    (π ⁻¹' (Subtype.val ⁻¹' (stereoInv '' F))) C),
                  (LinkPoly.jones P o).coeff (k + 2) ≠ 0 →
                    (negEulerCharacteristic ↥(guts hC) : ℤ) =
                        |(LinkPoly.jones P o).coeff (k + 2)| - 1 ∧
                      |(LinkPoly.jones P o).coeff (k + 2)| - 1 =
                        ((P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard :
                            ℤ) -
                          Nat.card (P.Circle fun _ : Fin P.numCrossings => false) := by
  have hP' := hypotheses_of_hypotheses hP
  have h0 := complexDiscNumber_eq_zero o hP
  obtain ⟨hc, hA⟩ := isConnected_and_isAAdequate hP'
  obtain ⟨-, hex, hclauses⟩ := diagram_clauses o hP'
  refine ⟨hA, h0, hex, exists_drawing_isotopic K hK, fun k hk => ?_⟩
  obtain ⟨htree, habs, hmont⟩ := hclauses k hk
  refine ⟨htree, habs, hmont,
    fun N hN => exists_isLowestNormalisation_abs_coeff o hc hA hk hN, fun D hD =>
      ⟨(StateSurface.exists_adapted_surface D).imp fun _ => .imp fun _ => And.left,
        fun L F hF => ⟨exists_isExteriorAdaptedTo_of_isAllAStateSurface hF, fun E hE => ?_⟩⟩⟩
  obtain ⟨hcut, hall⟩ :=
    negEulerCharacteristic_guts_add_eq hD hc hA
      (or_iff_not_imp_left.2 (natCard_circle_le_numCrossings_of_hypotheses o hK.isPlanar hP'))
      L F E hF hE
  refine ⟨hcut, fun X _ π hπ => ⟨(hall X π hπ).1, fun C hC hne => ?_⟩⟩
  have hpos := Int.one_le_abs hne
  have h := (hall X π hπ).2 C hC (by omega)
  omega

end Knot

end
