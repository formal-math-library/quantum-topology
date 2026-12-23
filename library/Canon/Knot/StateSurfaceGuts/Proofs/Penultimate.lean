/-
The guts and the penultimate Jones coefficient of an adequate diagram: proof.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.CodeClauses
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.GutsCount
import Canon.Knot.StateSurfaceGuts.Statements
import Canon.Lemmas.SkeinStructure.StateSurface.BracketTop

/-!
# Guts and the penultimate coefficient

The penultimate coefficient is read off the reduced state graph, and so are the guts of every cut
exterior, up to the complex discs of the upper polyhedron.

## Main result

* `Knot.negEulerCharacteristic_guts_add_complexDiscNumber_proved`
-/

open scoped Manifold
open Metric AlgebraicTopology Manifold3 SkeinStructure SkeinStructure.Guts
open StatementNotions.StateSurfaceGuts

noncomputable section

-- so that the charts of `EuclideanSpace` are the model space itself, as in the statements
attribute [local instance 2000] chartedSpaceSelf

namespace Knot

/-- **Guts and the penultimate coefficient.**

Route: Futer, Kalfagianni and Purcell.  Their formula `χ₋(guts) + ‖E_c‖ = χ₋(G'_A)` is
`StatementNotions.StateSurfaceGuts.negEulerCharacteristic_guts_add_eq`, from the prime polyhedral
decomposition in `FurtherTheory.exists_bundleModel`.  The lemma of Dasbach and Lin,
`|β'| = 1 - χ(G'_A)`, is `SkeinStructure.StateGraph.abs_coeff_jones_add_two`, and the top of the
bracket is `SkeinStructure.StateGraph.unitCircleBracket_top`.  That all diagrams of the link have
the same Jones polynomial is `LinkPoly.jones_eq_of_isDiagramOf_of_isotopic`.  Departures: the
characteristic submanifold is not taken from Jaco, Shalen and Johannson but built from the prime
system of discs (`SkeinStructure.Guts.DiscSystem.exists_isNormalFibred_realises`), and its bundle
part is counted by the gaps of the discs, without a spanning family of product discs
(`SkeinStructure.Guts.neg_eulerCharacteristic_intervalBundlePart_eq_of_isLabelled`).  That all
drawings and tubes give the same guts is proved by homeomorphisms
(`StatementNotions.StateSurfaceGuts.exists_homeomorph_allAStateSurface` and
`StatementNotions.StateSurfaceGuts.exists_homeomorph_cut_of_homeomorph`). -/
theorem negEulerCharacteristic_guts_add_complexDiscNumber_proved {n : ℕ}
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (P : Diagram.PD) (o : P.Orientation) (hK : P.IsDiagramOfSphere o K) (hc : P.IsConnected)
    (hA : P.IsAAdequate) :
    (∃ k : ℤ, IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k ∧
      |(LinkPoly.jones P o).coeff k| = 1) ∧
    (∀ (P' : Diagram.PD) (o' : P'.Orientation), P'.IsDiagramOfSphere o' K →
      LinkPoly.jones P' o' = LinkPoly.jones P o) ∧
    (∀ M : ℤ,
      M = P.numCrossings + 2 * (P.numCircles fun _ : Fin P.numCrossings => false : ℕ) - 2 →
      |(LinkPoly.unitCircleBracket P).coeff M| = 1 ∧
      (∀ j, (LinkPoly.unitCircleBracket P).coeff j ≠ 0 → j ≤ M ∧ 4 ∣ M - j) ∧
      ∀ k : ℤ, IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k →
        |(LinkPoly.unitCircleBracket P).coeff (M - 4)| =
          |(LinkPoly.jones P o).coeff (k + 2)|) ∧
    (∃ (D : Diagram.PlaneDiagram n)
        (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (F : Set (EuclideanSpace ℝ (Fin 3))),
      K.IsotopicB L.toSphere ∧ P.Presents o D ∧ D.IsAllAStateSurface L F) ∧
    ∀ k : ℤ, IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k →
      (LinkPoly.jones P o).coeff (k + 2) ≠ 0 →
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
                  (negEulerCharacteristic ↥(guts hC) : ℤ) + FurtherTheory.complexDiscNumber P =
                    |(LinkPoly.jones P o).coeff (k + 2)| - 1 := by
  obtain ⟨hlead, hinv⟩ := code_clauses K hK hc hA
  refine ⟨hlead, hinv, fun M hM => StateGraph.unitCircleBracket_top o hc hA M hM,
    exists_drawing_isotopic K hK, fun k hk hne D hD =>
      ⟨(StateSurface.exists_adapted_surface D).imp fun _ => .imp fun _ => And.left,
        fun L F hF => ⟨exists_isExteriorAdaptedTo_of_isAllAStateSurface hF, fun E hE => ?_⟩⟩⟩
  have habs := StateGraph.abs_coeff_jones_add_two o hc hA hk
  have hpos := Int.one_le_abs hne
  obtain ⟨hcut, hall⟩ :=
    negEulerCharacteristic_guts_add_eq hD hc hA
      (.inr (natCard_circle_le_numCrossings_of_coeff_ne_zero o hc hA hk hne)) L F E hF hE
  refine ⟨hcut, fun X _ π hπ => ⟨(hall X π hπ).1, fun C hC => ?_⟩⟩
  rw [(hall X π hπ).2 C hC (by omega), habs]
  ring

end Knot

end
