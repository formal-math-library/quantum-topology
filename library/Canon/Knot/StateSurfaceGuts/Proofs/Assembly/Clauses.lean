/-
The clauses of the guts theorems on the diagram, the drawing and one cut exterior.
-/
import Canon.Knot.StateSurface.Proofs.Model.Exterior
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.Formula
import Canon.Knot.StateSurfaceGuts.Proofs.DiagramClauses

/-!
# Assembling the guts theorems

The clauses of the two theorems that are about the code and the drawing, and the two clauses on one
cut exterior derived from the Euler characteristics and the bounds on complex discs.

## Main results

* `SkeinStructure.Guts.exists_drawing_isotopic`: a drawing with an all-`A` state surface.
* `SkeinStructure.Guts.exists_complexDiscNumber_eq_abs_coeff`: the formula of the first theorem.
* `SkeinStructure.Guts.isLeastComplexDiscs_zero_and_eq`: the formula of the second theorem.
-/

open Set Metric AlgebraicTopology Manifold3
open scoped Manifold

noncomputable section

namespace SkeinStructure.Guts

variable {n : ℕ} (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
  {P : Diagram.PD} {o : P.Orientation}

/-- A link of the sphere with a diagram is isotopic to one drawn with an all-`A` state surface. -/
theorem exists_drawing_isotopic (hK : P.IsDiagramOfSphere o K) :
    ∃ (D : Diagram.PlaneDiagram n)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (F : Set (EuclideanSpace ℝ (Fin 3))),
      K.IsotopicB L.toSphere ∧ P.Presents o D ∧ D.IsAllAStateSurface L F := by
  obtain ⟨D, L, F, -, hKL, hD, hF, -⟩ := StateSurface.exists_adapted_drawing K hK
  exact ⟨D, L, F, hKL, hD, hF⟩

variable {X : Type} [TopologicalSpace X] {A C : Set X} {𝓛 : Set (Set X)} {k : ℤ}

/-- **The first theorem on one cut exterior.** If the guts have `χ₋ = χ(B) - χ(X)`, the cut
exterior has `χ = v - c` and the least number of complex discs lies between the bounds
`-χ(B) - (c - e')`, then `χ₋(guts) + ‖E_c‖ = |β'| - 1`. -/
theorem exists_complexDiscNumber_eq_abs_coeff (hc : P.IsConnected) (hA : P.IsAAdequate)
    (hk : IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k)
    (hC : IsCharacteristicSubmanifold A C)
    (hguts : (negEulerCharacteristic ↥(guts hC) : ℤ) =
      eulerCharacteristic ↥(intervalBundlePart A C) - eulerCharacteristic X)
    (hX : eulerCharacteristic X =
      (Nat.card (P.Circle fun _ : Fin P.numCrossings => false) : ℤ) - P.numCrossings)
    (hlow : ∀ 𝓔 : Finset (Set X), Spans A (intervalBundlePart A C) 𝓔 →
      -eulerCharacteristic ↥(intervalBundlePart A C) - ((P.numCrossings : ℤ) -
          (P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard) ≤
        ((complexDiscs A 𝓛 (𝓔 : Set (Set X))).ncard : ℤ))
    (hup : ∃ 𝓔 : Finset (Set X), Spans A (intervalBundlePart A C) 𝓔 ∧
      ((complexDiscs A 𝓛 (𝓔 : Set (Set X))).ncard : ℤ) ≤
        -eulerCharacteristic ↥(intervalBundlePart A C) - ((P.numCrossings : ℤ) -
          (P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard)) :
    ∃ m : ℕ, IsLeastComplexDiscs A (intervalBundlePart A C) 𝓛 m ∧
      (negEulerCharacteristic ↥(guts hC) : ℤ) + m =
        |(LinkPoly.jones P o).coeff (k + 2)| - 1 := by
  obtain ⟨m, hm, h⟩ := exists_isLeastComplexDiscs_add_eq hC hguts hX hlow hup
  refine ⟨m, hm, ?_⟩
  rw [h, StateGraph.abs_coeff_jones_add_two o hc hA hk]
  ring

/-- **The second theorem on one cut exterior.** If moreover some spanning family has no complex
disc, the least number of complex discs is `0`, and when `β'` is not zero
`χ₋(guts) = |β'| - 1 = e' - v`. -/
theorem isLeastComplexDiscs_zero_and_eq (hc : P.IsConnected) (hA : P.IsAAdequate)
    (hk : IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k)
    (hC : IsCharacteristicSubmanifold A C)
    (hnone : ∃ 𝓔 : Finset (Set X), Spans A (intervalBundlePart A C) 𝓔 ∧
      complexDiscs A 𝓛 (𝓔 : Set (Set X)) = ∅)
    (hsum : (LinkPoly.jones P o).coeff (k + 2) ≠ 0 → ∃ m : ℕ, IsLeastComplexDiscs A (intervalBundlePart A C) 𝓛 m ∧
      (negEulerCharacteristic ↥(guts hC) : ℤ) + m = |(LinkPoly.jones P o).coeff (k + 2)| - 1) :
    IsLeastComplexDiscs A (intervalBundlePart A C) 𝓛 0 ∧ ((LinkPoly.jones P o).coeff (k + 2) ≠ 0 →
      (negEulerCharacteristic ↥(guts hC) : ℤ) = |(LinkPoly.jones P o).coeff (k + 2)| - 1 ∧
        |(LinkPoly.jones P o).coeff (k + 2)| - 1 =
          ((P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard : ℤ) -
            Nat.card (P.Circle fun _ : Fin P.numCrossings => false)) := by
  obtain ⟨𝓔, h𝓔, hl⟩ := hnone
  have h0 : IsLeastComplexDiscs A (intervalBundlePart A C) 𝓛 0 := by
    refine isLeastComplexDiscs_iff.2 ⟨⟨𝓔, h𝓔, ?_⟩, fun _ _ => Nat.zero_le _⟩
    rw [hl, ncard_empty]
  refine ⟨h0, fun hne => ?_⟩
  obtain ⟨m, hm, h⟩ := hsum hne
  obtain rfl := hm.unique h0
  refine ⟨by simpa using h, ?_⟩
  rw [StateGraph.abs_coeff_jones_add_two o hc hA hk]
  ring

end SkeinStructure.Guts

end
