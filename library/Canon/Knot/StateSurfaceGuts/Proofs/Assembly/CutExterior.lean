/-
The clause of the guts theorems on one cut exterior, from the parts of the proof.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.BoundaryLoops
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.DiscSurface
import Canon.Lemmas.SingularHomology.Betti
import Mathlib.Analysis.Convex.Contractible

/-!
# The clauses on one cut exterior

A cut exterior that is pared and cut into balls by a prime disc system is no ball when there are
as many crossings as state circles, so the system has a disc, every boundary component carries an
essential loop, and the Euler characteristic of the guts is that of the bundle part less that of
the exterior.  With the two bounds on complex discs this gives the formula.

## Main results

* `SkeinStructure.Guts.DiscSystem.zero_lt_of_eulerCharacteristic_nonpos`.
* `SkeinStructure.Guts.exists_complexDiscNumber_of_model`.
-/

open Set Metric AlgebraicTopology Manifold3

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type} [TopologicalSpace X] {S : Set X}

/-- A disc system of a manifold whose Euler characteristic is not `1` has a disc. -/
theorem DiscSystem.zero_lt_of_eulerCharacteristic_nonpos [ConnectedSpace X] {m : ℕ}
    (D : DiscSystem S m) (hχ : eulerCharacteristic X ≤ 0) : 0 < m := by
  refine Nat.pos_of_ne_zero fun hm => ?_
  subst hm
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨a⟩ := D.nonempty_homeomorph_ball x fun i => i.elim0
  have hu : {y : X | ∀ i, y ∉ D.slab i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}} = univ :=
    eq_univ_of_forall fun y i => i.elim0
  rw [hu, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at a
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace X :=
    ((Homeomorph.Set.univ X).symm.trans a).toHomotopyEquiv.contractibleSpace
  have h1 : eulerCharacteristic X = 1 := by
    rw [eulerCharacteristic_eq_sum_range 1 fun n hn =>
      bettiNumber_of_contractibleSpace (by omega) X, Finset.sum_range_one,
      bettiNumber_zero_of_pathConnectedSpace]
    simp
  omega

variable {P : Diagram.PD} {o : P.Orientation} {k : ℤ}
  {A C : Set X} {𝓛 : Set (Set X)}

/-- **The formula on one cut exterior from the model.** In a pared cut exterior with a disc
system with edges, `χ = v - c`, at least as many crossings as circles and both bounds on complex
discs give `χ₋(guts) + ‖E_c‖ = |β'| - 1`. -/
theorem exists_complexDiscNumber_of_model (hc : P.IsConnected) (hA : P.IsAAdequate)
    (hk : IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k)
    (hvc : Nat.card (P.Circle fun _ : Fin P.numCrossings => false) ≤ P.numCrossings)
    (hX : IsPared A) {m : ℕ} (D : DiscSystem A m) (hD : ∀ i, D.sides i ≠ 0)
    (hχ : eulerCharacteristic X =
      (Nat.card (P.Circle fun _ : Fin P.numCrossings => false) : ℤ) - P.numCrossings)
    (hC : IsCharacteristicSubmanifold A C)
    (hlow : ∀ 𝓔 : Finset (Set X), Spans A (intervalBundlePart A C) 𝓔 →
      -eulerCharacteristic ↥(intervalBundlePart A C) - ((P.numCrossings : ℤ) -
          (P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard) ≤
        ((complexDiscs A 𝓛 (𝓔 : Set (Set X))).ncard : ℤ))
    (hup : ∃ 𝓔 : Finset (Set X), Spans A (intervalBundlePart A C) 𝓔 ∧
      ((complexDiscs A 𝓛 (𝓔 : Set (Set X))).ncard : ℤ) ≤
        -eulerCharacteristic ↥(intervalBundlePart A C) - ((P.numCrossings : ℤ) -
          (P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard)) :
    ∃ d : ℕ, IsLeastComplexDiscs A (intervalBundlePart A C) 𝓛 d ∧
      (negEulerCharacteristic ↥(guts hC) : ℤ) + d =
        |(LinkPoly.jones P o).coeff (k + 2)| - 1 := by
  have := hX.t2Space
  have := hX.connectedSpace
  have hm := D.zero_lt_of_eulerCharacteristic_nonpos (by omega)
  exact exists_complexDiscNumber_eq_abs_coeff hc hA hk hC
    (negEulerCharacteristic_guts_eq hC (D.exists_loop_boundary hX hD hm)) hχ hlow hup

end SkeinStructure.Guts

end
