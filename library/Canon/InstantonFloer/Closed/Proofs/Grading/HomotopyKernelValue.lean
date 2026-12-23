/-
The dimension of the kernel along interpolating data in flow potentials.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingSectionTransfer
import Canon.InstantonFloer.Closed.Proofs.Grading.HomotopyKernelIndex
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ChainIndex

/-!
# The kernel against the potentials

Let `f`, `f'` be potentials of the flows that agree, after eight times the functional is added, at
the trivial connection.  Then the difference of the flows to the ends of a solution of
interpolating data is `f` less `f'` plus eight times the drop, its value.  So for regular data
the value is the dimension of the kernel: it is not negative, it is one exactly at index one and
zero exactly without kernel.

## Main results

* `FarTopology.InstantonClosed.cast_finrank_pathSolutions_eq_value`: the dimension is the value.
* `FarTopology.InstantonClosed.isIndexOneSolution_iff_value`: index one is value one.
* `FarTopology.InstantonClosed.kernel_eq_zero_iff_value`: no kernel is value zero.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {δ δ' : ℝ} {f f' : Form M → ℝ}
  (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hadd' : ∀ A A' C (n : ℤ), IsPath A A' C →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P' π' δ' (C t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P' π' A - perturbedChernSimons P' π' A') = f' A' - f' A)
  (hnorm : f 0 + 8 * perturbedChernSimons P π 0 = f' 0 + 8 * perturbedChernSimons P' π' 0)

include hadd hadd' hnorm in
omit [ConnectedSpace M] [CompactSpace M] [T2Space M] in
/-- **The difference of the flows to two connections** in potentials that agree at the trivial
connection. -/
theorem flow_sub_eq_potential {α β : Form M} {C C' : ℝ → Form M} (hC : IsPath 0 α C)
    (hC' : IsPath 0 β C') {n n' : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (fun s => shiftedHessian P π δ (C s)) 0 1 n)
    (hn' : SpectralFlow.IsSpectralFlow (fun s => shiftedHessian P' π' δ' (C' s)) 0 1 n') :
    ((n - n' : ℤ) : ℝ) =
      f α - f' β + 8 * (perturbedChernSimons P π α - perturbedChernSimons P' π' β) := by
  have h := hadd _ _ _ _ hC hn
  have h' := hadd' _ _ _ _ hC' hn'
  push_cast
  linarith

variable (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsSmall P π)
  (hπ' : IsSmall P' π') (hδ : IsShift P π δ) (hδ' : IsShift P' π' δ')
  (H : Homotopy P π P' π') (hreg : H.IsRegular) {α β : Form M}
  (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
  (hβ : β ∈ criticalSet P' π' ∧ IsIrreducible e' β) {A : ℝ → Form M}
  (hflow : H.IsFlowLine α β A)
  (hD : ∀ u ∈ sections e, H.linearizedOperator A u ∈ smoothPaths M)
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hB : ∀ t (v : PairFields e), B t (v : Completion (PairFields e)) =
    (homotopyTerm H t (hflow.1 t) v : Completion (PairFields e)))
  {Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  (hBm : ∀ u : PairFields e, Bm u = ((extendedHessianEnd isConnection_trivial u -
    hessianEnd P π hα.1.1 u : PairFields e) : Completion (PairFields e)))
  {Bp : Completion (PairFields e') →L[ℝ] Completion (PairFields e')}
  (hBp : ∀ u : PairFields e', Bp u = ((extendedHessianEnd isConnection_trivial u -
    hessianEnd P' π' hβ.1.1 u : PairFields e') : Completion (PairFields e')))
  (hm : Tendsto B atBot (𝓝 Bm))
  (hp : Tendsto B atTop (𝓝 (movedTerm e e' isConnection_trivial Bp)))
  (hsec : ∀ x : ℝ →ᵇ Completion (PairFields e),
    IsWeakPath toCompletion (movingHessian e H.frame) B 0 x →
      ∃ u : smoothPaths M, (u : PairPath M) ∈ sections e ∧
        (∀ t, H.linearizedOperator A (u : PairPath M) t = 0) ∧
          ∀ t, (movingField H u t : Completion (PairFields e)) = x t)
  (hsec' : ∀ B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
    (∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) → ∀ x : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (fun t => movingHessian e H.frame (-t)) B' 0 x →
        ∃ c : smoothPaths M, (c : PairPath M) ∈ sections e ∧
          ∀ t, (smoothField e c t : Completion (PairFields e)) = x (-t))

include hδ hδ' hα hβ hBm hBp hm hp in
omit [ConnectedSpace M] in
/-- The bounded solutions of the moving equation have finite dimension. -/
theorem finiteDimensional_pathSolutions :
    FiniteDimensional ℝ (pathSolutions toCompletion (movingHessian e H.frame) B) := by
  have hA0 : movingHessian e H.frame 0 =
      -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial) := by
    rw [movingHessian, H.frame_left 0 le_rfl, frameHessian_self]
  have hαi : Function.Injective (hessianEnd P π hα.1.1) := by
    simpa using injective_hessianEnd_sub P π hα.1.1 hδ hα (c := 0) (left_mem_Icc.2 hδ.1.le)
  have hβi : Function.Injective (hessianEnd P' π' hβ.1.1) := by
    simpa using injective_hessianEnd_sub P' π' hβ.1.1 hδ' hβ (c := 0) (left_mem_Icc.2 hδ'.1.le)
  obtain ⟨Gm, hGm⟩ := exists_isEndOperator_hessian isConnection_trivial hα.1.1 hαi hBm
  rw [← hA0] at hGm
  obtain ⟨G', hG'⟩ := exists_isEndOperator_hessian isConnection_trivial hβ.1.1 hβi hBp
  obtain ⟨Gp, hGp⟩ :=
    exists_isEndOperator_movingHessian e e' isConnection_trivial (H.frame_right 1 le_rfl) hG'
  obtain ⟨K, hK, hsol⟩ := exists_finiteDimensional_solutions_symmetric
    (inner_movingHessian (e := e) H.frame)
    (eventually_norm_movingHessian_sub_le H.frame H.smooth_frame) hGp hGm (a := 1)
    (fun t ht => by rw [movingHessian, movingHessian, H.frame_right t ht,
      H.frame_right 1 le_rfl])
    (fun t ht => by rw [movingHessian, movingHessian, H.frame_left t (by linarith),
      H.frame_left 0 le_rfl])
    (exists_le_of_tendsto_atTop hp) (exists_le_of_tendsto_atBot hm)
    (exists_eigenBasis_movingHessian H.frame)
  exact Submodule.finiteDimensional_of_le (show pathSolutions _ _ B ≤ K from fun v hv => hsol v hv)

include hadd hadd' hnorm hM hπ hπ' hδ hδ' hreg hα hβ hflow hD hB hBm hBp hm hp hsec hsec'

/-- **The dimension is the value.** -/
theorem cast_finrank_pathSolutions_eq_value :
    (finrank ℝ (pathSolutions toCompletion (movingHessian e H.frame) B) : ℝ) =
      f α - f' β + 8 * (perturbedChernSimons P π α - perturbedChernSimons P' π' β) := by
  have hC := isPath_segment (M := M) isConnection_trivial hα.1.1
  have hC' := isPath_segment (M := M) isConnection_trivial hβ.1.1
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_shiftedHessian P π δ hC
  obtain ⟨n', hn'⟩ := exists_isSpectralFlow_shiftedHessian P' π' δ' hC'
  rw [← flow_sub_eq_potential hadd hadd' hnorm hC hC' hn hn',
    ← finrank_pathSolutions_eq_flow_sub H hflow.1 hB hM hπ hπ' hα hβ hflow hreg hD hBm hBp hm hp
      hsec hsec' hC hC' hδ hδ' hn hn', Int.cast_natCast]

/-- **The value is not negative.** -/
theorem value_nonneg :
    0 ≤ f α - f' β + 8 * (perturbedChernSimons P π α - perturbedChernSimons P' π' β) :=
  (Nat.cast_nonneg _).trans_eq (cast_finrank_pathSolutions_eq_value hadd hadd' hnorm hM hπ hπ' hδ
    hδ' H hreg hα hβ hflow hD hB hBm hBp hm hp hsec hsec')

/-- **Index one is value one.** -/
theorem isIndexOneSolution_iff_value :
    IsIndexOneSolution H α β A ↔
      f α - f' β + 8 * (perturbedChernSimons P π α - perturbedChernSimons P' π' β) = 1 := by
  rw [← cast_finrank_pathSolutions_eq_value hadd hadd' hnorm hM hπ hπ' hδ hδ' H hreg hα hβ hflow
    hD hB hBm hBp hm hp hsec hsec', Nat.cast_eq_one,
    isIndexOneSolution_iff_finrank H hflow.1 hB hsec hflow]

/-- **No kernel is value zero.** -/
theorem kernel_eq_zero_iff_value :
    (∀ u ∈ sections e, H.linearizedOperator A u = 0 → u = 0) ↔
      f α - f' β + 8 * (perturbedChernSimons P π α - perturbedChernSimons P' π' β) = 0 := by
  rw [← cast_finrank_pathSolutions_eq_value hadd hadd' hnorm hM hπ hπ' hδ hδ' H hreg hα hβ hflow
    hD hB hBm hBp hm hp hsec hsec', Nat.cast_eq_zero]
  refine ⟨finrank_pathSolutions_eq_zero H hsec, fun h u hu hDu => ?_⟩
  have := finiteDimensional_pathSolutions hδ hδ' H hα hβ hBm hBp hm hp
  set us : smoothPaths M := ⟨u, ⟨⟨hu.1, hu.2.1⟩, hu.2.2.1⟩⟩
  obtain ⟨x, hx, hxw, -⟩ :=
    exists_isStrongPath_movingField H hflow.1 hB (u := us) hu (congrFun hDu)
  have h0 : x = 0 :=
    congrArg Subtype.val (finrank_zero_iff_forall_zero.1 h (⟨x, hxw⟩ : pathSolutions _ _ B))
  exact congrArg Subtype.val ((injective_pathPairFields (e := e) (F := H.frame))
    (a₁ := us) (a₂ := 0) (funext fun t => Completion.coe_injective _
      ((hx t).symm.trans (by simp [h0, Completion.coe_zero]))))

end FarTopology.InstantonClosed

end
