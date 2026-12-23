/-
The value of a solution of regular interpolating data between irreducible critical points.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopySections
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTerm
import Canon.InstantonFloer.Closed.Proofs.Grading.HomotopyKernelValue

/-!
# The value of a solution of regular data

Along a solution of regular interpolating data between irreducible critical points the term is a
path of order zero with exponential limits that have gaps around zero, so the bounded solutions of
both equations are sections.  Hence the value of the solution, the difference of the potentials
plus eight times the drop, is the dimension of the kernel of the linearised operator.

## Main results

* `FarTopology.InstantonClosed.value_nonneg_of_isRegular`: the value is not negative.
* `FarTopology.InstantonClosed.isIndexOneSolution_iff_value_of_isRegular`: index one is value one.
* `FarTopology.InstantonClosed.kernel_eq_zero_iff_value_of_isRegular`: no kernel is value zero.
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
  {δ δ' : ℝ} (H : Homotopy P π P' π') {α β : Form M} {A : ℝ → Form M}
  (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
  (hβ : β ∈ criticalSet P' π' ∧ IsIrreducible e' β) (hflow : H.IsFlowLine α β A)
  (hδ : IsShift P π δ) (hδ' : IsShift P' π' δ')

include hδ hδ' hα hβ hflow in
/-- **The term along a solution between irreducible critical points**, with the sections of the
solutions of both equations. -/
theorem exists_homotopyPath_sections :
    ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hflow.1 t)) B ∧
      Tendsto B atBot (𝓝 (endTerm P π hα.1.1)) ∧
      Tendsto B atTop (𝓝 (movedTerm e e' isConnection_trivial (endTerm P' π' hβ.1.1))) ∧
      (∀ x : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (movingHessian e H.frame) B 0 x →
          ∃ u : smoothPaths M, (u : PairPath M) ∈ sections e ∧
            (∀ t, H.linearizedOperator A (u : PairPath M) t = 0) ∧
              ∀ t, (movingField H u t : Completion (PairFields e)) = x t) ∧
      ∀ B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        (∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) → ∀ x : ℝ →ᵇ Completion (PairFields e),
          IsWeakPath toCompletion (fun t => movingHessian e H.frame (-t)) B' 0 x →
            ∃ c : smoothPaths M, (c : PairPath M) ∈ sections e ∧
              ∀ t, (smoothField e c t : Completion (PairFields e)) = x (-t) := by
  obtain ⟨B, C, κ, hκ, hB, hKm, hKp, hm, hp⟩ := exists_homotopyPath H α β hflow hα.1.1 hβ.1.1
  have hαi : Function.Injective (hessianEnd P π hα.1.1) := by
    simpa using injective_hessianEnd_sub P π hα.1.1 hδ hα (c := 0) (left_mem_Icc.2 hδ.1.le)
  have hβi : Function.Injective (hessianEnd P' π' hβ.1.1) := by
    simpa using injective_hessianEnd_sub P' π' hβ.1.1 hδ' hβ (c := 0) (left_mem_Icc.2 hδ'.1.le)
  obtain ⟨μm, -, hgm⟩ := exists_isEndGap_hessian (P := P) (π := π) isConnection_trivial hα.1.1
    hαi (endTerm_coe (P := P) (π := π) hα.1.1)
  obtain ⟨μp, -, hgp⟩ := exists_isEndGap_hessian (P := P') (π := π') isConnection_trivial
    hβ.1.1 hβi (endTerm_coe (P := P') (π := π') hβ.1.1)
  have hgp' := isEndGap_movingHessian e e' isConnection_trivial (H.frame_right 1 le_rfl) hgp
  have hgm' : IsEndGap toCompletion (movingHessian e H.frame (-1)) (endTerm P π hα.1.1) μm := by
    have hA0 : movingHessian e H.frame (-1) = -(toCompletion (S := PairFields e) ∘ₗ
        extendedHessianEnd (e := e) isConnection_trivial) := by
      rw [movingHessian, H.frame_left (-1) (by norm_num), frameHessian_self]
    rw [hA0]
    exact hgm
  exact ⟨B, hB, hm, hp, fun x hx => exists_sections_eq_homotopy H hflow.1 hB hκ hKp hKm hgp' hgm'
    hx, fun B' hadj x hx => exists_sections_eq_adjoint H hflow.1 hB hκ hKp hKm hgp' hgm' hadj hx⟩

variable {f f' : Form M → ℝ}
  (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hadd' : ∀ A A' C (n : ℤ), IsPath A A' C →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P' π' δ' (C t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P' π' A - perturbedChernSimons P' π' A') = f' A' - f' A)
  (hnorm : f 0 + 8 * perturbedChernSimons P π 0 = f' 0 + 8 * perturbedChernSimons P' π' 0)
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsSmall P π) (hπ' : IsSmall P' π')
  (hreg : H.IsRegular)

include hα hβ hflow hδ hδ' hadd hadd' hnorm hM hπ hπ' hreg

/-- **The value of a solution of regular data is not negative.** -/
theorem value_nonneg_of_isRegular :
    0 ≤ f α - f' β + 8 * (perturbedChernSimons P π α - perturbedChernSimons P' π' β) := by
  obtain ⟨B, hB, hm, hp, hsec, hsec'⟩ := exists_homotopyPath_sections H hα hβ hflow hδ hδ'
  exact value_nonneg hadd hadd' hnorm hM hπ hπ' hδ hδ' H hreg hα hβ hflow
    (fun _ hu => linearizedOperator_mem_smoothPaths H hflow.1 hB hu) hB.apply_coe
    (endTerm_coe hα.1.1) (endTerm_coe hβ.1.1) hm hp hsec hsec'

/-- **Index one is value one** for regular data. -/
theorem isIndexOneSolution_iff_value_of_isRegular :
    IsIndexOneSolution H α β A ↔
      f α - f' β + 8 * (perturbedChernSimons P π α - perturbedChernSimons P' π' β) = 1 := by
  obtain ⟨B, hB, hm, hp, hsec, hsec'⟩ := exists_homotopyPath_sections H hα hβ hflow hδ hδ'
  exact isIndexOneSolution_iff_value hadd hadd' hnorm hM hπ hπ' hδ hδ' H hreg hα hβ hflow
    (fun _ hu => linearizedOperator_mem_smoothPaths H hflow.1 hB hu) hB.apply_coe
    (endTerm_coe hα.1.1) (endTerm_coe hβ.1.1) hm hp hsec hsec'

/-- **No kernel is value zero** for regular data. -/
theorem kernel_eq_zero_iff_value_of_isRegular :
    (∀ u ∈ sections e, H.linearizedOperator A u = 0 → u = 0) ↔
      f α - f' β + 8 * (perturbedChernSimons P π α - perturbedChernSimons P' π' β) = 0 := by
  obtain ⟨B, hB, hm, hp, hsec, hsec'⟩ := exists_homotopyPath_sections H hα hβ hflow hδ hδ'
  exact kernel_eq_zero_iff_value hadd hadd' hnorm hM hπ hπ' hδ hδ' H hreg hα hβ hflow
    (fun _ hu => linearizedOperator_mem_smoothPaths H hflow.1 hB hu) hB.apply_coe
    (endTerm_coe hα.1.1) (endTerm_coe hβ.1.1) hm hp hsec hsec'

end FarTopology.InstantonClosed

end
