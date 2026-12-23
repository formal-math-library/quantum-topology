/-
Every solution of index zero of regular data has a pair of auxiliary borders.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopySections
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTerm
import Canon.InstantonFloer.Closed.Proofs.Cylinder.SolutionPair
import Canon.InstantonFloer.Closed.Proofs.Grading.HomotopyKernelIndex
import Canon.InstantonFloer.Closed.Proofs.Grading.Inputs
import Canon.InstantonFloer.Closed.Proofs.Generic.Nondegenerate
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.OrbitSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyNoBreaking

/-!
# Solution pairs of regular data

For regular interpolating data between generic perturbations every bounded right hand side of the
moving equation along a solution of index zero has a bounded solution.  So every such solution has
the auxiliary borders by which it is given a sign.

## Main results

* `FarTopology.InstantonClosed.exists_isSolutionPair_of_isRegular`: a kernel free solution.
* `FarTopology.InstantonClosed.exists_isSolutionPair_of_mem_indexZeroSolutions`: index zero.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') {α β : Form M} {A : ℝ → Form M} {δ δ' : ℝ}

/-- **A kernel free solution of regular data has a solution pair.** -/
theorem exists_isSolutionPair_of_isRegular (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hδ : IsShift P π δ) (hδ' : IsShift P' π' δ') (hreg : H.IsRegular)
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hβ : β ∈ criticalSet P' π' ∧ IsIrreducible e' β) (hndα : IsNondegenerate P π α)
    (hndβ : IsNondegenerate P' π' β) (hflow : H.IsFlowLine α β A)
    (hker : ∀ u ∈ sections e, H.linearizedOperator A u = 0 → u = 0) :
    ∃ bA c, IsSolutionPair H bA c A := by
  obtain ⟨B, C, κ, hκ, hB, hm, hp, htm, htp⟩ := exists_homotopyPath H α β hflow hα.1.1 hβ.1.1
  have hBm := endTerm_coe (P := P) (π := π) hα.1.1
  have hBp := endTerm_coe (P := P') (π := π') hβ.1.1
  obtain ⟨μp, -, hgp⟩ := exists_isEndGap_hessian isConnection_trivial hβ.1.1
    (injective_hessianEnd_of_isNondegenerate hβ.1.1 hβ.2 hndβ) hBp
  obtain ⟨μm, -, hgm⟩ := exists_isEndGap_hessian isConnection_trivial hα.1.1
    (injective_hessianEnd_of_isNondegenerate hα.1.1 hα.2 hndα) hBm
  have hmove : movedTerm e e isConnection_trivial (endTerm P π hα.1.1) = endTerm P π hα.1.1 :=
    ContinuousLinearMap.coeFn_injective (eq_of_forall_coe (ContinuousLinearMap.continuous _)
      (ContinuousLinearMap.continuous _) fun u => by
        conv_lhs => rw [← frameFields_self e u]
        rw [movedTerm_trivial_coe, endTerm_coe, completionCongr_coe, frameFields_self])
  have hgp' := isEndGap_movingHessian e e' isConnection_trivial (H.frame_right 1 le_rfl) hgp
  have hgm' := isEndGap_movingHessian e e isConnection_trivial
    (H.frame_left (-1) (by norm_num)) hgm
  rw [hmove] at hgm'
  refine exists_isSolutionPair H hα.1 hβ.1 hα.2 hβ.2 hndα hndβ hflow hker hB hBm hBp hκ hm hp
    (pathRightHandSides_eq_top_of_isRegular H hflow.1 hB.apply_coe hM hα hβ hflow hreg
      (fun u hu => linearizedOperator_mem_smoothPaths H hflow.1 hB hu) hBm hBp htm htp
      (fun x hx => exists_sections_eq_homotopy H hflow.1 hB hκ hp hm hgp' hgm' hx)
      (fun B' hadj x hx => exists_sections_eq_adjoint H hflow.1 hB hκ hp hm hgp' hgm' hadj hx)
      hδ hδ')

/-- **Every solution of index zero** of regular data between perturbations with non-degenerate
irreducible critical points has a solution pair. -/
theorem exists_isSolutionPair_of_mem_indexZeroSolutions
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hδ : IsShift P π δ)
    (hδ' : IsShift P' π' δ') (hreg : H.IsRegular)
    (hnd : ∀ c ∈ criticalSet P π, IsIrreducible e c → IsNondegenerate P π c)
    (hnd' : ∀ c ∈ criticalSet P' π', IsIrreducible e' c → IsNondegenerate P' π' c)
    (d : OrientationData P π) (d' : OrientationData P' π') {a : IrreducibleCriticalClass P π}
    {b : IrreducibleCriticalClass P' π'} {g : M → ℍ[ℝ]}
    (hA : (A, g) ∈ H.indexZeroSolutions d d' a b) : ∃ bA c, IsSolutionPair H bA c A := by
  obtain ⟨hg, hflow, hker⟩ := hA
  have hα := rep_mem_criticalSet d a
  have hαi := isIrreducible_rep d a
  have hβ := gaugeTransform_mem_criticalSet P' π' hg (rep_mem_criticalSet d' b)
  have hβi := isIrreducible_gaugeTransform (isIrreducible_rep d' b) hg
  exact exists_isSolutionPair_of_isRegular H hM hδ hδ' hreg ⟨hα, hαi⟩ ⟨hβ, hβi⟩
    (hnd _ hα hαi) (hnd' _ hβ hβi) hflow hker

end FarTopology.InstantonClosed

end
