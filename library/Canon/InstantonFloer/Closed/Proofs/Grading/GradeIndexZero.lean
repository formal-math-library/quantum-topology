/-
Solutions of regular interpolating data without kernel keep the grading.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopySections
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTerm
import Canon.InstantonFloer.Closed.Proofs.Grading.HomotopyKernelIndex
import Canon.InstantonFloer.Closed.Proofs.Grading.Inputs

/-!
# Solutions without kernel keep the grading

Along a solution of interpolating data between irreducible critical points the term beside the
moving Hessian extends to the completion with exponential limits and gaps at both ends, so the
bounded solutions of the equation and of the reversed one are decaying sections.  For regular data
without kernel the difference of the flows to the ends, the dimension of the bounded solutions, is
then zero, so the ends have the same grading.

## Main results

* `FarTopology.InstantonClosed.exists_pathSolutions_eq_flow_sub`: the term and the dimension.
* `FarTopology.InstantonClosed.grade_indexZero`: the gradings of the ends agree.
-/

open Set Module Filter UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Topology RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

/-- **The bounded solutions along a regular solution.**  The term extends to the completion, every
bounded solution is the path of fields of a kernel section, and their dimension is the difference
of the flows to the ends. -/
theorem exists_pathSolutions_eq_flow_sub (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsSmall P π) (hπ' : IsSmall P' π') {α β : Form M}
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hβ : β ∈ criticalSet P' π' ∧ IsIrreducible e' β) {A : ℝ → Form M}
    (hflow : H.IsFlowLine α β A) (hreg : H.IsRegular) {γ γ' : ℝ → Form M} (hγ : IsPath 0 α γ)
    (hγ' : IsPath 0 β γ') {δ δ' : ℝ} (hδ : IsShift P π δ) (hδ' : IsShift P' π' δ') {n n' : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (fun s => shiftedHessian P π δ (γ s)) 0 1 n)
    (hn' : SpectralFlow.IsSpectralFlow (fun s => shiftedHessian P' π' δ' (γ' s)) 0 1 n') :
    ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hflow.1 t)) B ∧
      (∀ x : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (movingHessian e H.frame) B 0 x →
          ∃ u : smoothPaths M, (u : PairPath M) ∈ sections e ∧
            (∀ t, H.linearizedOperator A (u : PairPath M) t = 0) ∧
              ∀ t, (movingField H u t : Completion (PairFields e)) = x t) ∧
      (finrank ℝ (pathSolutions toCompletion (movingHessian e H.frame) B) : ℤ) = n - n' := by
  obtain ⟨B, C, κ, hκ, hB, hKm, hKp, hm, hp⟩ :=
    exists_homotopyPath H α β hflow hα.1.1 hβ.1.1
  have hαi : Function.Injective (hessianEnd P π hα.1.1) := by
    simpa using injective_hessianEnd_sub P π hα.1.1 hδ hα (c := 0) (left_mem_Icc.2 hδ.1.le)
  have hβi : Function.Injective (hessianEnd P' π' hβ.1.1) := by
    simpa using injective_hessianEnd_sub P' π' hβ.1.1 hδ' hβ (c := 0) (left_mem_Icc.2 hδ'.1.le)
  obtain ⟨μm, -, hgm₀⟩ := exists_isEndGap_hessian isConnection_trivial hα.1.1 hαi
    (endTerm_coe hα.1.1)
  obtain ⟨μp, -, hgp₀⟩ := exists_isEndGap_hessian isConnection_trivial hβ.1.1 hβi
    (endTerm_coe hβ.1.1)
  have hgp : IsEndGap toCompletion (movingHessian e H.frame 1)
      (movedTerm e e' isConnection_trivial (endTerm P' π' hβ.1.1)) μp :=
    isEndGap_movingHessian e e' isConnection_trivial (H.frame_right 1 le_rfl) hgp₀
  have hgm : IsEndGap toCompletion (movingHessian e H.frame (-1)) (endTerm P π hα.1.1) μm := by
    rw [movingHessian, H.frame_left (-1) (by norm_num), frameHessian_self]
    exact hgm₀
  have hsec := fun (x : ℝ →ᵇ Completion (PairFields e))
      (hx : IsWeakPath (toCompletion (S := PairFields e)) (movingHessian e H.frame) (⇑B)
        (0 : ℝ → Completion (PairFields e)) ⇑x) =>
    exists_sections_eq_homotopy H hflow.1 hB hκ hKp hKm hgp hgm (x := x) hx
  exact ⟨B, hB, hsec, finrank_pathSolutions_eq_flow_sub H hflow.1 hB.apply_coe hM hπ hπ' hα hβ
    hflow hreg (fun u hu => linearizedOperator_mem_smoothPaths H hflow.1 hB hu)
    (endTerm_coe hα.1.1) (endTerm_coe hβ.1.1) hm hp hsec
    (fun B' hadj x hx =>
      exists_sections_eq_adjoint H hflow.1 hB hκ hKp hKm hgp hgm hadj (x := x) hx)
    hγ hγ' hδ hδ' hn hn'⟩

/-- **Solutions without kernel keep the grading.**  Along a regular solution of interpolating data
with no kernel on the decaying sections the gradings of the ends agree. -/
theorem grade_indexZero (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (e e' : OrientedFrame o)
    (P : PerturbationSpace e) (π : P.Element) (P' : PerturbationSpace e') (π' : P'.Element)
    (hπ : IsAdmissible P.toPerturbationFamily π) (hπ' : IsAdmissible P'.toPerturbationFamily π')
    (H : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π') (hH : H.IsRegular)
    (α : Form M) (hα : α ∈ criticalSet P.toPerturbationFamily π) (hαi : IsIrreducible e α)
    (β : Form M) (hβ : β ∈ criticalSet P'.toPerturbationFamily π') (hβi : IsIrreducible e' β)
    (A : ℝ → Form M) (hA : H.IsFlowLine α β A)
    (hker : ∀ u ∈ sections e, H.linearizedOperator A u = 0 → u = 0) (i j : ZMod 8)
    (hi : IsGrade P.toPerturbationFamily π α i) (hj : IsGrade P'.toPerturbationFamily π' β j) :
    i = j := by
  have := finite_irreducibleCriticalClass_of_isGeneric _ π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric _ π' hπ'.2
  obtain ⟨δ, hδ⟩ := exists_isShift _ π fun A hA _ => hπ.2.1 A hA
  obtain ⟨δ', hδ'⟩ := exists_isShift _ π' fun A hA _ => hπ'.2.1 A hA
  obtain ⟨γ, n, hγ, hn, rfl⟩ := (isGrade_iff_of_isShift _ π hδ (.inr ⟨hα, hαi⟩)).1 hi
  obtain ⟨γ', n', hγ', hn', rfl⟩ := (isGrade_iff_of_isShift _ π' hδ' (.inr ⟨hβ, hβi⟩)).1 hj
  obtain ⟨B, hB, hsec, hdim⟩ := exists_pathSolutions_eq_flow_sub H hM hπ.1 hπ'.1 ⟨hα, hαi⟩
    ⟨hβ, hβi⟩ hA hH hγ hγ' hδ hδ' hn hn'
  rw [finrank_pathSolutions_eq_zero H hsec hker, Nat.cast_zero] at hdim
  rw [sub_eq_zero.1 hdim.symm]

end FarTopology.InstantonClosed
