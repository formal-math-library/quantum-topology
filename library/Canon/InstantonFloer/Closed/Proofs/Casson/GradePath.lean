/-
The grading of a critical point by a path of perturbations and connections.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.SpaceChange
import Canon.InstantonFloer.Closed.Proofs.Grading.ShiftGap
import Canon.InstantonFloer.Closed.Proofs.Spectral.Grade

/-!
# The grading from a path of perturbations

The grading of a connection at `π` is defined by paths of connections at the fixed perturbation
`π`.  A continuous path of perturbations and connections from the unperturbed trivial connection to
the point gives the same class: if `π` is small a small shift keeps the trivial connection without
kernel along the segment from `0` to `π`, so the flow along the moving path is that along a path at
`π` alone.  The moving perturbations may lie in another space, in which the last has the gradient
of `π`.

## Main results

* `FarTopology.InstantonClosed.eventually_isGrade_of_elements`: the flow along the moving path
  grades.
* `FarTopology.InstantonClosed.eventually_degree_eq_of_elements`: it is the degree of the class.
-/

open Set Module Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)

variable [ConnectedSpace M] {π : P.Element} {Q : PerturbationFamily e} {π' : Q.Element}

/-- **The flow along a moving path grades.**  For a small perturbation and all small positive `δ`
the flow of the operators `L - δ` along a continuous path of perturbations and connections from
`(0, 0)` to a connection `A` at a perturbation with the gradient of `π` is the grade of `A` at
`π`. -/
theorem eventually_isGrade_of_elements (hπ : IsSmall P π)
    (hPQ : ∀ A : Form M, IsConnection A → Q.gradient π' A = P.gradient π A) {A : Form M}
    (hA : IsConnection A) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ {p : ℝ → Q.Element} (_ : Continuous p) {B : ℝ → Form M}
      (_ : ∀ t, IsConnection (B t)) (_ : ∀ a, Continuous fun q : ℝ × M => B q.1 a q.2),
      p 0 = 0 → p 1 = π' → B 0 = 0 → B 1 = A →
      ∀ n : ℤ, SpectralFlow.IsSpectralFlow (fun t => shiftedHessian Q (p t) δ (B t)) 0 1 n →
        IsGrade P π A (n : ZMod 8) := by
  obtain ⟨c, hc, hgap⟩ := exists_gap_hessianEnd_trivial P hπ
  filter_upwards [Ioc_mem_nhdsGT hc,
    FurtherNotions.InstantonFlow.eventually_lt_abs_eigenvalue P π hA]
    with δ hδ hδA p hp B hB hcB hp0 hp1 hB0 hB1 n hn
  subst hB1
  have hpath := isPath_segment (M := M) isConnection_trivial (hB 1)
  refine ⟨δ, _, n, hδA, hpath, ?_, rfl⟩
  have hQ := isSpectralFlow_elements_of_eigenCount Q δ zero_le_one hp (continuous_const (y := π'))
    hB hcB hpath.2.2.1 (continuous_of_isPath hpath) (hB0.trans hpath.1.symm) hpath.2.1.symm
    (fun u hu => ?_) (fun u _ => ?_) hn
  · exact (funext fun t => shiftedHessian_eq_of_gradient hPQ δ (hpath.2.2.1 t)) ▸ hQ
  · have h0 : ∀ v ∈ Icc (0 : ℝ) 1,
        SpectralFlow.eigenCount (shiftedHessian Q (v • π') δ (0 : Form M)) {0} = 0 := fun v hv => by
      rw [shiftedHessian_eq_of_gradient (P := Q) (Q := P) (π' := v • π) (fun A hA => funext fun a =>
          funext fun x => by rw [gradient_smul_element Q v π' hA, gradient_smul_element P v π hA,
            hPQ A hA]) δ isConnection_trivial,
        SpectralFlow.eigenCount, SpectralFlow.spectralSubspace,
        iSup_singleton, eigenspace_shiftedHessian P (v • π) δ isConnection_trivial]
      have hinj : Function.Injective (shiftedEnd P (v • π) δ (isConnection_trivial (M := M))) :=
        hgap v hv δ hδ.1.ne' (by rw [abs_of_pos hδ.1]; exact hδ.2)
      have hbot : SpectralFlow.eigenspace
          ((shiftedEnd P (v • π) δ (isConnection_trivial (M := M))).toPMap ⊤) 0 = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
        rw [SpectralFlow.mem_eigenspace_toPMap_iff, zero_smul] at hw
        exact hinj (hw.trans (map_zero _).symm)
      rw [hbot, Submodule.map_bot, finrank_bot]
    rw [hp0, smul_zero, zero_add, hB0, h0 u hu, ← zero_smul ℝ π',
      h0 0 (left_mem_Icc.2 zero_le_one)]
  · rw [hp1, ← add_smul, sub_add_cancel, one_smul]

/-- **The degree of a class from a moving path**: the flow along a continuous path of
perturbations and connections from `(0, 0)` to a point of the class, at a perturbation with the
gradient of `π`, modulo eight. -/
theorem eventually_degree_eq_of_elements (hπ : IsSmall P π)
    (hPQ : ∀ A : Form M, IsConnection A → Q.gradient π' A = P.gradient π A)
    (A : IrreducibleCriticalPoint P π) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ {p : ℝ → Q.Element} (_ : Continuous p) {B : ℝ → Form M}
      (_ : ∀ t, IsConnection (B t)) (_ : ∀ a, Continuous fun q : ℝ × M => B q.1 a q.2),
      p 0 = 0 → p 1 = π' → B 0 = 0 → B 1 = A.1 →
      ∀ n : ℤ, SpectralFlow.IsSpectralFlow (fun t => shiftedHessian Q (p t) δ (B t)) 0 1 n →
        ∀ i, HasDegree (IrreducibleCriticalClass.mk A) i → i = (n : ZMod 8) :=
  (eventually_isGrade_of_elements P hπ hPQ A.2.1.1).mono
    fun _ h _ hp _ hB hcB hp0 hp1 hB0 hB1 n hn _ hi =>
      (hi.2 A rfl _ (h hp hB hcB hp0 hp1 hB0 hB1 n hn)).symm

end FarTopology.InstantonClosed

end
