/-
Admissible perturbations are residual among the small ones.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.Admissible
import Canon.InstantonFloer.Closed.Proofs.Generic.AdmissibleResidual
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityRange

/-!
# Admissible perturbations exist

On an integral homology sphere the trajectories of a small perturbation with non-degenerate
critical points are constant or lie in countably many pieces, which are compact on classes and
have regularity models.  So by the theorem of Sard and Smale the admissible perturbations are
residual among the small ones, and some perturbation is admissible.

## Main results

* `FarTopology.InstantonClosed.eventually_residual_isAdmissible`: they are residual.
* `FarTopology.InstantonClosed.exists_admissible`: there is one.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **Admissible perturbations are residual among the small ones.** -/
theorem eventually_residual_isAdmissible (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (P : PerturbationSpace e) :
    ∀ᶠ π in residual {π : P.Element // IsSmall P.toPerturbationFamily π},
      IsAdmissible P.toPerturbationFamily π.1 := by
  have : ConnectedSpace M := hM.2.2.2.2.1
  refine eventually_residual_isAdmissible_of_pieces hM P (trajectoryClass e)
    (trajectoryPiece P.toPerturbationFamily) Set.univ (fun π _ hnd α hα β hβ A h => ?_)
    (fun k q _ π _ _ hq B hB => exists_subseq_trajectoryClass k hq hB)
    (fun k π hs hnd B hB => hasRegularityModel_trajectoryPiece P hnd k hB
      fun α β hα hβ hne h => exists_range_dense (hs.choose_spec.2 π hs.choose_spec.1) hα hβ
        (hnd α hα) (hnd β hβ) hne h)
  obtain hA | ⟨k, hk⟩ := eq_or_mem_trajectoryPiece hα hβ h
  · exact Or.inl (isRegular_of_constant hα hβ (hnd α hα) (hnd β hβ) h hA)
  · exact Or.inr ⟨k, A, hk, id⟩

/-- **An admissible perturbation exists** in every space of perturbations whose gradients span. -/
theorem exists_admissible (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (P : PerturbationSpace e) :
    ∃ π : P.toPerturbationFamily.Element, IsAdmissible P.toPerturbationFamily π := by
  have : ConnectedSpace M := hM.2.2.2.2.1
  have := P.toPerturbationFamily.completeSpace_element
  obtain ⟨ρ, hρ, hsmall⟩ := exists_pos_isSmall hM (P := P.toPerturbationFamily)
  have hopen : IsOpen {π : P.Element | IsSmall P.toPerturbationFamily π} :=
    isOpen_iff_mem_nhds.2 fun π ⟨r, hr, h⟩ => Filter.mem_of_superset
      ((isOpen_lt continuous_norm continuous_const).mem_nhds (hr : ‖π‖ < r))
      fun π' hπ' => ⟨r, hπ', h⟩
  have : BaireSpace {π : P.Element // IsSmall P.toPerturbationFamily π} := hopen.baireSpace
  have : Nonempty {π : P.Element // IsSmall P.toPerturbationFamily π} :=
    ⟨⟨0, hsmall 0 ((norm_zero (E := P.Element)).trans_lt hρ)⟩⟩
  obtain ⟨π, hπ⟩ :=
    (dense_of_mem_residual (eventually_residual_isAdmissible hM P)).nonempty
  exact ⟨π.1, hπ⟩

end FarTopology.InstantonClosed

end
