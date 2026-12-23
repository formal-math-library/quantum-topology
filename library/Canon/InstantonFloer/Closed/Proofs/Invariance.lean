/-
The invariance of instanton homology from the inputs that are still open.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Cylinder.EndFraming
import Canon.InstantonFloer.Closed.Proofs.Generic.AdmissibleExists
import Canon.InstantonFloer.Closed.Proofs.Gluing.FiniteIndexOne
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectorySwitch
import Canon.InstantonFloer.Closed.Proofs.Grading.Remaining
import Canon.InstantonFloer.Closed.Proofs.Grading.TrajectoryValue
import Canon.Lemmas.InstantonFloer.Closed.DegreeInteger
import Canon.Lemmas.InstantonFloer.Closed.ZeroPerturbation
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# The invariance theorem from the grading and the square of the differential

The degree of a gauge transformation is an integer, admissible perturbations are residual among
the small ones and have finitely many orbits of index one, each with one sign.  The homology is
the product of its parts in the eight degrees, so the invariance of the graded groups gives that of
the homology.  So the invariance theorem follows from the inputs of the grading theorem and the
square of the differential.

* `FarTopology.InstantonClosed.instantonHomology_invariant_of_inputs`: the theorem from these facts.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The invariance theorem from its open inputs**: those of the grading theorem and the square
of the differential (`differential_sq`). -/
theorem instantonHomology_invariant_of_inputs (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (exists_regular : ∀ (e e' : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element)
      (P' : PerturbationSpace e') (π' : P'.Element),
      IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
        ∀ H : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π',
          ∃ K : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π',
            K.IsRegular ∧ AreFramesJoined e e' K.frame H.frame)
    (continuation_comm : ∀ (e e' : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element)
      (P' : PerturbationSpace e') (π' : P'.Element)
      (d : OrientationData P.toPerturbationFamily π)
      (d' : OrientationData P'.toPerturbationFamily π'),
      IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
        ∀ H : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π', H.IsRegular →
          H.continuationMap d d' ∘ₗ differential d = differential d' ∘ₗ H.continuationMap d d')
    (continuation_homotopic : ∀ (e e' : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element)
      (P' : PerturbationSpace e') (π' : P'.Element)
      (d : OrientationData P.toPerturbationFamily π)
      (d' : OrientationData P'.toPerturbationFamily π'),
      IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
        ∀ H : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π', H.IsRegular →
        ∀ H' : Homotopy P'.toPerturbationFamily π' P.toPerturbationFamily π, H'.IsRegular →
          AreFramesJoined e' e H'.frame (fun t => H.frame (1 - t)) →
          ∃ k : (IrreducibleCriticalClass P.toPerturbationFamily π →₀ ℤ) →ₗ[ℤ]
              (IrreducibleCriticalClass P.toPerturbationFamily π →₀ ℤ),
            H'.continuationMap d' d ∘ₗ H.continuationMap d d' - LinearMap.id =
              differential d ∘ₗ k + k ∘ₗ differential d)
    (switchTheory : ∀ (e : OrientedFrame o) (P : PerturbationFamily e) (π : P.Element),
      IsAdmissible P π → HasSwitchTheory P π)
    (differential_sq : ∀ (e : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element),
      IsAdmissible P.toPerturbationFamily π →
        ∀ d : OrientationData P.toPerturbationFamily π, differential d ∘ₗ differential d = 0) :
    (∀ (e : OrientedFrame o) (A : Form M), IsConnection A → ∀ g ∈ gaugeGroup M,
        ∃ k : ℤ, chernSimons e (gaugeTransform e g A) = chernSimons e A + k) ∧
      (∀ (e : OrientedFrame o) (P : PerturbationSpace e),
        criticalSet P.toPerturbationFamily P.zero = {A | IsConnection A ∧ starCurvature e A = 0} ∧
          HasOnlyTrivialReducible P.toPerturbationFamily P.zero) ∧
      (Nonempty (OrientedFrame o) ∧ ∀ e : OrientedFrame o, Nonempty (PerturbationSpace e) ∧
        ∀ P : PerturbationSpace e,
          (∃ r > 0, ∀ π : P.Element, P.norm π < r → IsSmall P.toPerturbationFamily π) ∧
            (∃ π : P.Element, IsAdmissible P.toPerturbationFamily π) ∧
              ∀ᶠ π in residual {π : P.Element // IsSmall P.toPerturbationFamily π},
                IsAdmissible P.toPerturbationFamily π.1) ∧
      (∀ (e : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element),
        IsAdmissible P.toPerturbationFamily π →
        Finite (IrreducibleCriticalClass P.toPerturbationFamily π) ∧
          Nonempty (OrientationData P.toPerturbationFamily π) ∧
          ∀ d : OrientationData P.toPerturbationFamily π,
            (∀ a b, (trajectoryOrbits d a b).Finite ∧ ∀ O ∈ trajectoryOrbits d a b,
              ∃ σ : ℤ, IsUnit σ ∧ ∀ τ, IsOrbitSign d a b O τ ↔ τ = σ) ∧
              differential d ∘ₗ differential d = 0) ∧
      (∀ (e e' : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element)
        (P' : PerturbationSpace e') (π' : P'.Element) (d : OrientationData P.toPerturbationFamily π)
        (d' : OrientationData P'.toPerturbationFamily π'), IsAdmissible P.toPerturbationFamily π →
          IsAdmissible P'.toPerturbationFamily π' →
          Nonempty (homology d ≃+ homology d')) ∧
      ∀ (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N]
        (o' : Manifold.Orientation (𝓡 3) N) (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N), o.Preserves o' f →
        ∀ (e : OrientedFrame o) (e' : OrientedFrame o') (P : PerturbationSpace e) (π : P.Element)
          (P' : PerturbationSpace e') (π' : P'.Element)
          (d : OrientationData P.toPerturbationFamily π)
          (d' : OrientationData P'.toPerturbationFamily π'),
            IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
            Nonempty (homology d ≃+ homology d') := by
  have : CompactSpace M := hM.2.2.1
  have : ConnectedSpace M := hM.2.2.2.2.1
  obtain ⟨-, -, hgen, -, hinv⟩ :=
    grading_of_remaining hM exists_regular continuation_comm continuation_homotopic switchTheory
  -- the homology is the product of its parts, which are invariants
  have hiso : ∀ (e e' : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element)
      (P' : PerturbationSpace e') (π' : P'.Element) (d : OrientationData P.toPerturbationFamily π)
      (d' : OrientationData P'.toPerturbationFamily π'), IsAdmissible P.toPerturbationFamily π →
        IsAdmissible P'.toPerturbationFamily π' → Nonempty (homology d ≃+ homology d') := by
    intro e e' P π P' π' d d' hπ hπ'
    obtain ⟨-, -, -, -, -, hpi⟩ := hgen e P π hπ.2
    obtain ⟨-, -, -, -, -, hpi'⟩ := hgen e' P' π' hπ'.2
    obtain ⟨φ⟩ := (hpi d).2
    obtain ⟨φ'⟩ := (hpi' d').2
    exact ⟨(φ.trans (AddEquiv.piCongrRight fun j => (hinv M o (Diffeomorph.refl (𝓡 3) M ∞)
      (Manifold.Orientation.preserves_diffeomorph_refl _) e e' P π P' π' d d' hπ hπ' j).some)).trans
        φ'.symm⟩
  refine ⟨fun e A hA g hg => ?_,
    fun e P => ⟨criticalSet_zero_eq_flat _, hasOnlyTrivialReducible_zero _ hM⟩,
    ⟨GaugeAnalysis.HomologySphereFrame.nonempty_orientedFrame o hM, fun e =>
      ⟨nonempty_perturbationSpace e, fun P => ⟨exists_pos_isSmall _ hM, exists_admissible hM P,
        eventually_residual_isAdmissible hM P⟩⟩⟩,
    fun e P π hπ => ?_, hiso, ?_⟩
  · obtain ⟨k, hk⟩ := exists_int_gaugeDegree_eq e hg
    exact ⟨k, by rw [chernSimons_gaugeTransform e hA hg, hk]⟩
  · obtain ⟨f, hf, hone, -, hindex, -⟩ := exists_trajectoryPotential hM hπ
    refine ⟨finite_irreducibleCriticalClass_of_isGeneric _ π hπ.2,
      Cylinder.nonempty_orientationData_of_nondegenerate fun A hA _ =>
        hπ.2.1 _ hA,
      fun d => ⟨fun a b => ⟨?_, fun O hO => ?_⟩, differential_sq e P π hπ d⟩⟩
    · exact finite_trajectoryOrbits_of_isAdmissible hπ d a b hf hone fun p hp =>
        (hindex _ (rep_mem_criticalSet d a) (isIrreducible_rep d a) _
          (gaugeTransform_mem_criticalSet _ π hp.1 (rep_mem_criticalSet d b))
          (isIrreducible_gaugeTransform (isIrreducible_rep d b) hp.1) _ hp.2.1).1 hp.2.2
    · obtain ⟨σ, hσ, huniq⟩ :=
        (switchTheory e P.toPerturbationFamily π hπ).existsUnique_isOrbitSign hπ d hO
      obtain ⟨⟨q, hq, hqO⟩, hall⟩ := id hσ
      exact ⟨σ, (hall q hq hqO).1, fun τ => ⟨huniq τ, fun h => h ▸ hσ⟩⟩
  intro N _ _ _ _ _ _ o' f hf e e' P π P' π' d d' hπ hπ'
  obtain ⟨e₀, hc⟩ := exists_carries f hf e'
  obtain ⟨φ⟩ := (hc.nonempty_homology_equiv d').1
  obtain ⟨ψ⟩ := hiso e e₀ P π (hc.spacePull P') (hc.elementPull π') d (hc.dataPull d') hπ
    ((hc.isAdmissible_pull_iff π').2 hπ')
  exact ⟨ψ.trans φ.symm⟩

end FarTopology.InstantonClosed

end
