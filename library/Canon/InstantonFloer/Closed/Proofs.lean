/-
Floer's instanton homology of oriented integral homology spheres: invariance and grading.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexTwoRawCurves
import Canon.InstantonFloer.Closed.Proofs.Grading.ContinuationHomotopicProved
import Canon.InstantonFloer.Closed.Proofs.Grading.ExistsRegularProved
import Canon.InstantonFloer.Closed.Proofs.Grading.FromRegularity
import Canon.InstantonFloer.Closed.Proofs.Grading.GradedComplex
import Canon.InstantonFloer.Closed.Proofs.Grading.MetricChange
import Canon.InstantonFloer.Closed.Proofs.InvarianceFromRegularity
import Canon.InstantonFloer.Closed.Statements

/-!
# The invariance of instanton homology and its mod 8 grading

Regular interpolating data exist in every class of paths of frames, and the composite of two
reversed continuation maps is homotopic to the identity.  So the homology of the complex of an
admissible perturbation depends only on the oriented manifold, with its grading.

## Main results

* `InstantonFloer.Closed.instantonHomology_invariant_proved`
* `InstantonFloer.Closed.instantonHomology_grading_proved`
-/

open scoped Manifold ContDiff
open Set

namespace InstantonFloer.Closed

open FarTopology.InstantonClosed in
/-- **Floer's instanton homology is an invariant of oriented integral homology 3-spheres.**

Route: the change of the Chern-Simons functional by the degree is `chernSimons_gaugeTransform`, the
degree is an integer by `exists_int_gaugeDegree_eq`, the non-degeneracy of the trivial connection is
`hasOnlyTrivialReducible_zero`. The transversality of generic perturbations, after Sard and Smale,
is `eventually_residual_isAdmissible_of_pieces`, used in `eventually_residual_isAdmissible` and
`exists_admissible`; unique continuation in time is `eq_zero_of_norm_velocity_sub_le`. Uhlenbeck's
compactness theorem enters as interior bounds in a good gauge, `hasJetBounds`, and as limits after
bubbling, `hasBubbleLimits_of_isFlowLine`. Further, the orientations are
`Cylinder.nonempty_orientationData_of_nondegenerate`, the compactness of index one
`finite_trajectoryOrbits_of_isAdmissible`, gluing and `d² = 0`
`differential_comp_differential_of_admissibleData`, the signs `hasSwitchTheory_of_isAdmissible`,
continuation maps `exists_isRegular_joined_perturbationSpace`,
`continuationMap_comm_of_switchTheory` and `exists_homotopy_continuation_perturbationSpace`.
Departures: the comparison goes through the groups in the eight degrees (`grading_of_remaining`).
The map induced by a diffeomorphism is composition with it, from the data pulled back along it
(`exists_carries`) to those given on the target (`Carries.chainEquiv_differential`). -/
theorem instantonHomology_invariant_proved
    (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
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
        ∀ (e' : OrientedFrame o') (P' : PerturbationSpace e') (π' : P'.Element)
          (d' : OrientationData P'.toPerturbationFamily π'),
            IsAdmissible P'.toPerturbationFamily π' →
            ∃ (e : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element)
              (d : OrientationData P.toPerturbationFamily π),
              (∀ a x, mfderiv (𝓡 3) (𝓡 3) f x (e.toFun a x) = e'.toFun a (f x)) ∧
              IsAdmissible P.toPerturbationFamily π ∧ Nonempty (homology d ≃+ homology d') ∧
              ∃ φ : IrreducibleCriticalClass P'.toPerturbationFamily π' ≃
                  IrreducibleCriticalClass P.toPerturbationFamily π,
                (∀ a, ∃ g ∈ gaugeGroup M,
                  gaugeTransform e g (d.rep (φ a)) = fun i => d'.rep a i ∘ f) ∧
                ∀ x, differential d (Finsupp.mapDomain φ x) =
                  Finsupp.mapDomain φ (differential d' x) := by
  have : CompactSpace M := hM.2.2.1
  have : ConnectedSpace M := hM.2.2.2.2.1
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := invariance_of_regular_and_homotopic M o hM
    (fun _ _ P _ P' _ hπ hπ' H => exists_isRegular_joined_perturbationSpace hM P P' hπ hπ' H)
    fun _ _ P π P' π' d d' hπ hπ' H hH K hKr hK =>
      exists_homotopy_continuation_perturbationSpace hM P π P' π' d d' hπ hπ' H hH K hKr hK
  refine ⟨h₁, h₂, h₃, h₄, h₅, ?_⟩
  intro N _ _ _ _ _ _ o' f hf e' P' π' d' hπ'
  obtain ⟨e, hc⟩ := exists_carries f hf e'
  have hπ := (hc.isAdmissible_pull_iff π').2 hπ'
  refine ⟨e, hc.spacePull P', hc.elementPull π', hc.dataPull d', fun a x => hc x a, hπ,
    h₆ N o' f hf e e' (hc.spacePull P') (hc.elementPull π') P' π' (hc.dataPull d') d' hπ hπ',
    hc.classEquiv _ π',
    fun a => ⟨1, one_mem_gaugeGroup, ?_⟩, fun x => ?_⟩
  · refine (congrArg (gaugeTransform e 1) (hc.rep_dataPull d' a)).trans ?_
    funext i x
    simp [gaugeTransform, formPull, Pi.one_def, OrientedFrame.deriv,
      Manifold.frameDeriv_fun_const, OrientationData.rep]
  have h := hc.chainEquiv_differential d' x
  simp only [Carries.chainEquiv, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain] at h
  exact h

open FarTopology.InstantonClosed FurtherProofs.InstantonDegrees in
/-- **The mod 8 grading of instanton homology** of an integral homology sphere.

Route: for each result that the published proof uses, the lemma in `FarTopology.InstantonClosed`.
Compactness, after Uhlenbeck: `hasJetBounds`, `hasBubbleLimits_of_isFlowLine`, and for the ends
`finite_irreducibleCriticalClass_of_isGeneric`, `decay_and_line_segment`. Transversality:
`FarTopology.InstantonClosed.exists_admissible`, `exists_isRegular_joined_perturbationSpace`, by
Sard and Smale in a space of perturbations, with unique continuation in time,
`eq_zero_of_norm_velocity_sub_le`.  Index and spectral flow: `exists_isSpectralFlow_eq_gaugeDegree`
(the flow of a loop is eight times the degree), `isSpectralFlow_shiftedHessian_congr` and
`isSpectralFlow_shiftedHessian_add` (the flow depends on the ends of a path alone and adds along
paths), `grade_eq_add_one_of_hasIndexOne`, `grade_indexZero`.
Signs: `Cylinder.nonempty_orientationData_of_nondegenerate`,
`hasSwitchTheory_of_isAdmissible`.  Gluing and the counts of ends:
`FarTopology.InstantonClosed.exists_segmentCurves`, `exists_brokenHalfLines_segment`, and from them
`continuationMap_comm_of_switchTheory`, `exists_homotopy_continuation_perturbationSpace`; for the
square of the differential `differential_comp_differential_of_admissibleData`. Diffeomorphic
manifolds: `exists_rotated_of`, `exists_comparable_of`.  The gradings of the gauge classes, the
splitting of the homology and regular data for any two metrics are
`FurtherProofs.InstantonDegrees.exists_grade`, `FurtherProofs.InstantonDegrees.exists_splitting`
and `FurtherProofs.InstantonDegrees.exists_frame_isRegular`.
Departures: the flow of a loop is computed as twice the flow of a left multiplication, not by the
index theorem on a closed four-manifold; signs come from borders of switched operators, not from
determinant lines; composites are compared along regular segments of coefficients at fixed frames;
ends are counted by curves, half-lines and phases, not by a manifold with boundary. -/
theorem instantonHomology_grading_proved
    (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    Nonempty (OrientedFrame o) ∧
      (∀ e : OrientedFrame o,
        (∀ A : Form M, IsConnection A →
          (IsGradient e (chernSimons e) A 0 ↔ starCurvature e A = 0) ∧
            ∀ g ∈ gaugeGroup M, ∃ k : ℤ, gaugeDegree e g = k ∧
              chernSimons e (gaugeTransform e g A) = chernSimons e A + k) ∧
        Nonempty (PerturbationSpace e) ∧
        (∀ P : PerturbationSpace e, ∃ π : P.Element,
          IsGeneric P.toPerturbationFamily π ∧ IsAdmissible P.toPerturbationFamily π) ∧
        ∀ P : PerturbationFamily e,
          criticalSet P P.zero = {A | IsConnection A ∧ starCurvature e A = 0} ∧
          ∀ π, IsGeneric P π →
            Finite (IrreducibleCriticalClass P π) ∧ (∃ δ, IsShift P π δ) ∧
            Nonempty (OrientationData P π) ∧
            (∀ δ, IsShift P π δ → ∀ A A' B, IsPath A A' B →
              ∃ n : ℤ, SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n ∧
                ∀ g ∈ gaugeGroup M, A' = gaugeTransform e g A → (n : ℝ) = 8 * gaugeDegree e g) ∧
            (∀ α ∈ criticalSet P π, IsIrreducible e α →
              ∃ i, ∀ g ∈ gaugeGroup M, ∀ j, IsGrade P π (gaugeTransform e g α) j ↔ j = i) ∧
            ∀ d : OrientationData P π,
              (IsAdmissible P π → differential d ∘ₗ differential d = 0) ∧
              (∀ j, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j) ∧
                ∃ Φ : homology d ≃+ ((j : ZMod 8) → gradedHomology d j),
                  ∀ j (x : degreePart d j) (hx : differential d x = 0),
                    Φ (QuotientAddGroup.mk ⟨x, hx⟩) =
                      Pi.single j (QuotientAddGroup.mk ⟨x, x.2, hx⟩)) ∧
      (∀ e e' : OrientedFrame o,
        (∀ (P : PerturbationSpace e) (π : P.Element) (P' : PerturbationSpace e') (π' : P'.Element),
          IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
          ∀ H : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π',
            (∃ K : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π', K.IsRegular) ∧
              (H.IsRegular → ∀ d d', IsGradedQuasiIso d d' (H.continuationMap d d'))) ∧
        ∃ e₁ : OrientedFrame o,
          (∀ x, ∃ R ∈ Matrix.orthogonalGroup (Fin 3) ℝ,
            ∀ a, e₁.toFun a x = ∑ b, R a b • e'.toFun b x) ∧
          ∀ (P : PerturbationSpace e) (π : P.Element) (P₁ : PerturbationSpace e₁) (π₁ : P₁.Element),
            IsAdmissible P.toPerturbationFamily π → IsAdmissible P₁.toPerturbationFamily π₁ →
            ∃ H : Homotopy P.toPerturbationFamily π P₁.toPerturbationFamily π₁, H.IsRegular) ∧
      ∀ (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N]
        (o' : Manifold.Orientation (𝓡 3) N) (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N), o.Preserves o' f →
        ∀ (e : OrientedFrame o) (e' : OrientedFrame o') (P : PerturbationSpace e) (π : P.Element)
          (P' : PerturbationSpace e') (π' : P'.Element)
          (d : OrientationData P.toPerturbationFamily π)
          (d' : OrientationData P'.toPerturbationFamily π'),
            IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
            ∀ j : ZMod 8, Nonempty (gradedHomology d j ≃+ gradedHomology d' j) := by
  obtain ⟨_, _, _, _, _, _⟩ := id hM
  obtain ⟨hcs, ⟨hframe, hspace⟩, -, hcont, hinv⟩ := grading_of_regular_and_homotopic M o hM
    (fun _ _ P _ P' _ hπ hπ' H => exists_isRegular_joined_perturbationSpace hM P P' hπ hπ' H)
    fun _ _ P π P' π' d d' hπ hπ' H hH K hKr hK =>
      exists_homotopy_continuation_perturbationSpace hM P π P' π' d d' hπ hπ' H hH K hKr hK
  refine ⟨hframe, fun e => ⟨fun A hA => ⟨isGradient_zero_iff hA, fun u hu => ?_⟩, (hspace e).1,
    fun P => ?_, fun P => ⟨criticalSet_zero_eq_flat P, fun π hπ => ?_⟩⟩,
    fun e e' => ⟨fun P π P' π' hπ hπ' H => ?_, exists_frame_isRegular hM e e'⟩, hinv⟩
  · obtain ⟨k, hk⟩ := exists_int_gaugeDegree_eq e hu
    exact ⟨k, hk, (hcs e A hA u hu).trans (by rw [hk])⟩
  · obtain ⟨-, -, π, hπ⟩ := (hspace e).2 P
    exact ⟨π, hπ.2, hπ⟩
  · have := finite_irreducibleCriticalClass_of_isGeneric P π hπ
    have hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A :=
      fun A hA _ => hπ.1 A hA
    obtain ⟨δ, hδ⟩ := exists_isShift P π hnd
    exact ⟨this, ⟨δ, hδ⟩, Cylinder.nonempty_orientationData_of_nondegenerate hnd,
      fun δ _ _ _ _ hB => exists_flow P π δ hB, fun _ hα _ => exists_grade P π hα.1,
      fun d => ⟨fun h => differential_comp_differential_of_admissibleData hM h d,
        exists_degrees hδ d⟩⟩
  · obtain ⟨K, hK, -⟩ := exists_isRegular_joined_perturbationSpace hM P P' hπ hπ' H
    exact ⟨⟨K, hK⟩, fun hH d d' => (hcont e e' P π P' π' d d' hπ hπ').2 H hH⟩

end InstantonFloer.Closed
