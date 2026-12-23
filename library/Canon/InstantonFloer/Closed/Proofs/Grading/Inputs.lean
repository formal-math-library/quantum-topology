/-
The mod 8 grading of instanton homology from the facts about flows, trajectories and gluing.
-/
import Canon.InstantonFloer.Closed.Continuation
import Canon.InstantonFloer.Closed.Proofs.Naturality.Complex
import Canon.InstantonFloer.Closed.Proofs.Spectral.Grade
import Canon.InstantonFloer.Closed.Proofs.Spectral.Shift
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyInverse
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.DegreeLowering
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.GaugeGrade
import Canon.Lemmas.GaugeAnalysis.HomologySphereFrame.Proofs.Coframe
import Canon.Lemmas.GaugeAnalysis.InstantonClosed.GradedHomology
import Canon.Lemmas.InstantonFloer.Closed.ChernSimonsGauge
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance
import Canon.Lemmas.InstantonFloer.Closed.PerturbationExists
import Canon.Lemmas.InstantonFloer.Closed.ZeroPerturbation

/-!
# The grading theorem from its inputs

The clauses of the grading theorem follow from: admissible perturbations exist; a generic one has
finitely many classes and orientation data; trajectories of index one lower the grading by one;
regular interpolating data exist in every class of joined paths of frames, their solutions of index
zero keep the grading, their maps commute with the differentials and are inverted up to homotopy by
those on paths joined to the reversed one; every admissible choice has an equivalent one in each
homotopy class of frames.

* `FarTopology.InstantonClosed.grading_of_inputs`: the theorem from these facts.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The grading theorem from its inputs.** -/
theorem grading_of_inputs (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (exists_admissible : ∀ (e : OrientedFrame o) (P : PerturbationSpace e),
      ∃ π : P.Element, IsAdmissible P.toPerturbationFamily π)
    (finite_classes : ∀ (e : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element),
      IsGeneric P.toPerturbationFamily π →
        Finite (IrreducibleCriticalClass P.toPerturbationFamily π))
    (exists_orientation : ∀ (e : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element),
      IsGeneric P.toPerturbationFamily π →
        Nonempty (OrientationData P.toPerturbationFamily π))
    (grade_indexOne : ∀ (e : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element),
      IsGeneric P.toPerturbationFamily π →
        ∀ α ∈ criticalSet P.toPerturbationFamily π, IsIrreducible e α →
        ∀ β ∈ criticalSet P.toPerturbationFamily π, IsIrreducible e β →
        ∀ A, IsFlowLine P.toPerturbationFamily π α β A →
          HasIndexOne P.toPerturbationFamily π A → ∀ i j : ZMod 8,
            IsGrade P.toPerturbationFamily π α i → IsGrade P.toPerturbationFamily π β j →
              i = j + 1)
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
    (grade_indexZero : ∀ (e e' : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element)
      (P' : PerturbationSpace e') (π' : P'.Element),
      IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
        ∀ H : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π', H.IsRegular →
        ∀ α ∈ criticalSet P.toPerturbationFamily π, IsIrreducible e α →
        ∀ β ∈ criticalSet P'.toPerturbationFamily π', IsIrreducible e' β →
        ∀ A, H.IsFlowLine α β A →
          (∀ u ∈ sections e, H.linearizedOperator A u = 0 → u = 0) → ∀ i j : ZMod 8,
            IsGrade P.toPerturbationFamily π α i → IsGrade P'.toPerturbationFamily π' β j → i = j)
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
    (exists_comparable : ∀ (e e₀ : OrientedFrame o) (P₀ : PerturbationSpace e₀) (π₀ : P₀.Element)
      (d₀ : OrientationData P₀.toPerturbationFamily π₀),
      IsAdmissible P₀.toPerturbationFamily π₀ →
        ∃ (e₁ : OrientedFrame o) (P₁ : PerturbationSpace e₁) (π₁ : P₁.Element)
          (d₁ : OrientationData P₁.toPerturbationFamily π₁),
          IsAdmissible P₁.toPerturbationFamily π₁ ∧
          (∀ j : ZMod 8, Nonempty (gradedHomology d₁ j ≃+ gradedHomology d₀ j)) ∧
          ∀ (P : PerturbationSpace e) (π : P.Element),
            Nonempty (Homotopy P.toPerturbationFamily π P₁.toPerturbationFamily π₁)) :
    (∀ (e : OrientedFrame o) (A : Form M), IsConnection A → ∀ g ∈ gaugeGroup M,
        chernSimons e (gaugeTransform e g A) = chernSimons e A + gaugeDegree e g) ∧
      (Nonempty (OrientedFrame o) ∧ ∀ e : OrientedFrame o, Nonempty (PerturbationSpace e) ∧
        ∀ P : PerturbationSpace e,
          criticalSet P.toPerturbationFamily P.zero = {A | IsConnection A ∧ starCurvature e A = 0} ∧
            (∃ π : P.Element, IsGeneric P.toPerturbationFamily π) ∧
              ∃ π : P.Element, IsAdmissible P.toPerturbationFamily π) ∧
      (∀ (e : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element),
        IsGeneric P.toPerturbationFamily π →
        Finite (IrreducibleCriticalClass P.toPerturbationFamily π) ∧ (∃ δ,
          IsShift P.toPerturbationFamily π δ) ∧
            Nonempty (OrientationData P.toPerturbationFamily π) ∧
          (∀ α ∈ criticalSet P.toPerturbationFamily π, IsIrreducible e α →
            (∀ δ, IsShift P.toPerturbationFamily π δ → ∀ B, IsPath 0 α B →
              ∃ n : ℤ, SpectralFlow.IsSpectralFlow
                (fun t => shiftedHessian P.toPerturbationFamily π δ (B t)) 0 1 n) ∧
              ∀ g ∈ gaugeGroup M, ∀ i j : ZMod 8,
                IsGrade P.toPerturbationFamily π α i →
                  IsGrade P.toPerturbationFamily π (gaugeTransform e g α) j → i = j) ∧
          (∀ δ, IsShift P.toPerturbationFamily π δ → ∀ A, IsConnection A → ∀ g ∈ gaugeGroup M, ∀ B,
            IsPath A (gaugeTransform e g A) B →
              ∃ n : ℤ, SpectralFlow.IsSpectralFlow
                (fun t => shiftedHessian P.toPerturbationFamily π δ (B t)) 0 1 n ∧
                (n : ℝ) = 8 * gaugeDegree e g) ∧
          ∀ d : OrientationData P.toPerturbationFamily π,
            (∀ j : ZMod 8, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j) ∧
              Nonempty (homology d ≃+ ((j : ZMod 8) → gradedHomology d j))) ∧
      (∀ (e e' : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element)
        (P' : PerturbationSpace e') (π' : P'.Element) (d : OrientationData P.toPerturbationFamily π)
        (d' : OrientationData P'.toPerturbationFamily π'), IsAdmissible P.toPerturbationFamily π →
          IsAdmissible P'.toPerturbationFamily π' →
          (Nonempty (Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π') →
            ∃ H : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π', H.IsRegular) ∧
            ∀ H : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π', H.IsRegular →
              IsGradedQuasiIso d d' (H.continuationMap d d')) ∧
      ∀ (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N]
        (o' : Manifold.Orientation (𝓡 3) N) (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N), o.Preserves o' f →
        ∀ (e : OrientedFrame o) (e' : OrientedFrame o') (P : PerturbationSpace e) (π : P.Element)
          (P' : PerturbationSpace e') (π' : P'.Element)
          (d : OrientationData P.toPerturbationFamily π)
          (d' : OrientationData P'.toPerturbationFamily π'),
            IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
            ∀ j : ZMod 8, Nonempty (gradedHomology d j ≃+ gradedHomology d' j) := by
  have hM' := hM
  obtain ⟨-, _, _, -, hconn, -⟩ := hM'
  have : PreconnectedSpace M := hconn.toPreconnectedSpace
  have hshift : ∀ (e : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element),
      IsGeneric P.toPerturbationFamily π → ∃ δ, IsShift P.toPerturbationFamily π δ :=
    fun e P π hπ =>
      have := finite_classes e P π hπ
      exists_isShift _ _ fun A hA _ => hπ.1 A hA
  have hlower : ∀ (e : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element),
      IsGeneric P.toPerturbationFamily π → ∀ (d : OrientationData P.toPerturbationFamily π)
        (j : ZMod 8), (degreePart d (j + 1)).map (differential d) ≤ degreePart d j :=
    fun e P π hπ d => map_differential_degreePart_le_of_grades d (exists_hasDegree _ _)
      (grade_indexOne e P π hπ)
  have hkeep : ∀ (e e' : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element)
      (P' : PerturbationSpace e') (π' : P'.Element)
      (d : OrientationData P.toPerturbationFamily π)
      (d' : OrientationData P'.toPerturbationFamily π'), IsAdmissible P.toPerturbationFamily π →
        IsAdmissible P'.toPerturbationFamily π' →
        ∀ H : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π', H.IsRegular →
          ∀ j, (degreePart d j).map (H.continuationMap d d') ≤ degreePart d' j := by
    intro e e' P π P' π' d d' hπ hπ' H hH j
    refine map_continuationMap_degreePart_le d H d' (fun a b hab j ha => ?_) j
    obtain ⟨⟨A, g⟩, hg, hA, hker⟩ := hab
    obtain ⟨Ba, hBa, hBa'⟩ := (d.representative a).2
    obtain ⟨Bb, hBb, hBb'⟩ := exists_point_gaugeTransform _ _ d' b hg
    obtain ⟨i, hi⟩ := exists_hasDegree P'.toPerturbationFamily π' b
    have h := grade_indexZero e e' P π P' π' hπ hπ' H hH _ Ba.2.1 Ba.2.2 _ Bb.2.1 Bb.2.2 A
      (by rw [hBa, hBb]; exact hA) hker _ _ (isGrade_degree _ _ ha Ba hBa')
      (isGrade_degree _ _ hi Bb hBb')
    exact h ▸ hi
  have hquasi : ∀ (e e' : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element)
      (P' : PerturbationSpace e') (π' : P'.Element) (d : OrientationData P.toPerturbationFamily π)
      (d' : OrientationData P'.toPerturbationFamily π'), IsAdmissible P.toPerturbationFamily π →
        IsAdmissible P'.toPerturbationFamily π' →
        ∀ H : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π', H.IsRegular →
          IsGradedQuasiIso d d' (H.continuationMap d d') := by
    intro e e' P π P' π' d d' hπ hπ' H hH
    obtain ⟨R, hR⟩ := exists_reverse H
    obtain ⟨H', hH', hfr⟩ := exists_regular e' e P' π' P π hπ' hπ R
    obtain ⟨k, hk⟩ := continuation_homotopic e e' P π P' π' d d' hπ hπ' H hH H' hH'
      (funext hR ▸ hfr)
    obtain ⟨k', hk'⟩ := continuation_homotopic e' e P' π' P π d' d hπ' hπ H' hH' H hH
      (by simpa [funext hR] using hfr.reverse.symm)
    obtain ⟨dg, -, hdg⟩ := exists_degreePart_eq (exists_hasDegree P.toPerturbationFamily π)
    obtain ⟨dg', -, hdg'⟩ := exists_degreePart_eq (exists_hasDegree P'.toPerturbationFamily π')
    have hlow := hlower e P π hπ.2 d
    have hlow' := hlower e' P' π' hπ'.2 d'
    have h1 := hkeep e e' P π P' π' d d' hπ hπ' H hH
    have h2 := hkeep e' e P' π' P π d' d hπ' hπ H' hH'
    rw [hdg d] at hlow h1 h2
    rw [hdg' d'] at hlow' h1 h2
    rw [IsGradedQuasiIso, hdg d, hdg' d']
    exact isDegreeQuasiIso_of_any_homotopies hlow hlow'
      (continuation_comm e e' P π P' π' d d' hπ hπ' H hH)
      (continuation_comm e' e P' π' P π d' d hπ' hπ H' hH') h1 h2 hk hk'
  refine ⟨fun e A hA g hg => chernSimons_gaugeTransform e hA hg,
    ⟨GaugeAnalysis.HomologySphereFrame.nonempty_orientedFrame o hM, fun e =>
      ⟨nonempty_perturbationSpace e, fun P => ?_⟩⟩,
    fun e P π hπ => ⟨finite_classes e P π hπ, hshift e P π hπ, exists_orientation e P π hπ,
      fun α hα _ => ⟨fun δ _ B hB => exists_isSpectralFlow_shiftedHessian _ _ δ hB,
        fun g hg i j hi hj => (existsUnique_isGrade _ _ hα.1).unique hi
          ((isGrade_gaugeTransform_iff _ _ hα.1 hg j).1 hj)⟩,
      fun δ _ A _ g hg B hB =>
        exists_isSpectralFlow_eq_gaugeDegree e P.toPerturbationFamily π δ hg hB,
      fun d => ⟨hlower e P π hπ d,
        nonempty_homology_equiv_pi d (exists_hasDegree _ _) (hlower e P π hπ d)⟩⟩,
    fun e e' P π P' π' d d' hπ hπ' =>
      ⟨fun ⟨H⟩ => (exists_regular e e' P π P' π' hπ hπ' H).imp fun _ hK => hK.1,
        hquasi e e' P π P' π' d d' hπ hπ'⟩, ?_⟩
  · obtain ⟨π, hπ⟩ := exists_admissible e P
    exact ⟨criticalSet_zero_eq_flat _, ⟨π, hπ.2⟩, π, hπ⟩
  intro N _ _ _ _ _ _ o' f hf e e' P π P' π' d d' hπ hπ' j
  obtain ⟨e₀, hc⟩ := exists_carries f hf e'
  obtain ⟨φ₀⟩ := (hc.nonempty_homology_equiv d').2 j
  obtain ⟨e₁, P₁, π₁, d₁, hπ₁, h₁, hH⟩ := exists_comparable e e₀ (hc.spacePull P')
    (hc.elementPull π') (hc.dataPull d') ((hc.isAdmissible_pull_iff π').2 hπ')
  obtain ⟨H₀⟩ := hH P π
  obtain ⟨H, hreg, -⟩ := exists_regular e e₁ P π P₁ π₁ hπ hπ₁ H₀
  obtain ⟨φ⟩ := nonempty_degreeHomology_equiv (hquasi e e₁ P π P₁ π₁ d d₁ hπ hπ₁ H hreg) j
  obtain ⟨φ₁⟩ := h₁ j
  exact ⟨(φ.trans φ₁).trans φ₀.symm⟩

end FarTopology.InstantonClosed

end
