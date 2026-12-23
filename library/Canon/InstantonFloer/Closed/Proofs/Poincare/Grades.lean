/-
The two gradings of the Poincaré sphere at the zero perturbation.
-/
import Canon.InstantonFloer.Closed.Grading
import Canon.InstantonFloer.Closed.Proofs.Poincare.Classes
import Canon.Lemmas.Gauge.TwistedSignature.FlowTransfer
import Canon.Lemmas.InstantonFloer.Closed.ZeroPerturbation

/-!
# The two gradings at the zero perturbation

On the link of `z₀² + z₁³ + z₂⁵` with a frame of the reversed orientation the critical points of
the unperturbed functional that are irreducible form two gauge classes.  When the grading of a
flat connection is minus its spectral flow on the orientation of the link, these have the gradings
`0` and `4`.

## Main results

* `InstantonFloer.Closed.Poincare.exists_two_grades_of_bridge`: the two classes and gradings.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Matrix (specialUnitaryGroup)
open FarTopology.InstantonClosed

set_option maxSynthPendingDepth 3

noncomputable section

namespace InstantonFloer.Closed.Poincare

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The gradings `0` and `4`.**  Two irreducible critical points at the zero perturbation, the
first of grading `0` and the second of grading `4`, represent all of them up to gauge. -/
theorem exists_two_grades_of_bridge (h : Manifold3.IsBrieskornManifold ![2, 3, 5] M o)
    (hH1 : ∀ A : Gauge.Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
      Subsingleton (A.twistedCohomology 1))
    {e : OrientedFrame (-o)} (P : PerturbationFamily e)
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)}
    (bridge : ∀ (A : Form M) (hA : IsConnection A), starCurvature e A = 0 → IsIrreducible e A →
      ∀ i, Gauge.IsSpectralFlow g o (gaugeConnection e hA) i → IsGrade P P.zero A (-i)) :
    ∃ A B : Form M, (A ∈ criticalSet P P.zero ∧ IsIrreducible e A ∧ IsGrade P P.zero A 0) ∧
      (B ∈ criticalSet P P.zero ∧ IsIrreducible e B ∧ IsGrade P P.zero B 4) ∧
      (¬ ∃ u ∈ gaugeGroup M, B = gaugeTransform e u A) ∧
      ∀ C ∈ criticalSet P P.zero, IsIrreducible e C →
        (∃ u ∈ gaugeGroup M, C = gaugeTransform e u A) ∨
          ∃ u ∈ gaugeGroup M, C = gaugeTransform e u B := by
  obtain ⟨A₁, A₂, h₁, h₂, ⟨f₁, i₁⟩, ⟨f₂, i₂⟩, hne, hall, hflow⟩ :=
    exists_two_classes_flow h hH1 e
  obtain ⟨j, hj⟩ := Gauge.exists_isSpectralFlow_closed g o (gaugeConnection e h₁)
  obtain ⟨j', hj'⟩ := Gauge.exists_isSpectralFlow_closed g o (gaugeConnection e h₂)
  have g₁ := bridge A₁ h₁ f₁ i₁ j hj
  have g₂ := bridge A₂ h₂ f₂ i₂ j' hj'
  have hcrit : ∀ {A : Form M}, A ∈ criticalSet P P.zero ↔
      IsConnection A ∧ starCurvature e A = 0 := fun {A} =>
    Set.ext_iff.1 (criticalSet_zero_eq_flat P) A
  have h4 : -(4 : ZMod 8) = 4 := by decide
  rcases hflow g j j' hj hj' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨A₁, A₂, ⟨hcrit.2 ⟨h₁, f₁⟩, i₁, by simpa using g₁⟩,
      ⟨hcrit.2 ⟨h₂, f₂⟩, i₂, h4 ▸ g₂⟩, hne,
      fun C hC hi => hall C (hcrit.1 hC).1 (hcrit.1 hC).2 hi⟩
  · exact ⟨A₂, A₁, ⟨hcrit.2 ⟨h₂, f₂⟩, i₂, by simpa using g₂⟩,
      ⟨hcrit.2 ⟨h₁, f₁⟩, i₁, h4 ▸ g₁⟩, fun hu => hne ((gaugeEquivalent_gaugeConnection_iff h₁ h₂).1
        ((gaugeEquivalent_gaugeConnection_iff h₂ h₁).2 hu).symm_specialUnitary),
      fun C hC hi => (hall C (hcrit.1 hC).1 (hcrit.1 hC).2 hi).symm⟩

end InstantonFloer.Closed.Poincare

end
