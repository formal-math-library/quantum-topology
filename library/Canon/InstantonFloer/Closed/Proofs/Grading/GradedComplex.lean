/-
The complex of a generic perturbation is graded modulo eight.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Grading.DegreeSum
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.DegreeLowering
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.EndFraming
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.GaugeGrade
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.IndexOne
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Shift
import Canon.Lemmas.GaugeAnalysis.ClosedVariation

/-!
# The graded complex of a generic perturbation

The spectral flow along a path of connections from `A` to `u · A` is `8 deg u`, so gauge equivalent
connections have one grading modulo eight.  It drops by one along a trajectory of index one, so the
differential has degree `-1` and the homology is the sum of its parts.

* `FurtherProofs.InstantonDegrees.isGradient_zero_iff`: the critical points of the Chern-Simons
  functional are the flat connections.
* `FurtherProofs.InstantonDegrees.exists_flow`: the flow along a path of connections.
* `FurtherProofs.InstantonDegrees.exists_grade`: the grading of a gauge class.
* `FurtherProofs.InstantonDegrees.exists_degrees`: the degree of the differential and the
  splitting of the homology.
-/

open scoped Manifold ContDiff Quaternion
open InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.InstantonDegrees

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **The critical points of the Chern-Simons functional are the flat connections.** -/
theorem isGradient_zero_iff {A : Form M} (hA : IsConnection A) :
    IsGradient e (chernSimons e) A 0 ↔ starCurvature e A = 0 := by
  have h0 (b : Form M) : l2Inner e 0 b = 0 := by simp [l2Inner]
  rw [← GaugeAnalysis.forall_hasDerivAt_chernSimons_iff e hA]
  exact ⟨fun h b hb => h0 b ▸ h.2 b hb fun _ => .of_compactSpace _,
    fun h => ⟨isConnection_trivial, fun b hb _ => (h0 b).symm ▸ h b hb⟩⟩

variable {P : PerturbationFamily e} {π : P.Element}

variable (P π) in
/-- **Every path of connections has a spectral flow**, and it is `8 deg u` if the path ends at the
transform of its start by the gauge transformation `u`. -/
theorem exists_flow (δ : ℝ) {A A' : Form M} {B : ℝ → Form M} (hB : IsPath A A' B) :
    ∃ n : ℤ, SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n ∧
      ∀ u ∈ gaugeGroup M, A' = gaugeTransform e u A → (n : ℝ) = 8 * gaugeDegree e u := by
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_shiftedHessian P π δ hB
  refine ⟨n, hn, ?_⟩
  rintro u hu rfl
  obtain ⟨m, hm, hdeg⟩ := exists_isSpectralFlow_eq_gaugeDegree e P π δ hu hB
  rw [hn.unique hm, hdeg]

variable (P π) in
/-- **The grading of a gauge class** of connections. -/
theorem exists_grade {A : Form M} (hA : IsConnection A) :
    ∃ i, ∀ u ∈ gaugeGroup M, ∀ j, IsGrade P π (gaugeTransform e u A) j ↔ j = i := by
  obtain ⟨i, hi, huniq⟩ := existsUnique_isGrade P π hA
  exact ⟨i, fun u hu j => (isGrade_gaugeTransform_iff P π hA hu j).trans
    ⟨huniq j, fun hj => hj ▸ hi⟩⟩

/-- **The differential of a generic perturbation has degree `-1`, and the homology is the sum of its
parts in the eight degrees.** -/
theorem exists_degrees [ConnectedSpace M] {δ : ℝ} (hδ : IsShift P π δ) (d : OrientationData P π) :
    (∀ j, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j) ∧
      ∃ Φ : homology d ≃+ ((j : ZMod 8) → gradedHomology d j),
        ∀ j (x : degreePart d j) (hx : differential d x = 0),
          Φ (QuotientAddGroup.mk ⟨x, hx⟩) = Pi.single j (QuotientAddGroup.mk ⟨x, x.2, hx⟩) := by
  have hdeg := exists_hasDegree P π
  have hlow := map_differential_degreePart_le_of_grades d hdeg
    fun α hα hα' β hβ hβ' A hA hone i j hi hj =>
      grade_eq_add_one_of_hasIndexOne P π ⟨hα, hα'⟩ ⟨hβ, hβ'⟩ hA hone hδ hi hj
  exact ⟨hlow, exists_splitting d hdeg hlow⟩

end FurtherProofs.InstantonDegrees

end
