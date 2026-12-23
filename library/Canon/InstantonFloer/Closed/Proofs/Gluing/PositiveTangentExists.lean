/-
Every normalised trajectory of index two has a positive tangent.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexTwoIsolated
import Canon.InstantonFloer.Closed.Proofs.Gluing.NormalisedCurve
import Canon.InstantonFloer.Closed.Proofs.Gluing.PositiveTangentNear

/-!
# Positive tangents of index two

Along a normalised trajectory of index two the ends differ, so the velocity and a second kernel
vector are independent.  Two evaluations which see both frame the trajectory, the framing has a
sign, and the second vector or its negative spans with the velocity a positive plane.

## Main results

* `FarTopology.InstantonClosed.exists_isPositiveTangent`: a positive tangent at each point.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {P : PerturbationFamily e} {π : P.Element} {d : OrientationData P π} {η : ℝ}
  {a c : IrreducibleCriticalClass P π}

/-- **Each normalised trajectory of index two has a positive tangent.** -/
theorem exists_isPositiveTangent (hS : HasSwitchTheory P π) (hπ : IsAdmissible P π) (hη : 0 < η)
    (x : trajectoryModuli d η a c) : ∃ k, IsPositiveTangent d a c x.1 k := by
  obtain ⟨A, g, hg, hA, hlost, hxA⟩ := x.2
  have hne := rep_ne_gaugeTransform_of_lost hη hg hA.1 hlost
  obtain ⟨k, hks, hk0, hkv, -⟩ := exists_kernel_ne_velocity hA hne
  rw [← coe_sectionsSubmodule, SetLike.mem_coe] at hks
  lift k to sectionsSubmodule e using hks
  obtain ⟨v, hv⟩ : ∃ v : sectionsSubmodule e, (v : PairPath M) = velocity A :=
    ⟨⟨_, (Set.ext_iff.1 coe_sectionsSubmodule _).2 (velocity_mem_sections hA.1)⟩, rfl⟩
  have hrep : IsEndFraming P π (d.rep a) (d.framing a) := by
    rw [← pointFraming_rep d a]
    exact isEndFraming_pointFraming d (rep_mem_criticalSet d a) (isIrreducible_rep d a)
  have hcrit := gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d c)
  have hirr := isIrreducible_gaugeTransform (isIrreducible_rep d c) hg
  have hfc := isEndFraming_pointFraming d hcrit hirr
  have hinjα := injective_hessianEnd_of_isAdmissible hπ hrep
  have hinjβ := injective_hessianEnd_of_isAdmissible hπ hfc
  have hE := isEndPath_of_isFlowLine hA.1
  have hv0 : v ≠ 0 := fun h => formVelocity_ne_zero_of_isFlowLine hA.1 hne 0 (by
    have h1 : (velocity A 0).2 = 0 := by rw [← hv, h]; rfl
    exact h1)
  have hind : LinearIndependent ℝ ![v, k] := (LinearIndependent.pair_iff' hv0).2 fun r hr =>
    hkv r (by rw [← hv, ← hr]; rfl)
  have hDv : linearizedOperator P π A v = 0 := by
    rw [hv]; exact linearizedOperator_velocity hA.1
  obtain ⟨B, hB, -⟩ := exists_endTermPath (P := P) (π := π) hE hrep.1.1 hcrit.1
  obtain ⟨Q, hdet, -⟩ := exists_separatingPairings hA.1 hv hind
  obtain ⟨R, hR⟩ := exists_borderedPlane hA.1 (hπ.2.2 _ hrep.1 _ hcrit A hA.1) hinjα
    hinjβ hB hv hk0 (exists_combination_of_isIndexTwoTrajectory hA hDv hk0 hind) Q hdet
  obtain ⟨r₀, hr₀, hplane⟩ := exists_radius_kernelPlane hE hinjα hinjβ hB hR
  obtain ⟨-, hfr⟩ := hplane hE hcrit.1 fun t i z => by simpa using hr₀.le
  obtain ⟨q, hq, hdq, -⟩ := exists_evalForms_det_tendsto
    (hA := isConnection_trivial) (u := fun _ => v) (v := fun _ => k)
    tendsto_const_nhds tendsto_const_nhds hind
  have hb := hfr v k hDv hk0 hdet q hq hdq
  have hsw := hS.switchable (d.rep a) _ A (d.framing a) _ hrep hfc hE
  obtain ⟨σ, hσu, hσ⟩ := hsw.exists_isPathSign hb
  have hplus : ∀ u : sectionsSubmodule e, linearizedOperator P π A u = 0 →
      LinearIndependent ℝ ![v, u] → 0 < (σ : ℝ) * (q 0 v * q 1 u - q 1 v * q 0 u) →
      IsPositiveTangent d a c x.1 u := fun u hu hiu hp => by
    refine ⟨A, g, hg, hA.1, hxA, mem_sections u, hu, ?_⟩
    rw [← pointFraming_rep_gauge d c hg, ← hv]
    exact (hsw.isPositivePlane_iff hb rfl rfl hσ (sectionsSubmodule_le_orientationSubmodule v.2)
      (sectionsSubmodule_le_orientationSubmodule u.2)
      (by rw [pathOperator_hessian_zero]; exact hDv) (by rw [pathOperator_hessian_zero]; exact hu)
      (LinearIndependent.pair_iff.2 fun r s hrs =>
        LinearIndependent.pair_iff.1 hiu r s (Subtype.ext hrs))).2 hp
  have hσ0 : (σ : ℝ) ≠ 0 := by exact_mod_cast hσu.ne_zero
  rcases lt_or_gt_of_ne (mul_ne_zero hσ0 hdq) with h | h
  · refine ⟨_, hplus (-k) ?_ ?_ ?_⟩
    · have hl := isLinearMap_linearizedOperator (P := P) (π := π) hA.1.1
        (sectionsSubmodule_le_smoothPaths (e := e))
      rw [hl.map_neg, hk0, neg_zero]
    · exact LinearIndependent.pair_iff.2 fun r s hrs => by
        obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hind r (-s) (by
          rwa [neg_smul, ← smul_neg])
        exact ⟨h1, neg_eq_zero.1 h2⟩
    · rw [(isLinearMap_evalForms (sectionsSubmodule e) (hq 1)).map_neg,
        (isLinearMap_evalForms (sectionsSubmodule e) (hq 0)).map_neg]
      linarith
  · exact ⟨_, hplus k hk0 hind h⟩

end FarTopology.InstantonClosed

end
