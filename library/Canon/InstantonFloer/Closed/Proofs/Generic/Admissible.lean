/-
The regularity model of the trajectories between non-degenerate critical points.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.RegularOpen
import Canon.InstantonFloer.Closed.Proofs.Generic.TrajectoryPieces
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityFredholm
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityNear
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityRegular
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.Residual
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeSpaceCountable

/-!
# The regularity model of trajectories

Near a trajectory between non-degenerate critical points the trajectories of near perturbations
are, in a gauge, zeros of one smooth Fredholm map whose derivative has dense range together with
the perturbations, and are regular where it is onto.  Constant trajectories are regular.

## Main results

* `FarTopology.InstantonClosed.hasRegularityModel_trajectoryPiece`: the model at a trajectory.
* `FarTopology.InstantonClosed.isRegular_of_constant`: constant trajectories are regular.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [T2Space M] in
/-- Regularity passes back along a gauge transformation. -/
theorem isRegular_of_gaugeTransform [ConnectedSpace M] {P : PerturbationFamily e} {π : P.Element}
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    (h : IsRegular P π fun t => gaugeTransform e g (A t)) : IsRegular P π A := by
  simpa [gaugeTransform_star_gaugeTransform hg] using
    isRegular_gaugeTransform (star_mem_gaugeGroup hg)
      (fun t => isConnection_gaugeTransform e hg (hA t)) h

/-- **The model at a trajectory in a piece.** -/
theorem hasRegularityModel_trajectoryPiece [ConnectedSpace M] (P : PerturbationSpace e)
    {π : P.toPerturbationFamily.Element}
    (hnd : ∀ A ∈ criticalSet P.toPerturbationFamily π,
      IsNondegenerate P.toPerturbationFamily π A) (k : ℕ) {u : ℝ → Form M}
    (hu : u ∈ trajectoryPiece P.toPerturbationFamily k π)
    (hdense : ∀ α β (hα : α ∈ criticalSet P.toPerturbationFamily π),
      β ∈ criticalSet P.toPerturbationFamily π → α ≠ β →
      ∀ h : IsFlowLine P.toPerturbationFamily π α β u,
        ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → ∀ (m : VelocityModel P.toPerturbationFamily hα.1 r) w,
      m.Reads u h.1 w →
        (((fderiv ℝ m.map (π, w)).comp (ContinuousLinearMap.inr ℝ _ _)).range ⊔
          (Submodule.span ℝ (Set.univ : Set P.toPerturbationFamily.Element)).map
            ((fderiv ℝ m.map (π, w)).comp (ContinuousLinearMap.inl ℝ _ _) :
              P.toPerturbationFamily.Element →ₗ[ℝ] _)).topologicalClosure = ⊤) :
    HasRegularityModel (trajectoryPiece P.toPerturbationFamily k)
      (IsRegular P.toPerturbationFamily) (trajectoryClass e) Set.univ π u := by
  obtain ⟨α, hα, β, hβ, h, hdrop, -⟩ := id hu
  have hne : α ≠ β := fun he => by
    rw [he, sub_self] at hdrop
    exact absurd hdrop (not_le.2 (by positivity))
  have hαn := hnd α hα
  have hβn := hnd β hβ
  obtain ⟨r₁, hr₁, hfred⟩ := exists_derivative_isFredholm hα hβ hαn hβn h
  obtain ⟨r₂, hr₂, hdense⟩ := hdense α β hα hβ hne h
  obtain ⟨r₃, hr₃, hnear⟩ := exists_nhds_trajectoryClass_reads hu h hα.1
  obtain ⟨μ, hμ, hinjα⟩ := exists_injective_shiftedHessianEnd hα.1 hαn
  obtain ⟨ν, hν, hinjβ⟩ := exists_injective_shiftedHessianEnd hβ.1 hβn
  obtain ⟨δ, hδ, hdec⟩ := exists_weight_vectorField h hα.1 hβ.1
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 < r ∧
      r < min r₁ (min r₂ (min r₃ (min (μ / 2) (min (ν / 2) δ)))) :=
    exists_between (by positivity)
  simp only [lt_min_iff] at hr'
  obtain ⟨hlt₁, hlt₂, hlt₃, hltμ, hltν, hltδ⟩ := hr'
  have hm := hinjα (2 * r) 0 (by positivity)
    (by rw [abs_of_pos (by positivity)]; linarith) (by rwa [abs_zero])
  have hp := hinjβ (-2 * r) 0 (by simp [hr.ne'])
    (by rw [abs_of_neg (by linarith)]; linarith) (by rwa [abs_zero])
  obtain ⟨m⟩ := exists_velocityModel P.toPerturbationFamily hα.1 hr
  obtain ⟨w, hw⟩ := m.exists_reads h hα.1 hβ.1 hr.le hltδ (hdec δ le_rfl)
  obtain ⟨hker, hcl, hcok⟩ := hfred r hr hlt₁ m w hw
  have := P.toPerturbationFamily.completeSpace_element
  refine ⟨Completion (PairFields e) × VelocityPaths e,
    VelocityPaths e × Completion (PairFields e), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, univ, m.map, w, isOpen_univ, mem_univ _,
    m.contDiff_map.contDiffOn, hw.map_eq_zero h hα hβ.1 ?_, hker, hcl, hcok,
    hdense r hr hlt₂ m w hw, fun hreg => ?_, fun O hO => ?_⟩
  · rw [sub_self]
    funext x
    simp [covAdjoint, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact Finset.sum_eq_zero fun _ _ => add_zero 0
  · obtain ⟨ε, hε, hopen⟩ := exists_forall_near_isRegular hr h hα hβ hm hp hreg
    obtain ⟨ρ, -, hclose⟩ := exists_nhds_trajectoryClass_close k hu
    obtain ⟨N, hN, hev⟩ := hclose 0 (ε / 2) (half_pos hε)
    refine ⟨N, hN, ?_⟩
    filter_upwards [hev, Metric.ball_mem_nhds π hε] with q hq hqπ v hv hvN
    obtain ⟨g, hg, hgv⟩ := hq v hv hvN
    obtain ⟨α', hα', β', hβ', hv', -, -⟩ := hv
    refine isRegular_of_gaugeTransform hg hv'.1 (hopen q
      (isFlowLine_gaugeTransform hg hα'.1 hβ'.1 hv') (gaugeTransform_mem_criticalSet _ _ hg hα')
      (gaugeTransform_mem_criticalSet _ _ hg hβ') (by rwa [mem_ball_iff_norm] at hqπ) fun t a x =>
        (hgv t a x [] le_rfl).2.trans_lt (half_lt_self hε))
  · obtain ⟨ρm, hρm, hinjm⟩ := exists_forall_near_injective_shifted hα.1 hm
    obtain ⟨ρp, hρp, hinjp⟩ := exists_forall_near_injective_shifted hβ.1 hp
    obtain ⟨N, hN, hev⟩ := hnear r hr hlt₃ m w hw O hO (min ρm ρp) (lt_min hρm hρp)
    refine ⟨N, hN, ?_⟩
    filter_upwards [hev, Metric.closedBall_mem_nhds π (lt_min hρm hρp)] with q hq hqπ v hv hvN
    obtain ⟨g, hg, α', hα', β', hβ', h', w', hslice, hO', hw', hclose⟩ := hq v hv hvN
    refine ⟨w', hO', hw'.map_eq_zero h' hα' hβ'.1 hslice, fun hD => ?_⟩
    rw [mem_closedBall_iff_norm, le_min_iff] at hqπ
    simp only [lt_min_iff] at hclose
    have hm' := hinjm q hα'.1 hqπ.1 fun a x =>
      (norm_sub_ends_le h h' (fun t a x => (hclose t a x).1.le) a x).1
    have hp' := hinjp q hβ'.1 hqπ.2 fun a x =>
      (norm_sub_ends_le h h' (fun t a x => (hclose t a x).2.le) a x).2
    obtain ⟨a', -, b', -, hv', -, -⟩ := hv
    exact isRegular_of_gaugeTransform hg hv'.1 (isRegular_of_surjective _ hα' hβ'
      (isNondegenerate_of_injective_shifted hα' hm') (isNondegenerate_of_injective_shifted hβ' hp')
      h' hr hm' hp' hw' hD)

/-- A constant trajectory at a non-degenerate point is regular. -/
theorem isRegular_of_constant [ConnectedSpace M] {P : PerturbationFamily e} {π : P.Element}
    {α β : Form M} {A : ℝ → Form M} (hα : α ∈ criticalSet P π) (hβ : β ∈ criticalSet P π)
    (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P π β) (h : IsFlowLine P π α β A)
    (hA : ∀ t, A t = α) : IsRegular P π A := by
  obtain ⟨μ, hμ, hinjα⟩ := exists_injective_shiftedHessianEnd hα.1 hαn
  obtain ⟨ν, hν, hinjβ⟩ := exists_injective_shiftedHessianEnd hβ.1 hβn
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 < r ∧ r < min (μ / 2) (ν / 2) :=
    exists_between (by positivity)
  simp only [lt_min_iff] at hr'
  have hd : ∀ j, IsBddSmooth j fun t => -2 * r * Real.tanh t := fun j => by
    simpa using (isBddSmooth_tanh j).map ((-2 * r) • ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_velocityTerm P π hα.1 h.1
    (Cylinder.isBddPairPath_sub_of_isFlowLine h hα.1 hβ.1 hα.1) hd
    (fun j => isBddSmooth_const (0 : ℝ) j)
  exact isRegular_of_forall_eq h hα.1 hβ.1 hB (exists_rate_tanh r) hαn hβn
    (exists_damping_tanh hr.le)
    (hinjα (2 * r) 0 (by positivity) (by rw [abs_of_pos (by positivity)]; linarith)
      (by rwa [abs_zero]))
    (hinjβ (-2 * r) 0 (by simp [hr.ne']) (by rw [abs_of_neg (by linarith)]; linarith)
      (by rwa [abs_zero])) hA

end FarTopology.InstantonClosed

end
