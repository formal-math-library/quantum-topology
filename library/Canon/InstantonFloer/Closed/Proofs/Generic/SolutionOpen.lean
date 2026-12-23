/-
Regular solutions of interpolating data have regular neighbours.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTermNear
import Canon.InstantonFloer.Closed.Proofs.Generic.SolutionGauge
import Canon.InstantonFloer.Closed.Proofs.Generic.SolutionJets
import Canon.InstantonFloer.Closed.Proofs.Generic.SolutionOnto
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PointMap
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance

/-!
# Regularity is open

Let all critical points of the two perturbations be non-degenerate.  A solution of the piece for
near data whose class is near that of a regular one is, in a gauge constant in time, uniformly near
it.  So its ends are near, their shifted Hessians stay injective, and its damped equation, whose
term is near, stays onto.

## Main results

* `FarTopology.InstantonClosed.exists_forall_near_isRegularSolution`: near solutions are regular.
* `FarTopology.InstantonClosed.exists_nhds_isRegularSolution`: regularity is open in a piece.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **Solutions near a regular one are regular**, also for near sequences, if all ends are
non-degenerate. -/
theorem exists_forall_near_isRegularSolution (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : ∀ α ∈ criticalSet P π, IsNondegenerate P π α)
    (hπ' : ∀ β ∈ criticalSet P' π', IsNondegenerate P' π' β) (H : Homotopy P π P' π')
    {a : lp (fun _ : ℕ => P.Element) 1} {α β : Form M} (hα : α ∈ criticalSet P π)
    (hβ : β ∈ criticalSet P' π') {A : ℝ → Form M} (hA : (withPath H a).IsFlowLine α β A)
    (hreg : IsRegularSolution (withPath H a) A) :
    ∃ ε > 0, ∀ q, ‖q - a‖ < ε → ∀ α' ∈ criticalSet P π, ∀ β' ∈ criticalSet P' π', ∀ v,
      (withPath H q).IsFlowLine α' β' v → (∀ t i x, ‖v t i x - A t i x‖ ≤ ε) →
        IsRegularSolution (withPath H q) v := by
  obtain ⟨r, hr, hαi, hβi, B, C, κ, hκ, hB, hm, hp⟩ :=
    exists_windowDamping_path (withPath H a) hA (hπ α hα) (hπ' β hβ) hα.1 hβ.1
  have htop := (isRegularSolution_iff (withPath H a) hA hB hκ hm hp (hπ α hα) (hπ' β hβ) hαi hβi
    (isBddSmooth_windowDamping r) (deriv_windowDamping_le (withPath H a) hr) hM).1 hreg
  have hcont : ∀ φ : PairFields e, Continuous fun t => movingHessian e H.frame t φ := fun φ =>
    continuous_iff_continuousAt.2 fun s => by
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro η hη
      set K := ‖movingHessian e H.frame s φ‖ + ‖toCompletion φ‖ + 1
      filter_upwards [eventually_norm_movingHessian_sub_le H.frame H.smooth_frame s (η / K)
        (by positivity)] with t ht
      rw [dist_eq_norm]
      refine (ht φ).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (lt_add_one _) hη
  obtain ⟨δ, hδ, hopen⟩ := exists_pathRightHandSides_eq_top_of_near hcont htop
  obtain ⟨D, hD0, hD⟩ := exists_norm_homotopyTerm_withPath_sub_le H a
  obtain ⟨ρm, hρm, hinjm⟩ := exists_forall_near_injective_shifted hα.1 hαi
  obtain ⟨ρp, hρp, hinjp⟩ := exists_forall_near_injective_shifted hβ.1 hβi
  refine ⟨min (δ / (4 * (D + 1))) (min ρm ρp), by positivity,
    fun q hq α' hα' β' hβ' v hv hd => ?_⟩
  simp only [lt_min_iff] at hq
  simp only [le_min_iff] at hd
  have hend : ∀ i x, ‖α' i x - α i x‖ ≤ ρm ∧ ‖β' i x - β i x‖ ≤ ρp := fun i x =>
    ⟨le_of_tendsto ((tendsto_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
        hv.2.2.2.1 i x).sub (tendsto_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
          hA.2.2.2.1 i x)).norm (.of_forall fun t => (hd t i x).2.1),
      le_of_tendsto ((tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
        hv.2.2.2.2 i x).sub (tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
          hA.2.2.2.2 i x)).norm (.of_forall fun t => (hd t i x).2.2)⟩
  have hαi' := hinjm π hα'.1 (by simpa using hρm.le) fun i x => (hend i x).1
  have hβi' := hinjp π' hβ'.1 (by simpa using hρp.le) fun i x => (hend i x).2
  obtain ⟨B', C', κ', hκ', hB', hm', hp', -, -⟩ := exists_dampedPath (withPath H q) hv hα'.1 hβ'.1
    (isBddSmooth_windowDamping r) (fun t => windowDamping_of_le r)
    (fun t => windowDamping_of_ge r)
  refine isRegularSolution_of_pathRightHandSides_eq_top (withPath H q) hv hB' hκ' hm' hp'
    (hπ α' hα') (hπ' β' hβ') hαi' hβi' (hopen B' (lt_of_le_of_lt
      ((BoundedContinuousFunction.norm_le (by positivity)).2 fun t =>
        norm_le_of_forall_coe (by positivity) fun u => ?_) (half_lt_self hδ)))
  rw [BoundedContinuousFunction.sub_apply, sub_apply, hB'.apply_coe, hB.apply_coe,
    ← Completion.coe_sub, Completion.norm_coe]
  simp only [dampedTerm, LinearMap.sub_apply, sub_sub_sub_cancel_right]
  refine (hD q t (hA.1 t) (hv.1 t) _ (by positivity : 0 < δ / (4 * (D + 1)))
    (fun i x => (hd t i x).1) u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
  have h4 : D * (δ / (4 * (D + 1))) ≤ δ / 4 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hq.1.le hD0]

/-- **Regular solutions have regular neighbours in a piece** if all critical points of the two
perturbations are non-degenerate. -/
theorem exists_nhds_isRegularSolution (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : ∀ α ∈ criticalSet P π, IsNondegenerate P π α)
    (hπ' : ∀ β ∈ criticalSet P' π', IsNondegenerate P' π' β) (H : Homotopy P π P' π') (k : ℕ)
    (a : lp (fun _ : ℕ => P.Element) 1) {B : ℝ → Form M} (hB : B ∈ solutionPiece H k a)
    (hreg : IsRegularSolution (withPath H a) B) :
    ∃ N ∈ 𝓝 (trajectoryClass e B), ∀ᶠ q in 𝓝 a, ∀ v ∈ solutionPiece H k q,
      trajectoryClass e v ∈ N → IsRegularSolution (withPath H q) v := by
  obtain ⟨α, hα, β, hβ, hflow, -⟩ := id hB
  obtain ⟨ε, hε, hnear⟩ :=
    exists_forall_near_isRegularSolution hM hπ hπ' H hα hβ hflow hreg
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_abs_transition_le (e := e) H.smooth_frame (a₀ := 0) (b₀ := 1)
    (fun t ht => by rw [H.frame_left t ht, H.frame_left 0 le_rfl])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl])
  obtain ⟨ρ, -, hclose⟩ :=
    exists_nhds_solutionClass_close (hasUniformSolutionJetBounds H) k hB
  obtain ⟨N, hN, hq⟩ := hclose 0 (ε / (3 * Λ + 1)) (by positivity)
  refine ⟨N, hN, ?_⟩
  filter_upwards [hq, Metric.ball_mem_nhds a hε] with q hq hqa v hv hvN
  obtain ⟨g, hg, hgv⟩ := hq v hv hvN
  obtain ⟨α', hα', β', hβ', hvl, -⟩ := id hv
  have hgl := homotopy_isFlowLine_gaugeTransform (withPath H q) hg hα'.1 hβ'.1 hvl
  have hd : ∀ t i x, ‖gaugeTransform (H.frame t) g (v t) i x - B t i x‖ ≤ ε := fun t i x => by
    have h := norm_matForm_sub_le (T := e.transition (H.frame t)) hΛ0
      (fun x i j => hΛ t i j x) (A' := gaugeTransform e g (fixedComponents e H.frame v t))
      (A := fixedComponents e H.frame B t) (fun i x => (hgv t i x [] le_rfl).2) i x
    rw [← congrFun (fixedComponents_gaugeTransform H v g) t] at h
    simp only [fixedComponents, matForm_transition_symm] at h
    refine h.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have := isRegularSolution_gaugeTransform (withPath H q) (star_mem_gaugeGroup hg) hgl.1
    (hnear q (mem_ball_iff_norm.1 hqa) _ (gaugeTransform_mem_criticalSet P π hg hα') _
      (gaugeTransform_mem_criticalSet P' π' hg hβ') _ hgl hd)
  simpa only [gaugeTransform_star_gaugeTransform hg] using this

end FarTopology.InstantonClosed

end
