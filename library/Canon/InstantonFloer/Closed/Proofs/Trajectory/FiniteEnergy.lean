/-
Solutions of the flow equation on which the perturbed functional is bounded are trajectories.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.JetBound
import Canon.InstantonFloer.Closed.Proofs.Trajectory.SliceGap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.BubbleLimit
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SectionCokernel
import Canon.Lemmas.FurtherNotions.InstantonFloer.Instanton

/-!
# Solutions of finite energy

The energy of a solution of the flow equation is the drop of the perturbed Chern–Simons functional.
If this is finite, the energy of the windows far out is small, which bounds the velocity.  So where
all critical points are non-degenerate the solution approaches two of them exponentially with all
derivatives: the exponential convergence in the definitions of trajectories and instantons is
automatic.

## Main results

* `FarTopology.InstantonClosed.exists_isFlowLine_of_bounded_chernSimons`
* `FurtherNotions.InstantonFloer.exists_isInstanton_of_bounded_chernSimons`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {P : PerturbationFamily e} {π : P.Element} {A : ℝ → Form M} {m : ℝ}

namespace FarTopology.InstantonClosed

/-- **A solution with bounded functional is a trajectory** if all critical points are
non-degenerate. -/
theorem exists_isFlowLine_of_bounded_chernSimons
    (hnd : ∀ γ ∈ criticalSet P π, IsNondegenerate P π γ) (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) (hflow : ∀ t, formVelocity A t = vectorField P π (A t))
    (hm : ∀ t, |perturbedChernSimons P π (A t)| ≤ m) :
    ∃ α ∈ criticalSet P π, ∃ β ∈ criticalSet P π, IsFlowLine P π α β A := by
  obtain ⟨ε, hε, hreg⟩ := exists_velocity_le_of_small P π
  obtain ⟨V₁, hV₁⟩ := hreg 1 one_pos
  set F : ℝ → ℝ := fun t => perturbedChernSimons P π (A t) with hF
  have hanti : Antitone F := antitone_of_hasDerivAt_nonpos
    (fun t => hasDerivAt_perturbedChernSimons_of_solution hA hA' (hflow t))
    fun t => by
      simp only [Pi.zero_apply, neg_nonpos]
      exact mul_nonneg (by positivity) (l2Inner_self_nonneg _)
  -- the energy of the windows far out is small
  have hlim : Tendsto (fun t => F (t - 1) - F (t + 1)) (atBot ⊔ atTop) (𝓝 0) := by
    have htop := tendsto_atTop_ciInf hanti ⟨-m, by rintro _ ⟨t, rfl⟩; exact (abs_le.1 (hm t)).1⟩
    have hbot := tendsto_atBot_ciSup hanti ⟨m, by rintro _ ⟨t, rfl⟩; exact (abs_le.1 (hm t)).2⟩
    refine tendsto_sup.2 ⟨?_, ?_⟩
    · simpa [Function.comp_def, sub_eq_add_neg] using
        (hbot.comp (tendsto_atBot_add_const_right _ (-1) tendsto_id)).sub
          (hbot.comp (tendsto_atBot_add_const_right _ 1 tendsto_id))
    · simpa [Function.comp_def, sub_eq_add_neg] using
        (htop.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)).sub
          (htop.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))
  have hsmall : ∀ᶠ t in atBot ⊔ atTop, ∀ i x, ‖formVelocity A t i x‖ ≤ V₁ := by
    filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (2 * Real.pi ^ 2) by
      positivity))] with t ht
    refine hV₁ A hA hA' t (fun s _ => hflow s) ?_
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      integral_Icc_energy hA hA' (by linarith) fun s _ => hflow s]
    rw [lt_div_iff₀ (by positivity)] at ht
    linarith
  -- so the velocity is bounded
  obtain ⟨T₁, hT₁⟩ := eventually_atBot.1 (eventually_sup.1 hsmall).1
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (eventually_sup.1 hsmall).2
  choose C hC using fun i => ((isCompact_Icc (a := T₁) (b := T₂)).prod
    isCompact_univ).exists_bound_of_continuousOn
      ((isSmoothPath_formVelocity hA i).continuous.continuousOn)
  refine exists_isFlowLine_of_bounded_velocity (hasJetBounds P π)
    (fun γ hγ => exists_gap_of_isNondegenerate P hγ.1 (hnd γ hγ)) hA hA' hflow
    (V := max V₁ (∑ i, |C i|)) (fun t i x => ?_) hm
  rcases le_or_gt t T₁ with h | h
  · exact (hT₁ t h i x).trans (le_max_left _ _)
  rcases le_or_gt T₂ t with h' | h'
  · exact (hT₂ t h' i x).trans (le_max_left _ _)
  · exact ((hC i (t, x) ⟨⟨h.le, h'.le⟩, mem_univ x⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)))).trans (le_max_right _ _)

end FarTopology.InstantonClosed

namespace FurtherNotions.InstantonFloer

open FarTopology.InstantonClosed

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- The size of the derivatives along the frame does not depend on the sign of a function. -/
private theorem norm_iteratedDeriv_neg (w : List (Fin 3)) (f : M → ℍ[ℝ]) (x : M) :
    ‖e.iteratedDeriv w (-f) x‖ = ‖e.iteratedDeriv w f x‖ := by
  suffices h : e.iteratedDeriv w (-f) = -e.iteratedDeriv w f by rw [h, Pi.neg_apply, norm_neg]
  induction w with
  | nil => rfl
  | cons a w ih =>
    refine (congrArg (e.deriv a) ih).trans (funext fun x => ?_)
    show mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (-e.iteratedDeriv w f) x (e.toFun a x) = _
    rw [mfderiv_neg]
    rfl

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- A path of pairs that is small early is small late in reversed time, and conversely. -/
private theorem isExpSmall_reverse {T : Set ℝ} {u : PairPath M} (h : IsExpSmall e T u) :
    IsExpSmall e (Neg.neg ⁻¹' T) fun t => u (-t) := by
  obtain ⟨δ, hδ, hC⟩ := h
  refine ⟨δ, hδ, fun j w => (hC j w).imp fun C hC t ht x => ?_⟩
  have h1 := hC (-t) ht x
  rw [abs_neg] at h1
  rw [Cylinder.iterate_timeDeriv_neg]
  rcases neg_one_pow_eq_or ℝ j with hj | hj
  · simpa [hj] using h1
  · simpa [hj, norm_iteratedDeriv_neg] using h1

/-- **A solution with bounded functional is an instanton** if all critical points are
non-degenerate. -/
theorem exists_isInstanton_of_bounded_chernSimons (oY : Manifold.Orientation (𝓡 3) M)
    (hnd : ∀ γ ∈ criticalSet P π, IsNondegenerate P π γ) (hA : ∀ t, IsConnection (A t))
    (hA' : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => A p.1 a p.2)
    (hflow : ∀ t a x, deriv (fun s => A s a x) t + orientedField P π oY (A t) a x = 0)
    (hm : ∀ t, |perturbedChernSimons P π (A t)| ≤ m) :
    ∃ α ∈ criticalSet P π, ∃ β ∈ criticalSet P π, IsInstanton P π oY α β A := by
  rcases Manifold.Orientation.eq_or_eq_neg oY o with rfl | rfl
  · have hflow' : ∀ t a x, deriv (fun s => A (-s) a x) t = vectorField P π (A (-t)) a x :=
      fun t a x => by
        have h := hflow (-t) a x
        rw [orientedField_self] at h
        rw [deriv_comp_neg (fun s => A s a x) t, neg_eq_iff_add_eq_zero, h]
    obtain ⟨α, hα, β, hβ, h⟩ := exists_isFlowLine_of_bounded_chernSimons hnd
      (A := fun t => A (-t)) (fun a => (hA' a).comp
        ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) (fun t => hA _)
      (fun t => funext fun a => funext fun x => hflow' t a x) fun t => hm _
    refine ⟨β, hβ, α, hα, hA, hA', hflow, ?_, ?_⟩
    · simpa using isExpSmall_reverse h.2.2.2.2
    · simpa using isExpSmall_reverse h.2.2.2.1
  · obtain ⟨α, hα, β, hβ, h⟩ := exists_isFlowLine_of_bounded_chernSimons hnd hA' hA
      (fun t => funext fun a => funext fun x => by
        have h := hflow t a x
        rw [orientedField_opposite] at h
        exact eq_of_sub_eq_zero h) hm
    exact ⟨α, hα, β, hβ, (isInstanton_opposite_iff P π).2 h⟩

end FurtherNotions.InstantonFloer

end
