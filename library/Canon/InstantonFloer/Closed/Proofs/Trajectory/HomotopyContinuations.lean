/-
Solutions of interpolating data continue across a bad time.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ContinuationCrossingBound
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ContinuationJets
import Canon.InstantonFloer.Closed.Proofs.Trajectory.Continuations
import Canon.InstantonFloer.Closed.Proofs.Trajectory.MovingCrossingJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.HomotopyUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovedFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovingCrossing

/-!
# Continuations of solutions of interpolating data

In the components of the first frame the field of interpolating data is covariant, has continuous
pairings with smooth forms and bounds of the derivatives in time by those of the slices, and its
bounded solutions off a time are moving crossings, so it has the crossing estimates.  So its limits
continue across a bad time.

## Main results

* `FarTopology.InstantonClosed.IsFieldSolutionOn.isMovingCrossing`: solutions as moving
  crossings.
* `FarTopology.InstantonClosed.hasCrossingJets_continuationField`: the crossing estimates.
* `FarTopology.InstantonClosed.exists_homotopy_continuation_of_velocity_le`: the continuation.
* `FarTopology.InstantonClosed.hasFieldContinuations_continuationField`: solutions of bounded
  energy continue across a bad time.
-/

open Set Filter MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')

omit [CompactSpace M] in
/-- A solution of interpolating data with bounded velocity off a time is a moving crossing. -/
theorem IsFieldSolutionOn.isMovingCrossing {W : ℝ → Form M} {a m b V : ℝ} (ha : a < m)
    (hb : m < b) (hW : IsFieldSolutionOn (continuationField H) W (Ioo a b \ {m}))
    (hV : ∀ t ∈ Ioo a b \ {m}, ∀ i x, ‖continuationField H t (W t) i x‖ ≤ V) :
    IsMovingCrossing e H.frame H.baseGradient W a b m where
  lt_left := ha
  lt_right := hb
  contMDiffOn := hW.smooth
  isConnection := hW.isConnection
  flow t ht := (hW.flow t ht).trans (continuationField_eq_frameStar H t (W t))
  exists_bound := ⟨V, fun t ht i x => by rw [hW.flow t ht]; exact hV t ht i x⟩

omit [CompactSpace M] in
/-- The gradients of interpolating data are those of a bounded Lipschitz path of perturbations of
the sum of the two families. -/
theorem exists_isElementPath_homotopy :
    ∃ σ N, IsElementPath (sumFamily P (movedFamily e P')) σ H.baseGradient N := by
  obtain ⟨N₀, hN₀⟩ := H.coeff_bound 0
  simp only [iteratedDeriv_zero] at hN₀
  obtain ⟨N₁, hN₁, hN₁'⟩ := exists_norm_coeff_sub_le H
  obtain ⟨K, hK⟩ : ∃ K, LipschitzWith K Real.smoothTransition :=
    ⟨_, Real.smoothTransition.lipschitzWith⟩
  set q := Real.smoothTransition
  set σ := fun t => sumElement ((1 - q t) • π + coeffElement H t) (movedElement e (q t • π'))
  have hn : ∀ (a : P.Element) (a' : P'.Element),
      ‖sumElement a (movedElement e a')‖ = ‖a‖ + ‖a'‖ := fun a a' => norm_sumElement a _
  have hσ : ∀ s t, σ s - σ t = sumElement ((q t - q s) • π + (coeffElement H s - coeffElement H t))
      (movedElement e ((q s - q t) • π')) := fun s t => by
    simp only [σ, sumElement_sub]
    exact congrArg₂ sumElement (by module)
      (Subtype.ext (funext fun i => (sub_mul (q s) (q t) (π'.1 i)).symm))
  have hsm : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) (v : E) (r : ℝ),
      |c| ≤ r → ‖c • v‖ ≤ r * ‖v‖ := fun c v r hc => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg v)
  refine ⟨σ, ‖π‖ + ‖π'‖ + |N₀| + (K * (‖π‖ + ‖π'‖) + N₁), fun t => ?_, fun s t => ?_,
    fun t B hB => ?_⟩
  · refine ((hn _ _).le.trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hsm _ π 1 ?_)
      ((hN₀ t).2.trans (le_abs_self N₀)))) (hsm _ π' 1 ?_))).trans ?_
    · exact abs_le.2 ⟨by linarith [Real.smoothTransition.le_one t],
        by linarith [Real.smoothTransition.nonneg t]⟩
    · exact abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg t],
        Real.smoothTransition.le_one t⟩
    · nlinarith [norm_nonneg π, norm_nonneg π', K.coe_nonneg]
  · have hq : |q s - q t| ≤ K * |s - t| := by simpa [Real.dist_eq] using hK.dist_le_mul s t
    show ‖σ s - σ t‖ ≤ _
    rw [hσ, hn]
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add (hsm (q t - q s) π _
      ((abs_sub_comm (q t) (q s)).trans_le hq))
      (hN₁' s t))) (hsm (q s - q t) π' _ hq)).trans ?_
    nlinarith [mul_nonneg (norm_nonneg π) (abs_nonneg (s - t)),
      mul_nonneg (norm_nonneg π') (abs_nonneg (s - t)), mul_nonneg (abs_nonneg N₀)
        (abs_nonneg (s - t))]
  · rw [gradient_sumElement _ _ hB, gradient_movedElement e _ hB, baseGradient_eq_cofactor,
      gradient_add_element P _ _ hB, gradient_smul_element P _ _ hB,
      gradient_smul_element P' _ _ (isConnection_matForm e e' hB), matForm_smul]
    abel

variable [T2Space M] [ConnectedSpace M]

/-- **The field of interpolating data has the crossing estimates.** -/
theorem hasCrossingJets_continuationField : HasCrossingJets e (continuationField H) := by
  intro W a m b V ha hb hW hV β β' hlim' hlim φs φ hφs hlimφ hdφ hmode l r hal hlm hmr hrb k
  choose N hN using H.coeff_bound
  obtain ⟨L, hL⟩ := exists_isMovingGradient_baseGradient (P₀ := P) (π₀ := π) (π' := π') N
  obtain ⟨K, hK⟩ := exists_isGaugeGradientPath_moving P P' L
  obtain ⟨G', D, hG⟩ := hK _ (hL H fun k t => (hN k t).2)
  have heq : ∀ᶠ t in 𝓝[≠] m, formVelocity W t = continuationField H t (W t) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ha hb), self_mem_nhdsWithin]
      with t ht hne using hW.flow t ⟨ht, hne⟩
  have hl := heq.filter_mono (nhdsWithin_mono m fun t (ht : t < m) => ht.ne)
  have hr := heq.filter_mono (nhdsWithin_mono m fun t (ht : m < t) => ht.ne')
  refine exists_formJet_bound_of_movingCrossing (isSmoothFramePath_homotopy H) zero_le_one
    (frame_eq_clamp H) hG (hW.isMovingCrossing H ha hb hV) hlim' hlim hφs hlimφ hdφ
    (fun ψ hψ => ?_) hal hlm hmr hrb k
  obtain ⟨⟨l₁, h₁, h₂⟩, l₂, h₃, h₄⟩ := hmode ψ hψ
  exact ⟨⟨l₁, h₁.congr' (hl.mono fun s hs => by simp only [hs]),
      h₂.congr' (hr.mono fun s hs => by simp only [hs])⟩,
    l₂, h₃.congr' (hr.mono fun s hs => by simp only [hs]),
    h₄.congr' (hl.mono fun s hs => by simp only [hs])⟩

/-- **Continuation of limits of solutions of interpolating data** from a bound of the velocity. -/
theorem exists_homotopy_continuation_of_velocity_le {A : ℕ → ℝ → Form M} {a m b E : ℝ}
    (ha : a < m) (hb : m < b) (hA : ∀ n, IsSmoothPath (A n))
    (hE : ∀ n, ∫ t in Icc a b, l2Inner e (formVelocity (A n) t) (formVelocity (A n) t) ≤ E)
    {g h : ℕ → M → ℍ[ℝ]} (hg : ∀ n, g n ∈ gaugeGroup M) (hh : ∀ n, h n ∈ gaugeGroup M)
    {wl wr : ℝ → Form M} (hwl : IsFieldSolutionOn (continuationField H) wl (Ioo a m))
    (hwr : IsFieldSolutionOn (continuationField H) wr (Ioo m b))
    (hl : ConvergesInGauge e A g wl (Ioo a m)) (hr : ConvergesInGauge e A h wr (Ioo m b))
    (hVl : ∃ δ > 0, ∃ V, ∀ t ∈ Ioo (m - δ) m, ∀ i x, ‖continuationField H t (wl t) i x‖ ≤ V)
    (hVr : ∃ δ > 0, ∃ V, ∀ t ∈ Ioo m (m + δ), ∀ i x, ‖continuationField H t (wr t) i x‖ ≤ V) :
    ∃ u ∈ gaugeGroup M, ∃ B, IsFieldSolutionOn (continuationField H) B (Ioo a b) ∧
      (∀ t ∈ Ioo a m, B t = wl t) ∧ ∀ t ∈ Ioo m b, gaugeTransform e u (B t) = wr t := by
  obtain ⟨L, -, hL⟩ := exists_isBoundedGradient H
  have hN : ∀ i c, IsSmoothFamily fun t x => frameStar e (H.frame t) x i c :=
    contMDiff_frameStar_family e H.smooth_frame
  refine exists_field_continuation_of_velocity_le (isFlowField_continuationField H)
    (fun J j w => exists_norm_continuationIterate_le H J j w) (hasCrossingJets_continuationField H)
    (fun t B hB i => ?_)
    (fun ψ hψ γ hγ ε hε => ?_) ha hb hA hE hg hh hwl hwr hl hr hVl hVr
  · rw [continuationField_eq_frameStar]
    exact continuous_finsetSum _ fun c _ =>
      ((hN i c).continuous.comp (Continuous.prodMk_right t)).smul
        (((isConnection_starCurvature (e := e) hB) c).1.continuous.add
          (continuous_baseGradient H t hB c))
  · simp only [continuationField_eq_frameStar]
    exact exists_eventually_abs_movingMode_sub_le hL (fun t B hB => continuous_baseGradient H t hB)
      hN hψ m hγ hε

/-- **Solutions of interpolating data of bounded energy continue across a bad time.** -/
theorem hasFieldContinuations_continuationField :
    HasFieldContinuations e (continuationField H) := by
  intro A hA hA' a m b E ha hb hflow hE hV g h hg hh wl wr hwl hwr hl hr
  obtain ⟨C₀, hC₀, hF⟩ := exists_isFramePathBounded_homotopy H
  obtain ⟨σ, N, hσ⟩ := exists_isElementPath_homotopy H
  obtain ⟨δ, hδ, V, hVl, hVr⟩ := exists_path_crossing_bound _ hC₀ hF (fun _ => hF)
    (fun _ _ _ _ => tendsto_const_nhds) (fun _ _ _ _ => tendsto_const_nhds) hσ (fun _ => hσ) hA hA'
    ha hb tendsto_const_nhds hflow hE hV hg hh hwl hwr hl hr
  exact exists_homotopy_continuation_of_velocity_le H ha hb hA hE hg hh hwl hwr hl hr
    ⟨δ, hδ, V, hVl⟩ ⟨δ, hδ, V, hVr⟩

end FarTopology.InstantonClosed

end
