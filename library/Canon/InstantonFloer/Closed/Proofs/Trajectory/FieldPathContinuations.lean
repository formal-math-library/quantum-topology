/-
Solutions of paths of frames and gradients continue across a bad time.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.HomotopyContinuations
import Canon.InstantonFloer.Closed.Proofs.Trajectory.LocalData
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedPhase
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.LocalFields

/-!
# Continuations along paths of frames and gradients

Near each time the field of a smooth path of frames and of the gradients of two smooth paths of
perturbations is that of interpolating data, so it is the field of a flow equation, and limits in
gauges with bounded velocity next to a time continue across it.  Along a sequence of such paths
with common bounds, converging at every time, the limits of solutions of bounded energy have
bounded velocity next to a bad time, so they continue across it.

## Main results

* `FarTopology.InstantonClosed.isFlowField_componentsField`: the flow equation.
* `FarTopology.InstantonClosed.hasContinuationsAlong_componentsField`: the continuations along a
  sequence.
* `FarTopology.InstantonClosed.hasFieldContinuations_componentsField`: those of one path.
* `FarTopology.InstantonClosed.hasContinuationsAlong_frameFamily`: those along parameters of a
  family of paths of frames.
-/

open Set Filter MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {P' : PerturbationFamily e'}

omit [CompactSpace M] [T2Space M] in
/-- The gradients of two paths of perturbations, the second of another frame, are those of one
path of the sum of the families. -/
theorem isElementPath_sumElement {η : ℝ → P.Element} {η' : ℝ → P'.Element}
    {G : ℝ → Form M → Form M} {N : ℝ}
    (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B +
      matForm (cofactorField e' e) (P'.gradient (η' t) (matForm (e.transition e') B)))
    (hN : ∀ t, ‖η t‖ + ‖η' t‖ ≤ N)
    (hL : ∀ s t, ‖η s - η t‖ + ‖η' s - η' t‖ ≤ N * |s - t|) :
    IsElementPath (sumFamily P (movedFamily e P'))
      (fun t => sumElement (η t) (movedElement e (η' t))) G N where
  bound t := (norm_sumElement (η t) (movedElement e (η' t))).trans_le (hN t)
  lipschitz s t := by
    show ‖sumElement (η s) (movedElement e (η' s)) - sumElement (η t) (movedElement e (η' t))‖ ≤ _
    rw [sumElement_sub, norm_sumElement]
    exact hL s t
  eq t B hB := by
    rw [hG t B hB, gradient_sumElement _ _ hB, gradient_movedElement e _ hB]

variable {F : ℝ → OrientedFrame o} (hF : IsSmoothFramePath e F) {s₀ : ℝ}
  (hs₀ : F s₀ = e) {η : ℝ → P.Element} {η' : ℝ → P'.Element} (hη : ContDiff ℝ ∞ η)
  (hη' : ContDiff ℝ ∞ η') {G : ℝ → Form M → Form M}
  (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B +
    matForm (cofactorField e' e) (P'.gradient (η' t) (matForm (e.transition e') B)))

include hF hs₀ hη hη' hG in
/-- **The field is that of a flow equation.** -/
theorem isFlowField_componentsField : IsFlowField e (componentsField e F G) :=
  isFlowField_of_locally fun m =>
    let ⟨H, hH⟩ := exists_local_homotopy hF hs₀ hη hη' hG m
    ⟨continuationField H, 1 / 2 - m, 1 / 4, by norm_num, isFlowField_continuationField H,
      fun t ht B hB => by rw [hH t ht B hB]; ring_nf⟩

variable [ConnectedSpace M]

include hF hs₀ hη hη' hG in
/-- **Limits with bounded velocity next to a time continue across it.** -/
theorem exists_components_continuation_of_velocity_le {A : ℕ → ℝ → Form M} {a m b E : ℝ}
    (ha : a < m) (hb : m < b) (hA : ∀ n, IsSmoothPath (A n))
    (hE : ∀ n, ∫ t in Icc a b, l2Inner e (formVelocity (A n) t) (formVelocity (A n) t) ≤ E)
    {g h : ℕ → M → ℍ[ℝ]} (hg : ∀ n, g n ∈ gaugeGroup M) (hh : ∀ n, h n ∈ gaugeGroup M)
    {wl wr : ℝ → Form M} (hwl : IsFieldSolutionOn (componentsField e F G) wl (Ioo a m))
    (hwr : IsFieldSolutionOn (componentsField e F G) wr (Ioo m b))
    (hl : ConvergesInGauge e A g wl (Ioo a m)) (hr : ConvergesInGauge e A h wr (Ioo m b))
    {d V : ℝ} (hd : 0 < d)
    (hVl : ∀ t ∈ Ioo (m - d) m, ∀ i x, ‖componentsField e F G t (wl t) i x‖ ≤ V)
    (hVr : ∀ t ∈ Ioo m (m + d), ∀ i x, ‖componentsField e F G t (wr t) i x‖ ≤ V) :
    ∃ u ∈ gaugeGroup M, ∃ B, IsFieldSolutionOn (componentsField e F G) B (Ioo a b) ∧
      (∀ t ∈ Ioo a m, B t = wl t) ∧ ∀ t ∈ Ioo m b, gaugeTransform e u (B t) = wr t := by
  have hX := isFlowField_componentsField hF hs₀ hη hη' hG
  obtain ⟨H, hH⟩ := exists_local_homotopy hF hs₀ hη hη' hG m
  set X := componentsField e F G
  set τ := 1 / 2 - m with hτ
  have hXY : ∀ t, |t - m| ≤ 1 / 4 → ∀ B, IsConnection B →
      X t B = continuationField H (t + τ) B := fun t ht B hB => by
    rw [hH t ht B hB, hτ]
    ring_nf
  set a' := max a (m - 1 / 4)
  set b' := min b (m + 1 / 4)
  have ha' : a' < m := max_lt ha (by linarith)
  have hb' : m < b' := lt_min hb (by linarith)
  have haa : a ≤ a' := le_max_left _ _
  have hbb : b' ≤ b := min_le_left _ _
  have hnear : ∀ t, a' ≤ t → t ≤ b' → |t - m| ≤ 1 / 4 := fun t h1 h2 => abs_le.2
    ⟨by linarith [le_max_right a (m - 1 / 4)], by linarith [min_le_right b (m + 1 / 4)]⟩
  have hYX : ∀ s, a' + τ ≤ s → s ≤ b' + τ → ∀ B, IsConnection B →
      X (s + -τ) B = continuationField H s B := fun s h1 h2 B hB => by
    simpa using hXY (s + -τ) (hnear _ (by linarith) (by linarith)) B hB
  obtain ⟨u, hu, B, hB, hBl, hBr⟩ := exists_homotopy_continuation_of_velocity_le H
    (A := fun n s => A n (s + -τ)) (a := a' + τ) (m := m + τ) (b := b' + τ) (E := E)
    (by linarith) (by linarith) (fun n => isSmoothPath_comp_add (hA n) _)
    (fun n => by
      have hf : Continuous fun t => l2Inner e (formVelocity (A n) t) (formVelocity (A n) t) :=
        continuous_l2Inner_family (fun i => (isSmoothPath_formVelocity (hA n) i).continuous)
          fun i => (isSmoothPath_formVelocity (hA n) i).continuous
      refine le_trans (le_of_eq ?_) ((setIntegral_mono_set hf.continuousOn.integrableOn_Icc
        (ae_of_all _ fun t => l2Inner_self_nonneg _)
        (Icc_subset_Icc haa hbb).eventuallyLE).trans (hE n))
      simp only [show formVelocity (fun s => A n (s + -τ)) = fun s => formVelocity (A n) (s + -τ)
        from iterate_formVelocity_comp_add (A n) (-τ) 1]
      rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_add_right
          fun t => l2Inner e (formVelocity (A n) t) (formVelocity (A n) t)]
      simp)
    hg hh
    (hwl.comp_add_time (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) fun s hs =>
      hYX s hs.1.le (by linarith [hs.2]) _
        (hwl.isConnection _ ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    (hwr.comp_add_time (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) fun s hs =>
      hYX s (by linarith [hs.1]) hs.2.le _
        (hwr.isConnection _ ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    (hl.comp_add_time fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (hr.comp_add_time fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    ⟨min d (m - a'), lt_min hd (by linarith), V, fun s hs i x => by
      have h1 := min_le_left d (m - a')
      have h2 := min_le_right d (m - a')
      rw [← hYX s (by linarith [hs.1]) (by linarith [hs.2]) _
        (hwl.isConnection _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
      exact hVl _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ i x⟩
    ⟨min d (b' - m), lt_min hd (by linarith), V, fun s hs i x => by
      have h1 := min_le_left d (b' - m)
      have h2 := min_le_right d (b' - m)
      rw [← hYX s (by linarith [hs.1]) (by linarith [hs.2]) _
        (hwr.isConnection _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
      exact hVr _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ i x⟩
  -- the three pieces
  have hB' : IsFieldSolutionOn X (fun t => B (t + τ)) (Ioo a' b') :=
    hB.comp_add_time (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) fun t ht =>
      (hXY t (hnear t ht.1.le ht.2.le) _
        (hB.isConnection _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)).symm
  have hu' := star_mem_gaugeGroup hu
  have hBl' : ∀ t ∈ Ioo a' m, B (t + τ) = wl t := fun t ht => by
    simpa using hBl (t + τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hBr' : ∀ t ∈ Ioo m b', B (t + τ) = gaugeTransform e (fun x => star (u x)) (wr t) :=
    fun t ht => by
      have h := hBr (t + τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp only [add_neg_cancel_right] at h
      rw [← h, gaugeTransform_star_gaugeTransform hu]
  set W : ℝ → Form M := fun t => if t ≤ a' then wl t else
    if t < b' then B (t + τ) else gaugeTransform e (fun x => star (u x)) (wr t) with hW
  have hWl : ∀ t ∈ Ioo a m, W t = wl t := fun t ht => by
    by_cases h : t ≤ a'
    · exact if_pos h
    · simp only [W, if_neg h, if_pos (ht.2.trans hb')]
      exact hBl' t ⟨not_le.1 h, ht.2⟩
  have hWr : ∀ t ∈ Ioo m b, W t = gaugeTransform e (fun x => star (u x)) (wr t) := fun t ht => by
    simp only [W, if_neg (not_le.2 (ha'.trans ht.1))]
    by_cases h : t < b'
    · rw [if_pos h, hBr' t ⟨ht.1, h⟩]
    · rw [if_neg h]
  refine ⟨u, hu, W, isSolutionOn_of_locally fun t ht => ?_, hWl, fun t ht => ?_⟩
  · rcases lt_trichotomy t m with hlt | rfl | hgt
    · exact ⟨Ioo a m, wl, isOpen_Ioo, ⟨ht.1, hlt⟩, hwl, hWl⟩
    · exact ⟨Ioo a' b', _, isOpen_Ioo, ⟨ha', hb'⟩, hB', fun s hs => by
        simp only [W, if_neg (not_le.2 hs.1), if_pos hs.2]⟩
    · exact ⟨Ioo m b, _, isOpen_Ioo, ⟨hgt, ht.2⟩, hwr.gauge hX isOpen_Ioo hu', hWr⟩
  · rw [hWr t ht]
    simpa using gaugeTransform_star_gaugeTransform (e := e) hu' (wr t)

/-- **Limits of solutions of bounded energy along converging paths continue across a bad time.**
The frames and the perturbations of the sequence have common bounds, and they converge at every
time, the frames with their derivative in time. -/
theorem hasContinuationsAlong_componentsField {Fs : ℕ → ℝ → OrientedFrame o} {C₀ N : ℝ}
    (hC₀ : 0 ≤ C₀) (hFb : IsFramePathBounded e F C₀) (hFs : ∀ n, IsFramePathBounded e (Fs n) C₀)
    (hT : ∀ t x i j, Tendsto (fun n => pathMatrix e (Fs n) t x i j) atTop
      (𝓝 (pathMatrix e F t x i j)))
    (hT' : ∀ t x i j, Tendsto (fun n => matrixVelocity (pathMatrix e (Fs n)) t x i j) atTop
      (𝓝 (matrixVelocity (pathMatrix e F) t x i j)))
    (hs₀ : F s₀ = e) (hη : ContDiff ℝ ∞ η) (hη' : ContDiff ℝ ∞ η')
    (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B +
      matForm (cofactorField e' e) (P'.gradient (η' t) (matForm (e.transition e') B)))
    {ηs : ℕ → ℝ → P.Element} {ηs' : ℕ → ℝ → P'.Element} {Gs : ℕ → ℝ → Form M → Form M}
    (hGs : ∀ n t B, IsConnection B → Gs n t B = P.gradient (ηs n t) B +
      matForm (cofactorField e' e) (P'.gradient (ηs' n t) (matForm (e.transition e') B)))
    (hN : ∀ n t, ‖ηs n t‖ + ‖ηs' n t‖ ≤ N)
    (hL : ∀ n s t, ‖ηs n s - ηs n t‖ + ‖ηs' n s - ηs' n t‖ ≤ N * |s - t|)
    (hlim : ∀ t, Tendsto (fun n => ηs n t) atTop (𝓝 (η t)))
    (hlim' : ∀ t, Tendsto (fun n => ηs' n t) atTop (𝓝 (η' t))) :
    HasContinuationsAlong e (fun n => componentsField e (Fs n) (Gs n))
      (componentsField e F G) := by
  intro A hA hA' a m b E ha hb hflow hE hV g h hg hh wl wr hwl hwr hl hr
  have hσ := isElementPath_sumElement hG
    (fun t => le_of_tendsto' ((hlim t).norm.add (hlim' t).norm) fun n => hN n t)
    fun s t => le_of_tendsto' (((hlim s).sub (hlim t)).norm.add ((hlim' s).sub (hlim' t)).norm)
      fun n => hL n s t
  have hσm : Tendsto (fun n => sumElement (ηs n m) (movedElement e (ηs' n m))) atTop
      (𝓝 (sumElement (η m) (movedElement e (η' m)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sumElement_sub, norm_sumElement]
    have h := (((hlim m).sub_const (η m)).norm).add (((hlim' m).sub_const (η' m)).norm)
    simp only [sub_self, norm_zero, add_zero] at h
    exact h
  obtain ⟨d, hd, V, hVl, hVr⟩ := exists_path_crossing_bound _ hC₀ hFb hFs hT hT' hσ
    (fun n => isElementPath_sumElement (hGs n) (hN n) (hL n)) hA hA' ha hb hσm hflow hE hV hg hh
    hwl hwr hl hr
  exact exists_components_continuation_of_velocity_le hFb.toIsSmoothFramePath hs₀ hη hη' hG ha hb
    hA hE hg hh hwl hwr hl hr hd hVl hVr

include hs₀ hη hη' hG in
/-- **Solutions of bounded energy continue across a bad time**, for one path with bounds. -/
theorem hasFieldContinuations_componentsField {C₀ N : ℝ} (hC₀ : 0 ≤ C₀)
    (hFb : IsFramePathBounded e F C₀) (hN : ∀ t, ‖η t‖ + ‖η' t‖ ≤ N)
    (hL : ∀ s t, ‖η s - η t‖ + ‖η' s - η' t‖ ≤ N * |s - t|) :
    HasFieldContinuations e (componentsField e F G) :=
  hasContinuationsAlong_componentsField hC₀ hFb (fun _ => hFb)
    (fun _ _ _ _ => tendsto_const_nhds) (fun _ _ _ _ => tendsto_const_nhds) hs₀ hη hη' hG
    (fun _ => hG) (fun _ => hN) (fun _ => hL) (fun _ => tendsto_const_nhds)
    fun _ => tendsto_const_nhds

/-- **Continuations along parameters of a smooth family of paths of frames** which start at the
first frame and are constant near both ends, with converging bounded gradients. -/
theorem hasContinuationsAlong_frameFamily {F : ℝ → ℝ → OrientedFrame o}
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    {J : Set ℝ} (hJ : IsCompact J) {c d : ℝ} {e₁ : OrientedFrame o}
    (h₀ : ∀ s ∈ J, ∀ t < c, F s t = e) (h₁ : ∀ s ∈ J, ∀ t, d < t → F s t = e₁)
    {r : ℕ → ℝ} (hr : ∀ n, r n ∈ J) {r₀ : ℝ} (hr₀ : Tendsto r atTop (𝓝 r₀))
    (hη : ContDiff ℝ ∞ η) (hη' : ContDiff ℝ ∞ η')
    (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B +
      matForm (cofactorField e' e) (P'.gradient (η' t) (matForm (e.transition e') B)))
    {ηs : ℕ → ℝ → P.Element} {ηs' : ℕ → ℝ → P'.Element} {Gs : ℕ → ℝ → Form M → Form M} {N : ℝ}
    (hGs : ∀ n t B, IsConnection B → Gs n t B = P.gradient (ηs n t) B +
      matForm (cofactorField e' e) (P'.gradient (ηs' n t) (matForm (e.transition e') B)))
    (hN : ∀ n t, ‖ηs n t‖ + ‖ηs' n t‖ ≤ N)
    (hL : ∀ n s t, ‖ηs n s - ηs n t‖ + ‖ηs' n s - ηs' n t‖ ≤ N * |s - t|)
    (hlim : ∀ t, Tendsto (fun n => ηs n t) atTop (𝓝 (η t)))
    (hlim' : ∀ t, Tendsto (fun n => ηs' n t) atTop (𝓝 (η' t))) :
    HasContinuationsAlong e (fun n => componentsField e (F (r n)) (Gs n))
      (componentsField e (F r₀) G) := by
  have hr₀J : r₀ ∈ J := hJ.isClosed.mem_of_tendsto hr₀ (Eventually.of_forall hr)
  obtain ⟨C₀, hC₀, hb⟩ := exists_isFramePathBounded_family hF hJ h₀ h₁
  have hpoint : ∀ t (x : M), Tendsto (fun n => (((r n, t), x) : (ℝ × ℝ) × M)) atTop
      (𝓝 ((r₀, t), x)) := fun t x =>
    (hr₀.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
  refine hasContinuationsAlong_componentsField hC₀ (hb r₀ hr₀J) (fun n => hb (r n) (hr n))
    (fun t x i j => ?_) (fun t x i j => ?_) (h₀ r₀ hr₀J (c - 1) (by linarith)) hη hη' hG hGs hN hL
    hlim hlim'
  · simpa only [Function.comp_def] using
      Tendsto.comp (((hF i j).continuous).tendsto ((r₀, t), x)) (hpoint t x)
  · simpa only [Function.comp_def, matrixVelocity, Matrix.of_apply] using
      Tendsto.comp ((contMDiff_deriv_parameterFamily
        (F := fun s t x => e.transition (F s t) x i j) (hF i j)).continuous.tendsto ((r₀, t), x))
        (hpoint t x)

end FarTopology.InstantonClosed

end
