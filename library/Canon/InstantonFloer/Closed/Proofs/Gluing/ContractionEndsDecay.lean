/-
Sequences in the moduli spaces of a contraction decay about at most two centres along subsequences.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingSections
import Canon.InstantonFloer.Closed.Proofs.Generic.ContractionJets
import Canon.InstantonFloer.Closed.Proofs.Gluing.FrameLimits
import Canon.InstantonFloer.Closed.Proofs.Trajectory.FieldPathContinuations
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionModuli
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionTwoCentre
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GoodPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.WindowBubbleLimit

/-!
# Decay in the moduli spaces of a contraction

Let moving trajectories have index at least one and solutions along a contraction at least minus
one.  Solutions of index at most zero have bounded drop, so subsequences have limits in the window
and in the two ends.  A bubble would cost eight, so the velocity is bounded and with it all
derivatives in some gauge.  So only one time besides the window can carry a trajectory, and along
a subsequence the solutions decay about at most two centres.

## Main results

* `FarTopology.InstantonClosed.exists_subseq_middleLimit_contraction`: limits in the window.
* `FarTopology.InstantonClosed.hasUniformJetBounds_contraction`: bounds of all derivatives.
* `FarTopology.InstantonClosed.hasBubbleLimits_contraction`: limits in the two ends.
* `FarTopology.InstantonClosed.exists_bound_velocity_contraction`: no bubbles.
* `FarTopology.InstantonClosed.exists_subseq_decay_exceptional`: the decay of exceptional
  solutions.
* `FarTopology.InstantonClosed.exists_subseq_decay_parametrisedModuli`: the decay along the points
  of a moduli space.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') (K : Homotopy P' π' P π) {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  {F : ℝ → ℝ → OrientedFrame o} {ρ : ℝ × ℝ → P.Element}
  (hFs : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
  (hT : 1 ≤ T) (hFT : ∀ r t, T + 1 ≤ |t| → F r t = e) (hρ : ContDiff ℝ ∞ ρ)
  (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i) (hout : ∀ r t, T + 1 ≤ |t| → ρ (r, t) = 0)

include hT hρ hc hout

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The two perturbations of a contraction, with common bounds over compact parameters. -/
theorem exists_contraction_elements_bound {J : Set ℝ} (hJ : IsCompact J) :
    ∃ (Φ : ℝ × ℝ → P.Element) (Φ' : ℝ × ℝ → P'.Element) (N : ℝ),
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ' ∧
      (∀ r t A, IsConnection A → contractionGradient H K T c r t A = P.gradient (Φ (r, t)) A +
        matForm (cofactorField e' e) (P'.gradient (Φ' (r, t)) (matForm (e.transition e') A))) ∧
      ∀ r ∈ J, (∀ t, ‖Φ (r, t)‖ + ‖Φ' (r, t)‖ ≤ N) ∧
        ∀ s t, ‖Φ (r, s) - Φ (r, t)‖ + ‖Φ' (r, s) - Φ' (r, t)‖ ≤ N * |s - t| := by
  obtain ⟨Φ, Φ', hΦ, hΦ', heq, hfar₂, -⟩ := exists_twoGradient_contraction H K hT hρ hc hout
  have hfar := fun r t h => (hfar₂ r t h).1
  have hfar' := fun r t h => (hfar₂ r t h).2
  obtain ⟨C₀, hC₀⟩ := exists_bound_iteratedDeriv_slice hΦ hJ hfar 0
  obtain ⟨C₁, hC₁⟩ := exists_bound_iteratedDeriv_slice hΦ hJ hfar 1
  obtain ⟨D₀, hD₀⟩ := exists_bound_iteratedDeriv_slice hΦ' hJ hfar' 0
  obtain ⟨D₁, hD₁⟩ := exists_bound_iteratedDeriv_slice hΦ' hJ hfar' 1
  simp only [iteratedDeriv_zero] at hC₀ hD₀
  simp only [iteratedDeriv_one] at hC₁ hD₁
  refine ⟨Φ, Φ', |C₀| + |D₀| + (|C₁| + |D₁|), hΦ, hΦ', heq, fun r hr =>
    ⟨fun t => le_add_of_le_of_nonneg
      (add_le_add ((hC₀ r hr t).trans (le_abs_self _)) ((hD₀ r hr t).trans (le_abs_self _)))
      (by positivity), fun s t => ?_⟩⟩
  have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t => Φ (r, t)) (C := |C₁|)
    (fun x _ => ((hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) x)
    (fun x _ => (hC₁ r hr x).trans (le_abs_self _)) convex_univ (mem_univ t) (mem_univ s)
  have h2 := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t => Φ' (r, t)) (C := |D₁|)
    (fun x _ => ((hΦ'.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) x)
    (fun x _ => (hD₁ r hr x).trans (le_abs_self _)) convex_univ (mem_univ t) (mem_univ s)
  rw [Real.norm_eq_abs] at h1 h2
  nlinarith [mul_nonneg (add_nonneg (abs_nonneg C₀) (abs_nonneg D₀)) (abs_nonneg (s - t))]

omit [ConnectedSpace M] in
/-- The gradients of a contraction are bounded and Lipschitz, uniformly over compact parameters. -/
theorem exists_isBoundedGradient_contraction {J : Set ℝ} (hJ : IsCompact J) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r ∈ J, IsBoundedGradient e (contractionGradient H K T c r) L := by
  obtain ⟨Φ, Φ', N, -, -, heq, hN⟩ := exists_contraction_elements_bound H K hT hρ hc hout hJ
  obtain ⟨L, hL, hb⟩ := IsElementPath.exists_isBoundedGradient
    (sumFamily P (movedFamily e P')) N
  exact ⟨L, hL, fun r hr =>
    hb _ _ (isElementPath_sumElement (heq r) (hN r hr).1 (hN r hr).2)⟩

omit [T2Space M] [ConnectedSpace M] in
/-- The gradients of a contraction are a family over an interval of parameters. -/
theorem isGradientFamily_contraction_Icc :
    IsGradientFamily P π (T + 1)
      fun x : Icc (0 : ℝ) 1 => contractionGradient H K T c (x : ℝ) := by
  obtain ⟨C, hC⟩ := exists_bound_iteratedDeriv_slice hρ (isCompact_Icc (a := 0) (b := 1))
    (c := 0) (fun r t ht => hout r t ht.le) 0
  simp only [iteratedDeriv_zero] at hC
  exact isGradientFamily_contraction (X := Icc (0 : ℝ) 1) H K (by linarith) Subtype.val
    continuous_subtype_val (fun _ => c) (fun x t => ρ (x, t)) (fun x t => funext (hc x t))
    (fun t => hρ.continuous.comp (continuous_subtype_val.prodMk continuous_const))
    (fun x t ht => funext fun i => by rw [hc, hout _ t ht]; rfl)
    fun x => ⟨C, fun t => hC x x.2 t⟩

include hFs hFT

/-- **Bounds of all derivatives along a contraction**, uniform in the parameters. -/
theorem hasUniformJetBounds_contraction {r : ℕ → ℝ} (hr : ∀ n, r n ∈ Icc (0 : ℝ) 1) :
    HasUniformJetBounds e
      fun n => componentsField e (F (r n)) (contractionGradient H K T c (r n)) := by
  obtain ⟨Φ, Φ', hΦ, hΦ', heq, hfar₂, -⟩ := exists_twoGradient_contraction H K hT hρ hc hout
  have hfar := fun r t h => (hfar₂ r t h).1
  have hfar' := fun r t h => (hfar₂ r t h).2
  choose C hC using exists_bound_iteratedDeriv_slice hΦ (isCompact_Icc (a := 0) (b := 1)) hfar
  choose C' hC' using exists_bound_iteratedDeriv_slice hΦ' (isCompact_Icc (a := 0) (b := 1)) hfar'
  exact hasUniformJetBounds_componentsField hFs (isCompact_Icc (a := 0) (b := 1))
    (R := T + 1) (by linarith)
    (fun s _ => Cylinder.frame_eq_clamp_of_rest (by linarith)
      (fun t ht => (hFT s t (le_abs.2 (Or.inr (by linarith)))).trans
        (hFT s _ (le_abs.2 (Or.inr (by linarith)))).symm)
      fun t ht => (hFT s t (le_abs.2 (Or.inl ht))).trans (hFT s _ (le_abs_self _)).symm)
    P P' (fun k => max (C k) (C' k)) hr fun n => ⟨fun t => Φ (r n, t), fun t => Φ' (r n, t),
      hΦ.comp (contDiff_const.prodMk contDiff_id), hΦ'.comp (contDiff_const.prodMk contDiff_id),
      fun k t => ⟨(hC k _ (hr n) t).trans (le_max_left _ _),
        (hC' k _ (hr n) t).trans (le_max_right _ _)⟩, heq (r n)⟩

omit [ConnectedSpace M] in
/-- **Limits with bubbles in the two ends** of solutions along a contraction of bounded drop. -/
theorem hasBubbleLimits_contraction
    (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
    [ConnectedSpace M] {r : ℕ → ℝ} (hr : ∀ n, r n ∈ Icc (0 : ℝ) 1) {α β : ℕ → Form M}
    {A : ℕ → ℝ → Form M}
    (hA : ∀ n, IsPathSolution e (F (r n)) (contractionGradient H K T c (r n)) (α n) (β n) (A n))
    (hα : ∀ n, IsConnection (α n)) (hβ : ∀ n, IsConnection (β n)) {E : ℝ}
    (hE : ∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P π (β n) ≤ E) :
    HasBubbleLimits P π A (fun n => (hA n).1) (fun _ => Iic (-(T + 1))) ∧
      HasBubbleLimits P π A (fun n => (hA n).1) fun _ => Ici (T + 1) := by
  obtain ⟨L, -, hL⟩ := exists_isBoundedGradient_contraction H K hT hρ hc hout
    (isCompact_Icc (a := 0) (b := 1))
  obtain ⟨C₀, hC₀, hb⟩ := exists_isFramePathBounded_family hFs (isCompact_Icc (a := 0) (b := 1))
    (c := -(T + 1)) (d := T + 1) (e₀ := e) (e₁ := e)
    (fun s _ t ht => hFT s t (le_abs.2 (Or.inr (by linarith))))
    (fun s _ t ht => hFT s t (le_abs.2 (Or.inl ht.le)))
  obtain ⟨C, hC⟩ := exists_rise_le_of_descent (π := π) (Φ := fun n => F (r n))
    (fun n => isSmoothFramePath_member (e := e) hFs (r n)) (fun n => hFT (r n)) (by linarith)
    (G := fun n => contractionGradient H K T c (r n))
    (isDescentFamily_componentsField hC₀ (fun n => hb _ (hr n)) fun n => (hL _ (hr n)).bound)
  exact hasBubbleLimits_of_rise hgap
    (fun n => isEndedSolution_of_isPathSolution H K (by linarith) hFT
      (fun r t ht => funext fun i => by rw [hc, hout r t ht]; rfl) (hA n))
    hα hβ hE fun n => hC n _ _ _ (hA n)

/-- **Limits in the window** of solutions along a contraction of bounded drop, at a limit of their
parameters; where less than one is lost the velocity in fixed components is bounded on every
window. -/
theorem exists_subseq_middleLimit_contraction
    (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
    {r : ℕ → ℝ} (hr : ∀ n, r n ∈ Icc (0 : ℝ) 1) {α β : ℕ → Form M} {A : ℕ → ℝ → Form M}
    (hA : ∀ n, IsPathSolution e (F (r n)) (contractionGradient H K T c (r n)) (α n) (β n) (A n))
    (hα : ∀ n, IsConnection (α n)) (hβ : ∀ n, IsConnection (β n)) {E : ℝ}
    (hE : ∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P π (β n) ≤ E)
    (φ : ℕ → ℕ) :
    ∃ (χ : ℕ → ℕ) (r₀ : ℝ) (p q : Form M) (w : ℝ → Form M)
      (hw : IsPathSolution e (F r₀) (contractionGradient H K T c r₀) p q w) (R L : ℝ),
      StrictMono χ ∧ r₀ ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ L ∧ p ∈ criticalSet P π ∧ q ∈ criticalSet P π ∧
      IsOuterLimit P π P π (fun k => A (φ (χ k))) (fun _ => (hA _).1) w hw.1 R L ∧
      (L < 1 → ∀ S : ℝ, ∃ V, ∀ᶠ k in atTop, ∀ t ∈ Icc (-S) S, ∀ i x,
        ‖formVelocity (fixedComponents e (F (r (φ (χ k)))) (A (φ (χ k)))) t i x‖ ≤ V) := by
  obtain ⟨r₀, hr₀, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq fun n => hr (φ n)
  obtain ⟨Φ, Φ', N, hΦ, hΦ', heq, hN⟩ :=
    exists_contraction_elements_bound H K hT hρ hc hout (isCompact_Icc (a := 0) (b := 1))
  obtain ⟨L, hL, hGb⟩ := exists_isBoundedGradient_contraction H K hT hρ hc hout
    (isCompact_Icc (a := 0) (b := 1))
  have hG := isGradientFamily_contraction_Icc H K hT hρ hc hout
  have hηs : ContDiff ℝ ∞ (fun t => Φ (r₀, t)) := hΦ.comp (contDiff_const.prodMk contDiff_id)
  have hηs' : ContDiff ℝ ∞ (fun t => Φ' (r₀, t)) := hΦ'.comp (contDiff_const.prodMk contDiff_id)
  have hs₀ : F r₀ (T + 1) = e := hFT r₀ _ (le_abs_self _)
  obtain ⟨χ, p, q, w, hw, R, L', hχ, hL', hp, hq, hl, hwin⟩ :=
    exists_windowLimit hFs hlim (fun x : Icc (0 : ℝ) 1 => hGb x x.2) (R := T + 1) (by linarith)
      hFT (fun x t ht => hG.outside x t ht) hG (hasJetBounds P π) hgap
      (q := fun n => (⟨r (φ (ψ n)), hr _⟩ : Icc (0 : ℝ) 1)) (x₀ := ⟨r₀, hr₀⟩)
      (tendsto_subtype_rng.2 hlim)
      (isFlowField_componentsField (isSmoothFramePath_member (e := e) hFs r₀) hs₀ hηs hηs'
        (heq r₀)) hL
      (hasUniformJetBounds_contraction H K hFs hT hFT hρ hc hout fun n => hr _)
      (fun θ hθ => hasContinuationsAlong_frameFamily hFs (isCompact_Icc (a := 0) (b := 1))
        (c := -(T + 1)) (d := T + 1) (e₁ := e)
        (fun s _ t ht => hFT s t (le_abs.2 (Or.inr (by linarith))))
        (fun s _ t ht => hFT s t (le_abs.2 (Or.inl ht.le)))
        (r := fun n => r (φ (ψ (θ n)))) (fun n => hr _) (hlim.comp hθ.tendsto_atTop) hηs hηs'
        (heq r₀) (ηs := fun n t => Φ (r (φ (ψ (θ n))), t))
        (ηs' := fun n t => Φ' (r (φ (ψ (θ n))), t)) (fun n => heq _)
        (fun n => (hN _ (hr _)).1) (fun n => (hN _ (hr _)).2)
        (fun t => (hΦ.continuous.tendsto _).comp
          ((hlim.comp hθ.tendsto_atTop).prodMk_nhds tendsto_const_nhds))
        fun t => (hΦ'.continuous.tendsto _).comp
          ((hlim.comp hθ.tendsto_atTop).prodMk_nhds tendsto_const_nhds))
      (A := fun n => A (φ (ψ n))) (fun n => hA _) (fun n => hα _) (fun n => hβ _) fun n => hE _
  exact ⟨ψ ∘ χ, r₀, p, q, w, hw, R, L', hψ.comp hχ, hr₀, hL', hp, hq, hl, hwin⟩

variable {f : Form M → ℝ}
  (hπ : IsAdmissible P π)
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
    perturbedChernSimons P π q < perturbedChernSimons P π p →
      1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  (hleast : ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
    IsPathSolution e (F r) (contractionGradient H K T c r) p q w →
      -1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  {a b : Form M} (ha : a ∈ criticalSet P π) (hb : b ∈ criticalSet P π) {r : ℕ → ℝ}
  (hr : ∀ n, r n ∈ Icc (0 : ℝ) 1) {g : ℕ → M → ℍ[ℝ]} (hg : ∀ n, g n ∈ gaugeGroup M)
  {A : ℕ → ℝ → Form M}
  (hA : ∀ n, IsPathSolution e (F (r n)) (contractionGradient H K T c (r n)) a
    (gaugeTransform e (g n) b) (A n))
  (hindex : ∀ n, f a - f b + 8 * (perturbedChernSimons P π a -
    perturbedChernSimons P π (gaugeTransform e (g n) b)) ≤ 0)

include hπ hinv hone hleast ha hb hr hg hA hindex

/-- **No bubbles along a contraction at index at most zero**: the velocity in fixed components is
eventually bounded. -/
theorem exists_bound_velocity_contraction :
    ∃ V : ℝ, ∀ᶠ n in atTop, ∀ t i x,
      ‖formVelocity (fixedComponents e (F (r n)) (A n)) t i x‖ ≤ V := by
  have := finite_criticalClass P π hπ
  have hgap := exists_gap_of_isGeneric P π hπ.2
  have hbn : ∀ n, IsConnection (gaugeTransform e (g n) b) := fun n =>
    isConnection_gaugeTransform e (hg n) hb.1
  have hE : ∀ n, perturbedChernSimons P π a -
      perturbedChernSimons P π (gaugeTransform e (g n) b) ≤ (f b - f a) / 8 := fun n => by
    linarith [hindex n]
  have hcT : ∀ r t, T + 1 ≤ |t| → c r t = 0 := fun r t ht => funext fun i => by
    rw [hc, hout r t ht]; rfl
  have hG := isGradientFamily_contraction_Icc H K hT hρ hc hout
  obtain ⟨hbefore, hafter⟩ :=
    hasBubbleLimits_contraction H K hFs hT hFT hρ hc hout hgap hr hA (fun _ => ha.1) hbn hE
  have hv : ∀ n t, T + 1 < |t| → formVelocity (fixedComponents e (F (r n)) (A n)) t =
      vectorField P π (A n t) := fun n t ht => by
    obtain ⟨-, h1, h2⟩ := pathSolution_outside (isSmoothFramePath_member (e := e) hFs (r n))
      (hFT (r n)) (hG.outside ⟨r n, hr n⟩) (hA n).2.1 (hA n).1
      (fun s => funext fun i => funext fun x => (hA n).2.2.1 s i x) ht.le
    exact h1.trans h2
  refine exists_bound_velocity_of_outerLimits (f := f) (f' := f) hinv hinv
    (fun p hp q hq w h hlt => zero_le_one.trans (hone p hp q hq w h hlt))
    (fun p hp q hq w h hlt => zero_le_one.trans (hone p hp q hq w h hlt))
    (fun n => isEndedSolution_of_isPathSolution H K (by linarith) hFT hcT (hA n)) hbefore hafter
    (fun _ => ha.1) hbn ha hb (fun _ => rfl) (fun n => GaugeSpace.point_gaugeTransform hb.1 (hg n))
    hindex (m := -1) (by norm_num)
    (fun n => formVelocity (fixedComponents e (F (r n)) (A n)))
    (fun n t ht => hv n t (lt_abs.2 (Or.inr (by linarith))))
    (fun n t ht => hv n t (lt_abs.2 (Or.inl ht))) fun φ hφ => ?_
  obtain ⟨χ, r₀, p, q, w, hw, R, L, hχ, hr₀, hL, hp, hq, hl, hwin⟩ :=
    exists_subseq_middleLimit_contraction H K hFs hT hFT hρ hc hout hgap hr hA
      (fun _ => ha.1) hbn hE φ
  exact ⟨χ, p, q, w, isEndedSolution_of_isPathSolution H K (by linarith) hFT hcT hw, R, L, hχ,
    hL, hp, hq, hleast r₀ hr₀ p hp q hq w hw, hl, hwin⟩

/-- **All derivatives are bounded near each time** in some gauge, in the end, along a contraction
at index at most zero. -/
theorem exists_windows_contraction :
    ∃ (N : ℕ) (B : ℕ → List (Fin 3) → ℝ), ∀ n t, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1),
      ∀ k u i x, ‖e.iteratedDeriv u (formVelocity^[k] (fun q => gaugeTransform e h
        (fixedComponents e (F (r (N + n))) (A (N + n)) q)) s i) x‖ ≤ B k u := by
  obtain ⟨V, hV⟩ := exists_bound_velocity_contraction H K hFs hT hFT hρ hc hout hπ hinv hone
    hleast ha hb hr hg hA hindex
  obtain ⟨N, hN⟩ := eventually_atTop.1 hV
  obtain ⟨B, hB⟩ := hasUniformJetBounds_contraction H K hFs hT hFT hρ hc hout
    (r := fun n => r (N + n)) (fun n => hr _) V 3 1 one_pos
  refine ⟨N, B, fun n t => ?_⟩
  have hF := isSmoothFramePath_member (e := e) hFs (r (N + n))
  obtain ⟨h, hh, hhB⟩ := hB n (fixedComponents e (F (r (N + n))) (A (N + n)))
    (isSmoothPath_fixedComponents hF (hA _).2.1) (isConnection_fixedComponents (hA _).1)
    (t - 1) (t + 2) (by linarith)
    (fun s _ => (formVelocity_eq_componentsField_iff hF (hA _).2.1 (hA _).1 s).2
      (funext fun i => funext fun x => (hA _).2.2.1 s i x))
    fun s _ => hN (N + n) (Nat.le_add_right N n) s
  exact ⟨h, hh, fun s hs => hhB s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

/-- **Solutions of index at most zero along a contraction decay about at most two centres** along
a subsequence, with all derivatives and uniformly in the parameter. -/
theorem exists_subseq_decay_contraction :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
      (∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
        C j w * Real.exp (-δ * |t|)) ∨
      ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
        ((∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
          C j w * (Real.exp (-δ * |t + S n|) + Real.exp (-δ * |t|))) ∨
        ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
          C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|))) := by
  have := finite_criticalClass P π hπ
  have hgap := exists_gap_of_isGeneric P π hπ.2
  obtain ⟨N, B, hB⟩ := exists_windows_contraction H K hFs hT hFT hρ hc hout hπ hinv hone hleast
    ha hb hr hg hA hindex
  have hbn : ∀ n, IsConnection (gaugeTransform e (g (N + n)) b) := fun n =>
    isConnection_gaugeTransform e (hg _) hb.1
  have hE : ∀ n, perturbedChernSimons P π a -
      perturbedChernSimons P π (gaugeTransform e (g (N + n)) b) ≤ (f b - f a) / 8 := fun n => by
    linarith [hindex (N + n)]
  obtain ⟨hbefore, hafter⟩ := hasBubbleLimits_contraction H K hFs hT hFT hρ hc hout hgap
    (r := fun n => r (N + n)) (fun n => hr _) (A := fun n => A (N + n)) (fun n => hA _)
    (fun _ => ha.1) hbn hE
  obtain ⟨φ, hφ, h⟩ := exists_subseq_decay_of_contraction H K (by linarith) hFT
    (fun r t ht => funext fun i => by rw [hc, hout r t ht]; rfl) hFs hgap hinv hone hleast ha hb
    (r := fun n => r (N + n)) (fun n => hr _) (g := fun n => g (N + n)) (fun n => hg _)
    (A := fun n => A (N + n)) (fun n => hA _) (fun n => hindex _) hbefore hafter
    (fun φ hφ => by
      obtain ⟨χ, r₀, p, q, w, hw, R, L, hχ, hr₀, hL, hp, hq, hl, -⟩ :=
        exists_subseq_middleLimit_contraction H K hFs hT hFT hρ hc hout hgap
          (r := fun n => r (N + n)) (fun n => hr _) (A := fun n => A (N + n)) (fun n => hA _)
          (fun _ => ha.1) hbn hE φ
      exact ⟨χ, r₀, p, q, w, hw, R, L, hχ, hr₀, hL, hp, hq, hl⟩)
    hB
  exact ⟨fun n => N + φ n, fun _ _ h => Nat.add_lt_add_left (hφ h) N, h⟩

omit hπ hinv hone hleast ha hb hr hg hA hindex

include hπ hinv hone hleast in
/-- **Exceptional solutions of value at most minus one decay along subsequences**, about one
centre and uniformly in the parameter. -/
theorem exists_subseq_decay_exceptional {d : OrientationData P π}
    {a z : IrreducibleCriticalClass P π}
    (hindex : ∀ p ∈ exceptionalSolutions H K T c F d a z, ∀ g ∈ gaugeGroup M,
      IsPathSolution e (F p.1) (contractionGradient H K T c p.1) (d.rep a)
        (gaugeTransform e g (d.rep z)) p.2 →
      pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ -1)
    {p : ℕ → ℝ × (ℝ → Form M)} (hp : ∀ n, p n ∈ exceptionalSolutions H K T c F d a z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i x,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] (p (φ n)).2 t i) x‖ ≤
        C j w * Real.exp (-δ * |t|) := by
  have := finite_criticalClass P π hπ
  have hgap := exists_gap_of_isGeneric P π hπ.2
  choose g hg hsol _ using fun n => (hp n).2
  have hr := fun n => Ioo_subset_Icc_self (hp n).1
  have ha := rep_mem_criticalSet d a
  have hz := rep_mem_criticalSet d z
  have hval : ∀ n, f (d.rep a) - f (d.rep z) + 8 * (perturbedChernSimons P π (d.rep a) -
      perturbedChernSimons P π (gaugeTransform e (g n) (d.rep z))) ≤ -1 := fun n => by
    have h := hindex _ (hp n) _ (hg n) (hsol n)
    rwa [pathValue, hinv _ (hg n) _ hz.1] at h
  obtain ⟨N, B, hB⟩ := exists_windows_contraction H K hFs hT hFT hρ hc hout hπ hinv hone hleast
    ha hz (r := fun n => (p n).1) hr hg (A := fun n => (p n).2) hsol
    fun n => (hval n).trans (by norm_num)
  have hzn : ∀ n, IsConnection (gaugeTransform e (g (N + n)) (d.rep z)) := fun n =>
    isConnection_gaugeTransform e (hg _) hz.1
  have hE : ∀ n, perturbedChernSimons P π (d.rep a) -
      perturbedChernSimons P π (gaugeTransform e (g (N + n)) (d.rep z)) ≤
        (f (d.rep z) - f (d.rep a)) / 8 := fun n => by linarith [hval (N + n)]
  obtain ⟨hbefore, hafter⟩ := hasBubbleLimits_contraction H K hFs hT hFT hρ hc hout hgap
    (r := fun n => (p (N + n)).1) (fun n => hr _) (A := fun n => (p (N + n)).2) (fun n => hsol _)
    (fun _ => ha.1) hzn hE
  obtain ⟨C₀, hC₀, hgap₀⟩ := hgap _ ha
  obtain ⟨C₁, hC₁, hgap₁⟩ := hgap _ hz
  obtain ⟨φ, hφ, h⟩ := exists_subseq_decay_exceptionalSolutions H K (by linarith) hFT
    (fun r t ht => funext fun i => by rw [hc, hout r t ht]; rfl) hFs hinv hone hleast
    (fun q hq k hk hsol => hindex q hq k hk hsol) hC₀ hgap₀ hC₁ hgap₁
    (p := fun n => p (N + n)) (fun n => hp _) (fun n => (hsol _).1) hbefore hafter
    (fun φ hφ => by
      obtain ⟨χ, r₀, q, q', w, hw, R, L, hχ, hr₀, hL, hq, hq', hl, -⟩ :=
        exists_subseq_middleLimit_contraction H K hFs hT hFT hρ hc hout hgap
          (r := fun n => (p (N + n)).1) (fun n => hr _) (A := fun n => (p (N + n)).2)
          (fun n => hsol _) (fun _ => ha.1) hzn hE φ
      exact ⟨χ, r₀, q, q', w, hw, R, L, hχ, hr₀, hL, hq, hq', hl⟩)
    hB
  exact ⟨fun n => N + φ n, fun _ _ h => Nat.add_lt_add_left (hφ h) N, h⟩

include hπ hinv hone hleast in
/-- **Points of a moduli space of a contraction decay about at most two centres along
subsequences**, when those points have value at most zero: the decay of `ContractionEnds`. -/
theorem exists_subseq_decay_parametrisedModuli {d : OrientationData P π}
    {a z : IrreducibleCriticalClass P π}
    (hindex : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ g ∈ gaugeGroup M, ∀ A,
      IsPathSolution e (F r) (contractionGradient H K T c r) (d.rep a)
        (gaugeTransform e g (d.rep z)) A →
      (∃ (τ₀ : ℝ) (v : PairPath M), v ∈ sections e ∧ (τ₀ ≠ 0 ∨ v ≠ 0) ∧
        parametrisedLinearization e F (contractionGradient H K T c) r A τ₀ v = 0 ∧
        ∀ τ, ∀ u ∈ sections e,
          parametrisedLinearization e F (contractionGradient H K T c) r A τ u = 0 →
            ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v) →
      pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0)
    (u : ℕ → parametrisedModuli H K T c F d a z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
      (∀ n j w t i x, ‖e.iteratedDeriv w
        (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
          C j w * Real.exp (-δ * |t|)) ∨
      ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
        ((∀ n j w t i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
            C j w * (Real.exp (-δ * |t + S n|) + Real.exp (-δ * |t|))) ∨
        ∀ n j w t i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
            C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|))) := by
  choose hr B g hg hsol hline hB using fun n => (u n).2
  obtain rfl : B = fun n t i x => (u n).1.2 (t, x) i :=
    funext fun n => funext fun t => funext fun i => funext fun x => (hB n t x i).symm
  exact exists_subseq_decay_contraction H K hFs hT hFT hρ hc hout hπ hinv hone hleast
    (rep_mem_criticalSet d a) (rep_mem_criticalSet d z) (r := fun n => (u n).1.1)
    (fun n => Ioo_subset_Icc_self (hr n)) hg (A := fun n t i x => (u n).1.2 (t, x) i)
    hsol (fun n => by
      have h := hindex _ (hr n) (g n) (hg n) _ (hsol n) (hline n)
      rwa [pathValue, hinv _ (hg n) _ (rep_mem_criticalSet d z).1] at h)

end FarTopology.InstantonClosed

end
