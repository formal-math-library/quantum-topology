/-
The forcing of solutions of paths of frames and perturbations.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.Linearise
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.AdjointUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathComponents
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ContinuationDescent
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ForcingPowers
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ForcingWindow
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GradientDerivBound

/-!
# The forcing along paths of frames and perturbations

Along a solution for a bounded path of frames and the gradients of a bounded Lipschitz path of
perturbations, the defect of the linearised equation of the velocity in the moving frame is
bounded by the velocity, a constant and the derivative of the gradient at the velocity, with one
constant of the bounds.  The latter is bounded in every mean power and, if the perturbations at
one time converge along a sequence, has little mass on short intervals of time about it.

## Main definitions

* `FarTopology.InstantonClosed.IsElementPath`: bounded Lipschitz paths of perturbations.

## Main results

* `FarTopology.InstantonClosed.IsElementPath.exists_isBoundedGradient`: their gradients.
* `FarTopology.InstantonClosed.exists_velocityDensity_movingDefect_le`: the bound of the defect.
* `FarTopology.InstantonClosed.exists_integral_gradientDeriv_path_pow_le`: powers.
* `FarTopology.InstantonClosed.exists_gradientDeriv_window_le`: short intervals of time.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

section Family

variable (P : PerturbationFamily e)

omit [T2Space M] in
/-- The derivative of the gradient is additive in the perturbation. -/
theorem gradientDeriv_add_element (π η : P.Element) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) :
    P.gradientDeriv (π + η) A b = P.gradientDeriv π A b + P.gradientDeriv η A b := by
  funext a x
  refine HasDerivAt.deriv ?_
  refine ((hasDerivAt_gradient_zero P π hA hb a x).add
    (hasDerivAt_gradient_zero P η hA hb a x)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
  simp only [Pi.add_apply, gradient_add_element P π η (hA.add (hb.smul s))]

omit [T2Space M] in
/-- Along paths of perturbations and connections the derivative of the gradient at the velocity
is jointly continuous. -/
theorem continuous_gradientDeriv_velocity {σ : ℝ → P.Element} (hσ : Continuous σ)
    {A : ℝ → Form M} (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t)) (a : Fin 3) :
    Continuous fun p : ℝ × M => P.gradientDeriv (σ p.1) (A p.1) (formVelocity A p.1) a p.2 := by
  obtain ⟨J, hJ0, hJ⟩ := exists_norm_gradientDeriv_le P
  have hv := isConnection_formVelocity hA hA'
  refine continuous_iff_continuousAt.2 fun p => Metric.tendsto_nhds.2 fun η hη => ?_
  set N := ‖σ p.1‖ + 1
  have hN : 0 < N := by positivity
  set r := η / 2 / (J * N + 1)
  have hr : 0 < r := by positivity
  have hsup : ∀ᶠ s in 𝓝 p.1, ∀ y ∈ (univ : Set M), ∀ c,
      ‖formVelocity A s c y - formVelocity A p.1 c y‖ < r := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => eventually_all.2
      fun c => ?_
    have hc : Continuous fun q : ℝ × M => ‖formVelocity A q.1 c q.2 - formVelocity A p.1 c q.2‖ :=
      ((isSmoothPath_formVelocity hA c).continuous.sub
        ((hv p.1 c).1.continuous.comp continuous_snd)).norm
    exact (hc.continuousAt (x := (p.1, y))).eventually_lt_const (by simpa using hr)
  have hel : ∀ᶠ s in 𝓝 p.1, ‖σ s‖ < N :=
    hσ.norm.continuousAt.eventually_lt_const (lt_add_one _)
  have h2 := ((continuous_gradientDeriv_path P hσ hA hA' (hv p.1) a).tendsto p).eventually
    (Metric.ball_mem_nhds _ (half_pos hη))
  filter_upwards [(continuous_fst.tendsto p).eventually (hsup.and hel), h2] with q hq hq'
  refine (dist_triangle _ (P.gradientDeriv (σ q.1) (A q.1) (formVelocity A p.1) a q.2) _).trans_lt
    ((add_lt_add_of_le_of_lt ?_ hq').trans_eq (add_halves η))
  have hd : P.gradientDeriv (σ q.1) (A q.1) (formVelocity A q.1) =
      P.gradientDeriv (σ q.1) (A q.1) (formVelocity A q.1 - formVelocity A p.1) +
        P.gradientDeriv (σ q.1) (A q.1) (formVelocity A p.1) := by
    rw [← gradientDeriv_add P _ (hA' _) ((hv _).sub (hv _)) (hv _), sub_add_cancel]
  rw [hd, dist_eq_norm, Pi.add_apply, Pi.add_apply, add_sub_cancel_right]
  refine (hJ _ _ _ r (hA' _) ((hv _).sub (hv _)) hr (fun c y => (hq.1 y trivial c).le) a q.2).trans
    ?_
  have h' : J * P.norm (σ q.1) * r ≤ J * N * r := by
    gcongr
    exact hq.2.le
  refine h'.trans ?_
  rw [show J * N * r = η / 2 * (J * N / (J * N + 1)) by simp only [r]; ring]
  exact mul_le_of_le_one_right (half_pos hη).le
    (div_le_one_of_le₀ (by linarith) (by positivity))

end Family

variable {P : PerturbationFamily e} {σ : ℝ → P.Element} {G : ℝ → Form M → Form M} {N : ℝ}

/-- The gradients `G` are those of the perturbations `σ`, which are bounded by `N` and
`N`-Lipschitz in time. -/
structure IsElementPath (P : PerturbationFamily e) (σ : ℝ → P.Element)
    (G : ℝ → Form M → Form M) (N : ℝ) : Prop where
  /-- The perturbations are bounded. -/
  bound : ∀ t, P.norm (σ t) ≤ N
  /-- They are Lipschitz in time. -/
  lipschitz : ∀ s t, P.norm (σ s - σ t) ≤ N * |s - t|
  /-- The gradients are theirs. -/
  eq : ∀ t B, IsConnection B → G t B = P.gradient (σ t) B

omit [CompactSpace M] [T2Space M] in
/-- The bound is not negative. -/
theorem IsElementPath.nonneg (h : IsElementPath P σ G N) : 0 ≤ N :=
  (tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)).trans (h.bound 0)

omit [CompactSpace M] [T2Space M] in
/-- The path is continuous. -/
theorem IsElementPath.continuous (h : IsElementPath P σ G N) : Continuous σ :=
  (LipschitzWith.of_dist_le_mul (K := ⟨N, h.nonneg⟩) fun s t => by
    rw [dist_eq_norm, Real.dist_eq]
    exact h.lipschitz s t).continuous

variable (P) in
/-- **The gradients are bounded, Lipschitz and orthogonal to the gauge orbits with the
curvature**, by the bound alone. -/
theorem IsElementPath.exists_isBoundedGradient (N : ℝ) : ∃ L : ℝ, 0 ≤ L ∧
    ∀ (σ : ℝ → P.Element) G, IsElementPath P σ G N → IsBoundedGradient e G L := by
  obtain ⟨K, hK⟩ := P.exists_norm_gradient_le
  obtain ⟨J, hJ0, hJ⟩ := exists_norm_gradient_sub_le_sup P
  refine ⟨(|K| + J) * |N|, by positivity, fun σ G h => ⟨fun t B hB a x => ?_, ?_, ?_⟩⟩
  · rw [h.eq t B hB]
    exact (hK (σ t) B hB a x).trans (mul_le_mul ((le_abs_self K).trans
      (le_add_of_nonneg_right hJ0)) ((h.bound t).trans (le_abs_self N))
      (tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)) (by positivity))
  · intro s t B b R hB hb hR hbR a x
    rw [h.eq s _ (hB.add hb), h.eq t B hB]
    have h1 : ‖P.gradient (σ s) (B + b) a x - P.gradient (σ s) B a x‖ ≤ J * |N| * R :=
      (hJ (σ s) B b R hB hb hR hbR a x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((h.bound s).trans (le_abs_self N)) hJ0) hR.le)
    have h2 : ‖P.gradient (σ s) B a x - P.gradient (σ t) B a x‖ ≤ |K| * (|N| * |s - t|) := by
      have he : P.gradient (σ s) B a x - P.gradient (σ t) B a x =
          P.gradient (σ s - σ t) B a x :=
        (((P.summable_gradient (σ s) hB a x).tsum_sub (P.summable_gradient (σ t) hB a x)).symm.trans
          (tsum_congr fun i => (sub_smul _ _ _).symm))
      rw [he]
      exact (hK _ B hB a x).trans (mul_le_mul (le_abs_self K) ((h.lipschitz s t).trans
        (mul_le_mul_of_nonneg_right (le_abs_self N) (abs_nonneg _)))
        (tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)) (abs_nonneg K))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (P.gradient (σ s) B a x) _).trans
      ((add_le_add h1 h2).trans ?_)
    nlinarith [mul_nonneg (mul_nonneg hJ0 (abs_nonneg N)) (abs_nonneg (s - t)),
      mul_nonneg (mul_nonneg (abs_nonneg K) (abs_nonneg N)) hR.le]
  · intro t B hB
    rw [h.eq t B hB]
    simpa only [one_smul] using (isGaugeOrthogonal_starCurvature P hB).add_smul hB
      (isGaugeOrthogonal_gradient P (σ t) hB)
      (fun a => (isConnection_starCurvature hB a).1.continuous)
      (fun a => (P.isConnection_gradient (σ t) hB a).1.continuous) (1 : ℝ)

variable (P) in
/-- **The defect of a solution is bounded** by the velocity, a constant and the derivative of the
gradient at the velocity, with one constant of the bounds. -/
theorem exists_velocityDensity_movingDefect_le (C₀ N : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : ℝ → OrientedFrame o) (σ : ℝ → P.Element) G, IsFramePathBounded e F C₀ →
    IsElementPath P σ G N → ∀ {A : ℝ → Form M}, IsSmoothPath A → (∀ t, IsConnection (A t)) →
    ∀ {O : Set ℝ}, IsOpen O → (∀ s ∈ O, formVelocity (fixedComponents e F A) s =
      componentsField e F G s (fixedComponents e F A s)) → ∀ t ∈ O, ∀ x,
      velocityDensity (movingDefect e F A t) x ≤
        C * (velocityDensity (movingVelocity e F A t) x + 1 + velocityDensity (P.gradientDeriv
          (σ t) (fixedComponents e F A t) (formVelocity (fixedComponents e F A) t)) x) := by
  obtain ⟨L, hL, hLG⟩ := IsElementPath.exists_isBoundedGradient P N
  refine ⟨162 * C₀ ^ 4 + 108 * C₀ ^ 2 * L ^ 2 + 36 * C₀ ^ 2, by positivity,
    fun F σ G hF hσ {A} hA hA' {O} hO hflow t ht x => ?_⟩
  have hG := hLG σ G hσ
  have hs := hF.toIsSmoothFramePath
  set B := fixedComponents e F A
  have hB : IsSmoothPath B := isSmoothPath_fixedComponents hs hA
  have hBc : ∀ s, IsConnection (B s) := isConnection_fixedComponents hA'
  set v := movingVelocity e F A
  set Z : ℝ → Form M := fun s => matForm (cofactorField (F s) e) (v s)
  set Φ : ℝ → Form M := fun s => starCurvature e (B s)
  have hZ : IsSmoothPath Z :=
    isSmoothPath_matForm hs.smooth_cofactor_symm (isSmoothPath_movingVelocity hs hA)
  have hΦ : IsSmoothPath Φ := isSmoothPath_starCurvature e hB
  have hvZ : ∀ s, v s = matForm (cofactorField e (F s)) (Z s) := fun s => by
    have h := matForm_cofactorField_symm (F s) e (v s)
    exact h.symm
  have hZeq : ∀ s ∈ O, Z s = Φ s + G s (B s) := fun s hsO => by
    simp only [Z, v, movingVelocity, B]
    rw [hflow s hsO, componentsField, matForm_transition_symm, matForm_cofactorField_symm]
  set D := formVelocity Z t - formVelocity Φ t
  have hdef : movingDefect e F A t =
      matForm (matrixVelocity (fun s => cofactorField e (F s)) t) (Z t) +
        matForm (cofactorField e (F t)) D := by
    funext a y
    rw [movingDefect, starCovCurl_movingVelocity hs hA, matForm_sub]
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [show formVelocity v t a y = _ from ((hasDerivAt_matForm hs.smooth_cofactor hZ t a y
      ).congr_of_eventuallyEq (Eventually.of_forall fun s => congrFun (congrFun (hvZ s) a) y)
        ).deriv]
    abel
  -- the derivative of the gradient in time
  set b := formVelocity B t
  set D₂ : Form M := P.gradientDeriv (σ t) (B t) b
  have hD : ∀ a, ‖D a x‖ ≤ L + ‖D₂ a x‖ := fun a => by
    have hdD : HasDerivAt (fun s => Z s a x - Φ s a x) (D a x) t :=
      (hasDerivAt_formVelocity hZ t a x).sub (hasDerivAt_formVelocity hΦ t a x)
    have hd₂ : HasDerivAt (fun s => G t (B s) a x) (D₂ a x) t := by
      simp only [fun s => hσ.eq t (B s) (hBc s)]
      exact hasDerivAt_gradient_path hB hBc t a x
    have hdiff : ‖D a x - D₂ a x‖ ≤ L := by
      refine (hdD.sub hd₂).le_of_lip' hL (eventually_of_mem (hO.mem_nhds ht) fun s hsO => ?_)
      simp only [Pi.sub_apply]
      rw [hZeq s hsO, hZeq t ht]
      simp only [Pi.add_apply, add_sub_cancel_left, sub_self, sub_zero]
      refine le_of_forall_pos_le_add fun η hη => ?_
      have h := hG.lipschitz s t (B s) ((0 : ℝ) • B s) (η / (L + 1)) (hBc s) ((hBc s).smul 0)
        (by positivity) (fun c y => by simp; positivity) a x
      rw [zero_smul, add_zero] at h
      refine h.trans ?_
      have h' : L * (η / (L + 1)) ≤ η := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      rw [Real.norm_eq_abs]
      linarith [mul_add L |s - t| (η / (L + 1))]
    linarith [norm_le_norm_add_norm_sub' (D a x) (D₂ a x)]
  set u := velocityDensity (v t) x
  set g := velocityDensity D₂ x
  have hu : 0 ≤ u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg : 0 ≤ g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd2 : ∀ (p r : Form M), velocityDensity (p + r) x ≤
      2 * velocityDensity p x + 2 * velocityDensity r x := fun p r => by
    simp only [velocityDensity, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => by
      nlinarith [norm_add_le (p a x) (r a x), norm_nonneg (p a x + r a x),
        sq_nonneg (‖p a x‖ - ‖r a x‖)]
  have hDden : velocityDensity D x ≤ 6 * L ^ 2 + 2 * g := by
    refine (Finset.sum_le_sum (g := fun a => 2 * L ^ 2 + 2 * ‖D₂ a x‖ ^ 2)
      fun a _ => ?_).trans_eq ?_
    · nlinarith [hD a, norm_nonneg (D a x), sq_nonneg (L - ‖D₂ a x‖)]
    · simp [g, velocityDensity, Finset.sum_add_distrib, Finset.mul_sum]
      ring
  have h1 := (velocityDensity_matForm_le (fun a c => (hF.entries t x a c).2.2.2.2) (Z t)).trans
    (mul_le_mul_of_nonneg_left (velocityDensity_matForm_le
      (fun a c => (hF.entries t x a c).2.2.2.1) (v t)) (by positivity))
  have h2 := velocityDensity_matForm_le (fun a c => (hF.entries t x a c).2.2.1) D
  rw [hdef]
  refine (hd2 _ _).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hDden (mul_nonneg (by norm_num : (0 : ℝ) ≤ 18)
      (sq_nonneg C₀)),
    mul_nonneg (show (0 : ℝ) ≤ 162 * C₀ ^ 4 by positivity) (add_nonneg zero_le_one hg),
    mul_nonneg (show (0 : ℝ) ≤ 108 * C₀ ^ 2 * L ^ 2 by positivity) (add_nonneg hu hg),
    mul_nonneg (show (0 : ℝ) ≤ 36 * C₀ ^ 2 by positivity) (add_nonneg hu zero_le_one)]

variable (P) in
omit [T2Space M] in
/-- **The derivative of the gradient is bounded in every mean power**, with constant the power of
one, uniformly in the perturbations of bounded norm. -/
theorem exists_integral_gradientDeriv_path_pow_le (N : ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ π : P.Element, P.norm π ≤ N → ∀ B b, IsConnection B → IsConnection b → ∀ q : ℕ, 1 ≤ q →
      ∫ x, velocityDensity (P.gradientDeriv π B b) x ^ q ∂Manifold.frameVolume e.toFun ≤
        K ^ q * ∫ x, velocityDensity b x ^ q ∂Manifold.frameVolume e.toFun := by
  obtain ⟨J, hJ0, hJ⟩ := exists_norm_gradientDeriv_le P
  obtain ⟨L, hL0, hL⟩ := exists_l2_gradientDeriv_le P
  refine ⟨512 * (3 * (J * N) ^ 2 + (L * N) ^ 2 + 1), by positivity,
    fun π hπ B b hB hb q hq => ?_⟩
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hN0 : 0 ≤ N := hn.trans hπ
  refine integral_density_pow_le (e := e) (L := (L * N) ^ 2) (K := J * N)
    (T := P.gradientDeriv π B) (sq_nonneg _) (fun c hc => isConnection_gradientDeriv P _ hB hc)
    (fun c d hc hd => gradientDeriv_add P _ hB hc hd) (fun c hc => ?_)
    (fun c R hc hR hcR a x => ?_) hb hq
  · exact (hL _ B c hB hc).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hL0 hn) (mul_le_mul_of_nonneg_left hπ hL0) 2)
      (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · refine le_of_forall_pos_le_add fun η hη => ?_
    have h := hJ π B c (R + η / (J * N + 1)) hB hc (by positivity)
      (fun a y => (hcR a y).trans (le_add_of_nonneg_right (by positivity))) a x
    refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hπ hJ0)
      (by positivity)).trans ?_)
    rw [mul_add, ← mul_div_assoc]
    refine add_le_add le_rfl ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith

omit [T2Space M] in
/-- The derivative of the gradient along a smooth path is jointly continuous. -/
theorem IsElementPath.continuous_gradientDeriv (h : IsElementPath P σ G N) {B : ℝ → Form M}
    (hB : IsSmoothPath B) (hB' : ∀ t, IsConnection (B t)) :
    Continuous fun p : ℝ × M =>
      velocityDensity (P.gradientDeriv (σ p.1) (B p.1) (formVelocity B p.1)) p.2 :=
  continuous_finsetSum _ fun a _ =>
    (continuous_gradientDeriv_velocity P h.continuous hB hB' a).norm.pow 2

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The squared velocity in moved components along a smooth path is jointly continuous. -/
theorem continuous_velocityDensity_formVelocity {B : ℝ → Form M} (hB : IsSmoothPath B) :
    Continuous fun p : ℝ × M => velocityDensity (formVelocity B p.1) p.2 :=
  continuous_finsetSum _ fun i _ => (isSmoothPath_formVelocity hB i).continuous.norm.pow 2

omit [T2Space M] in
/-- Integrals over the manifold of continuous functions are continuous in time. -/
theorem continuous_integral_slices (f : OrientedFrame o) {F : ℝ → M → ℝ}
    (hF : Continuous fun p : ℝ × M => F p.1 p.2) :
    Continuous fun t => ∫ x, F t x ∂Manifold.frameVolume f.toFun := by
  simpa using continuous_setIntegral_slices f hF isCompact_univ

/-- **The derivative of the gradient has little mass on short intervals of time**, along a
sequence of paths of perturbations that converge at their middle. -/
theorem exists_gradientDeriv_window_le {σs : ℕ → ℝ → P.Element}
    {Gs : ℕ → ℝ → Form M → Form M} (hσ : ∀ n, IsElementPath P (σs n) (Gs n) N) {σ₀ : P.Element}
    {B : ℕ → ℝ → Form M} (hB : ∀ n, IsSmoothPath (B n)) (hB' : ∀ n t, IsConnection (B n t))
    {S : Set M} (hS : S.Finite) {a t₀ b E : ℝ} (ht : t₀ ∈ Ioo a b)
    (hlim : Tendsto (fun n => σs n t₀) atTop (𝓝 σ₀))
    (hE : ∀ᶠ n in atTop, ∫ t in Icc a b,
      ∫ x, velocityDensity (formVelocity (B n) t) x ∂Manifold.frameVolume e.toFun ≤ E)
    (hQ : ∀ U, IsOpen U → S ⊆ U → ∃ Q : ℝ, ∀ᶠ n in atTop, ∫ t in Icc a b,
      ∫ x in Uᶜ, velocityDensity (formVelocity (B n) t) x ^ 2 ∂Manifold.frameVolume e.toFun ≤ Q)
    {η : ℝ} (hη : 0 < η) : ∃ δ > 0, Icc (t₀ - δ) (t₀ + δ) ⊆ Icc a b ∧ ∀ᶠ n in atTop,
      ∫ t in Icc (t₀ - δ) (t₀ + δ), ∫ x, velocityDensity (P.gradientDeriv (σs n t) (B n t)
        (formVelocity (B n) t)) x ∂Manifold.frameVolume e.toFun ≤ η := by
  obtain ⟨K, hK0, hK⟩ := exists_l2_gradientDeriv_le P
  have hv := fun n => isConnection_formVelocity (hB n) (hB' n)
  have hvc := fun n i => (isSmoothPath_formVelocity (hB n) i).continuous
  have hσc := fun n i => continuous_gradientDeriv_velocity P (σ := fun _ => σ₀)
    continuous_const (hB n) (hB' n) i
  obtain ⟨δ₁, hδ₁, hI₁, hev₁⟩ := exists_forcing_window_le P σ₀ hB' hv hvc hσc hS ht hE hQ
    (show 0 < η / 4 by positivity)
  obtain ⟨κ, hκ, hκ'⟩ : ∃ κ > 0, 2 * (K * κ) ^ 2 * |E| ≤ η / 2 := by
    have hc : Tendsto (fun κ => 2 * (K * κ) ^ 2 * |E|) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((((continuous_const.mul continuous_id).pow 2).const_mul
        2).mul continuous_const |>.tendsto' 0 0 (by simp))
    obtain ⟨κ, h1, h2⟩ := ((hc.eventually_lt_const (half_pos hη)).and self_mem_nhdsWithin).exists
    exact ⟨κ, h2, h1.le⟩
  set δ := min δ₁ (κ / (2 * (|N| + 1)))
  have hδ : 0 < δ := lt_min hδ₁ (by positivity)
  have hsub : Icc (t₀ - δ) (t₀ + δ) ⊆ Icc (t₀ - δ₁) (t₀ + δ₁) :=
    Icc_subset_Icc (by linarith [min_le_left δ₁ (κ / (2 * (|N| + 1)))])
      (by linarith [min_le_left δ₁ (κ / (2 * (|N| + 1)))])
  refine ⟨δ, hδ, hsub.trans hI₁, ?_⟩
  filter_upwards [hE, hev₁, (Metric.tendsto_nhds.1 hlim) (κ / 2) (half_pos hκ)] with n hnE hn₁ hnσ
  set ν := Manifold.frameVolume e.toFun
  have hnear : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), P.norm (σs n t - σ₀) ≤ κ := fun t ht => by
    have h1 : P.norm (σs n t - σs n t₀) ≤ κ / 2 := by
      refine ((hσ n).lipschitz t t₀).trans ((mul_le_mul (le_abs_self N)
        (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩ : |t - t₀| ≤ δ) (abs_nonneg _)
        (abs_nonneg N)).trans ?_)
      have h := min_le_right δ₁ (κ / (2 * (|N| + 1)))
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith
    rw [dist_eq_norm] at hnσ
    have h2 : ‖σs n t₀ - σ₀‖ ≤ κ / 2 := hnσ.le
    exact ((norm_sub_le_norm_sub_add_norm_sub (σs n t) (σs n t₀) σ₀).trans
      (add_le_add h1 h2)).trans_eq (add_halves κ)
  have c₁ : Continuous fun t => ∫ x,
      velocityDensity (P.gradientDeriv σ₀ (B n t) (formVelocity (B n) t)) x ∂ν :=
    continuous_integral_slices e (F := fun t =>
      velocityDensity (P.gradientDeriv σ₀ (B n t) (formVelocity (B n) t)))
      (continuous_finsetSum _ fun i _ => (hσc n i).norm.pow 2)
  have cu : Continuous fun t => ∫ x, velocityDensity (formVelocity (B n) t) x ∂ν :=
    continuous_integral_slices e (F := fun t => velocityDensity (formVelocity (B n) t))
      (continuous_velocityDensity_formVelocity (hB n))
  have cm : Continuous fun t => ∫ x,
      velocityDensity (P.gradientDeriv (σs n t) (B n t) (formVelocity (B n) t)) x ∂ν :=
    continuous_integral_slices e
      (F := fun t => velocityDensity (P.gradientDeriv (σs n t) (B n t) (formVelocity (B n) t)))
      ((hσ n).continuous_gradientDeriv (hB n) (hB' n))
  have i₁ := (c₁.continuousOn.integrableOn_Icc (a := t₀ - δ) (b := t₀ + δ)
    (μ := volume)).const_mul 2
  have iu := (cu.continuousOn.integrableOn_Icc (a := t₀ - δ) (b := t₀ + δ)
    (μ := volume)).const_mul (2 * (K * κ) ^ 2)
  refine (setIntegral_mono_on cm.continuousOn.integrableOn_Icc (i₁.fun_add iu) measurableSet_Icc
    fun t htJ => ?_).trans ?_
  · have hi : ∀ {p : Form M}, IsConnection p → Integrable (velocityDensity p) ν := fun hp =>
      integrable_of_continuous e.isFrame (continuous_velocityDensity hp)
    have hg₀ := hi (isConnection_gradientDeriv P σ₀ (hB' n t) (hv n t))
    have hgd := hi (isConnection_gradientDeriv P (σs n t - σ₀) (hB' n t) (hv n t))
    have hadd := gradientDeriv_add_element P σ₀ (σs n t - σ₀) (hB' n t) (hv n t)
    rw [add_sub_cancel] at hadd
    refine le_trans ?_ (add_le_add le_rfl ((mul_le_mul_of_nonneg_left ((hK _ _ _ (hB' n t)
      (hv n t)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hK0
        (tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left (hnear t htJ) hK0) 2)
        (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      zero_le_two).trans_eq (mul_assoc _ _ _).symm))
    unfold velocityDensity at hg₀ hgd ⊢
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hg₀.const_mul 2) (hgd.const_mul 2)]
    refine integral_mono (hi (isConnection_gradientDeriv P _ (hB' n t) (hv n t)))
      ((hg₀.const_mul 2).add (hgd.const_mul 2)) fun x => ?_
    simp only [hadd, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _)
      2).trans (add_sq_le.trans_eq (by ring))
  rw [integral_add i₁ iu, integral_const_mul, integral_const_mul]
  have hnn : ∀ p : Form M, 0 ≤ ∫ x, velocityDensity p x ∂ν := fun p =>
    integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have j₁ := (setIntegral_mono_set c₁.continuousOn.integrableOn_Icc
    (Eventually.of_forall fun t => hnn _) hsub.eventuallyLE).trans hn₁
  have ju := (setIntegral_mono_set cu.continuousOn.integrableOn_Icc
    (Eventually.of_forall fun t => hnn _) (hsub.trans hI₁).eventuallyLE).trans
      (hnE.trans (le_abs_self E))
  nlinarith [mul_le_mul_of_nonneg_left ju (show 0 ≤ 2 * (K * κ) ^ 2 by positivity)]

end FarTopology.InstantonClosed
