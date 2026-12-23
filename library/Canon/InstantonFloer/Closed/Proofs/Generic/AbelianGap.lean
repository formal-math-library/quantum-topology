/-
Under a small perturbation the perturbed curvature of a reducible connection controls its curvature.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.SmoothCompanion
import Canon.InstantonFloer.Closed.Proofs.Trajectory.SliceGap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.AbelianNormal
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeDistance
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Limit

/-!
# The gap of small perturbations on reducible connections

For a small perturbation `π` of an integral homology sphere and `s` in `[0, 1]` the curvature of a
reducible connection is bounded in square mean by its perturbed curvature.  In a gauge the
connection is a coclosed form times a constant unit.  Along a sequence violating every bound these
forms are near forms bounded in every order, so tend to a reducible critical point of a
perturbation of the ball, which is zero, and there non-degeneracy forbids the sequence.

* `FarTopology.InstantonClosed.tendsto_jetNorm_zero_of_abelian`: such sequences tend to zero.
* `FarTopology.InstantonClosed.exists_l2Inner_starCurvature_le_of_isSmall`: the gap.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Manifold.FrameHodge (codifferential)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- A form along a constant has the curvature of its curl. -/
theorem starCurvature_smul_const (t : M → Fin 3 → ℝ) (c : ℍ[ℝ]) :
    starCurvature e (fun k x => t x k • c : Form M) =
      starCovCurl e 0 (fun k x => t x k • c : Form M) := by
  funext k x
  simp [starCurvature, starCovCurl, Ring.lie_def, smul_smul, mul_comm (t x (k + 1))]

/-- The adjoint at the trivial connection on a form along a constant is its codifferential. -/
theorem covAdjoint_zero_smul_const {t : M → Fin 3 → ℝ} (ht : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ t)
    (c : ℍ[ℝ]) (x : M) : covAdjoint e 0 (fun k y => t y k • c : Form M) x =
      codifferential e.isFrame (fun k y => t y k) x • c := by
  have hd : ∀ a, e.deriv a (fun y => t y a • c) x =
      Manifold.frameDeriv e.toFun a (fun y => t y a) x • c := fun a =>
    Manifold.frameDeriv_clm_apply e.toFun a ((ContinuousLinearMap.id ℝ ℝ).smulRight c)
      (((contMDiff_pi_space.1 ht a) x).mdifferentiableAt (by simp))
  simp only [covAdjoint, codifferential, hd, Ring.lie_def, Pi.zero_apply, zero_mul, mul_zero,
    sub_self, add_zero, neg_smul, Finset.sum_smul, add_smul, mul_smul]

/-- A form along a constant imaginary unit is reducible. -/
theorem not_isIrreducible_smul_const [Nonempty M] (t : M → Fin 3 → ℝ) {c : ℍ[ℝ]} (hc : c.re = 0)
    (hc1 : ‖c‖ = 1) : ¬ InstantonFloer.Closed.IsIrreducible e (fun k x => t x k • c : Form M) := by
  intro h
  have hg : (fun _ : M => c) ∈ gaugeGroup M := ⟨contMDiff_const, fun _ => hc1⟩
  have hfix : gaugeTransform e (fun _ : M => c) (fun k x => t x k • c : Form M) =
      fun k x => t x k • c := by
    funext k x
    have hne : c ≠ 0 := fun h0 => by simp [h0] at hc1
    simp [gaugeTransform, deriv_const', hne]
  obtain ⟨x⟩ := ‹Nonempty M›
  rcases h _ hg hfix with h1 | h1 <;>
    simpa [hc] using congrArg (fun f : M → ℍ[ℝ] => (f x).re) h1

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (P : PerturbationFamily e)

omit [CompactSpace M] [T2Space M] in
/-- The norm of a perturbation scaled by a number of `[0, 1]` is not larger. -/
theorem norm_smul_le_of_mem_Icc (π : P.Element) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    P.norm (s • π) ≤ P.norm π := by
  show ‖s • π‖ ≤ ‖π‖
  rw [norm_smul, Real.norm_of_nonneg hs.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hs.2

omit [CompactSpace M] [T2Space M] in
/-- The derivative of the gradient of the zero perturbation vanishes. -/
theorem gradientDeriv_zero_element {A : Form M} (b : Form M) :
    P.gradientDeriv (0 : P.Element) A b = 0 := by
  funext a x
  have h : ∀ B : Form M, P.gradient (0 : P.Element) B = 0 := fun B => by
    funext a x
    show ∑' i, (0 : ℝ) • P.grad i B a x = 0
    simp
  simp [PerturbationFamily.gradientDeriv, h]

omit [T2Space M] in
/-- **A limit in square mean of forms along converging units** is along the limit unit. -/
theorem eq_inner_smul_of_tendsto_abelian {B : ℕ → Form M} (hB : ∀ m, IsConnection (B m))
    {c : ℕ → ℍ[ℝ]} {c₀ : ℍ[ℝ]} (hc : Tendsto c atTop (𝓝 c₀)) (hc1 : ∀ m, ‖c m‖ = 1)
    (hc₀re : c₀.re = 0) (hc₀1 : ‖c₀‖ = 1) (hab : ∀ m a x, B m a x = ⟪B m a x, c m⟫ • c m)
    {b : Form M} (hb : IsConnection b) {R : ℝ} (hBR : ∀ m, ‖formField e (B m) (hB m)‖ ≤ R)
    (hub : Tendsto (fun m => ‖formField e (B m) (hB m) - formField e b hb‖) atTop (𝓝 0)) :
    ∀ a x, b a x = ⟪b a x, c₀⟫ • c₀ := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set d : Form M := fun a x => b a x - ⟪b a x, c₀⟫ • c₀
  have hin : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => ⟪b a x, c₀⟫ := fun a =>
    contDiff_inner.comp_contMDiff ((hb a).1.prodMk_space (contMDiff_const (c := c₀)))
  have hd : IsConnection d := fun a =>
    ⟨(hb a).1.sub ((hin a).smul contMDiff_const), fun x => by simp [d, (hb a).2 x, hc₀re]⟩
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h (Manifold.frameVolume e.toFun) :=
    fun hh => hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : ∀ m, ‖formField e d hd‖ ^ 2 ≤
      8 * ‖formField e (B m) (hB _) - formField e b hb‖ ^ 2 +
        8 * R ^ 2 * ‖c m - c₀‖ ^ 2 := fun m => by
    have hdiff : formField e (B m) (hB _) - formField e b hb =
        formField e (B m - b) ((hB _).sub hb) := toPair_injective (by
      rw [map_sub, toPair_formField, toPair_formField, toPair_formField]
      exact Prod.ext (sub_zero _) rfl)
    have hsq : ∀ {p : Form M} (hp : IsConnection p),
        ‖formField e p hp‖ ^ 2 = l2Inner e p p := fun hp => by
      rw [← real_inner_self_eq_norm_sq, inner_formField, toPair_formField]
    have hBR' : l2Inner e (B m) (B m) ≤ R ^ 2 :=
      (hsq (hB _)).symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) (hBR _) 2)
    refine le_trans ?_ (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hBR'
      (show 0 ≤ 8 * ‖c m - c₀‖ ^ 2 by positivity)).trans_eq (by ring)))
    rw [hdiff, hsq, hsq]
    simp only [l2Inner, real_inner_self_eq_norm_sq, ← integral_const_mul]
    have hi : ∀ {p : Form M}, IsConnection p →
        Continuous fun x => ∑ a, ‖p a x‖ ^ 2 := fun hp =>
      continuous_finsetSum _ fun a _ => (hp a).1.continuous.norm.pow 2
    rw [← integral_add (hint ((hi ((hB _).sub hb)).const_mul _))
      (hint ((hi (hB _)).const_mul _))]
    refine integral_mono (hint (hi hd)) (hint (((hi ((hB _).sub hb)).const_mul _).add
      ((hi (hB _)).const_mul _))) fun x => ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    -- the pointwise estimate
    set p := B m a x
    set y := ⟪p, c m⟫
    have hp : p = y • c m := hab _ a x
    have h1 : d a x = (b a x - p) - ⟪b a x - p, c₀⟫ • c₀ + (p - ⟪p, c₀⟫ • c₀) := by
      simp only [d, inner_sub_left, sub_smul]
      abel
    have h2 : p - ⟪p, c₀⟫ • c₀ = (p - y • c₀) - ⟪p - y • c₀, c₀⟫ • c₀ := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hc₀1]
      simp only [one_pow, mul_one, sub_smul]
      abel
    have hproj : ∀ z : ℍ[ℝ], ‖z - ⟪z, c₀⟫ • c₀‖ ≤ 2 * ‖z‖ := fun z => by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, hc₀1, mul_one, Real.norm_eq_abs]
      have h := abs_real_inner_le_norm z c₀
      rw [hc₀1, mul_one] at h
      linarith
    have h3 : ‖p - y • c₀‖ ≤ ‖c m - c₀‖ * ‖p‖ := by
      conv_lhs => rw [hp, ← smul_sub, norm_smul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (abs_real_inner_le_norm p _).trans_eq (by rw [hc1, mul_one])
    have h4 : ‖d a x‖ ≤ 2 * ‖p - b a x‖ + 2 * (‖c m - c₀‖ * ‖p‖) := by
      rw [h1, h2]
      refine (norm_add_le _ _).trans (add_le_add ?_ ((hproj _).trans (by linarith)))
      rw [norm_sub_rev p]
      exact hproj _
    refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (2 * ‖p - b a x‖ - 2 * (‖c m - c₀‖ * ‖p‖))]
  have hlim0 : Tendsto (fun m => 8 * ‖formField e (B m) (hB _) - formField e b hb‖ ^ 2 +
      8 * R ^ 2 * ‖c m - c₀‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((hub.pow 2).const_mul 8).add
      (((hc.sub_const c₀).norm.pow 2).const_mul (8 * R ^ 2))
  have hzero : formField e d hd = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
    (le_antisymm (ge_of_tendsto' hlim0 hle) (sq_nonneg _)))
  have h := congrArg (fun u => (toPair u).2) hzero
  simp only [toPair_formField, map_zero, Prod.snd_zero] at h
  intro a x
  exact sub_eq_zero.1 (congrFun (congrFun h a) x)

/-- **The gradient near zero is its derivative**: for a form near a form of small supremum. -/
theorem exists_norm_hessianEnd_le_near_zero : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (π : P.Element) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ∀ (s₀ : ℝ) {B w : Form M} (hB : IsConnection B)
      (hw : IsConnection w) {ρ : ℝ}, 0 < ρ → (∀ a x, ‖w a x‖ ≤ ρ) →
      ‖hessianEnd P (s₀ • π) (isConnection_trivial (M := M)) (formField e B hB)‖ ≤
        ‖extendedHessianEnd (isConnection_trivial (M := M)) (formField e B hB) +
            s • gradientField P hB π‖ +
          A * ‖π‖ * ((1 + ρ) * ‖formField e B hB - formField e w hw‖ +
            (ρ + |s - s₀|) * ‖formField e B hB‖) := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_gradientField_sub_le P
  obtain ⟨K, hK0, hK⟩ := exists_abs_inner_gradientField_sub_le P
  obtain ⟨K', hK'0, hK'⟩ := exists_norm_gradientDerivEnd_le_norm P
  refine ⟨L + K + K', by positivity, fun π s hs s₀ B w hB hw ρ hρ hwρ => ?_⟩
  set h0 : IsConnection (0 : Form M) := isConnection_trivial
  set u := formField e B hB
  set f := formField e w hw
  set G0 := gradientField P (h0.add hw) π
  set Du := gradientDerivEnd P π h0 u
  set Dw := gradientDerivEnd P π h0 f
  have hlinD : gradientDerivEnd P (s₀ • π) h0 u = s₀ • Du := by
    refine toPair_injective ?_
    simp only [Du, gradientDerivEnd, toPair_liftPairMap, map_smul, Prod.smul_mk, smul_zero]
    refine Prod.ext rfl (funext fun a => funext fun x => ?_)
    refine ((hasDerivAt_gradient_zero P π h0 (isSmoothPair_toPair u).2.2 a x).const_smul s₀
      |>.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).deriv
    rw [gradient_smul_element P s₀ π (h0.add ((isSmoothPair_toPair u).2.2.smul r))]
    rfl
  have hd : ‖formField e (B - (0 + w)) (hB.sub (h0.add hw))‖ = ‖u - f‖ := by
    refine congrArg _ (toPair_injective ?_)
    rw [map_sub, toPair_formField, toPair_formField, toPair_formField]
    exact Prod.ext (sub_zero _).symm (by simp)
  have h1 : ‖gradientField P hB π - G0‖ ≤ L * ‖π‖ * ‖u - f‖ := hd ▸ hL π hB _ _
  have h2 : ‖G0 - Dw‖ ≤ K * ‖π‖ * ρ * ‖f‖ := by
    have h := hK π h0 hw ρ hρ hwρ (G0 - Dw)
    have hz : gradientField P h0 π = 0 := toPair_injective (by
      simp [gradientField, toPair_formField, gradient_zero P π])
    rw [hz, inner_zero_left, sub_zero, ← inner_sub_left] at h
    have h' : ‖G0 - Dw‖ ^ 2 ≤ K * ‖π‖ * ρ * ‖f‖ * ‖G0 - Dw‖ := by
      rw [← real_inner_self_eq_norm_sq]
      exact (le_abs_self _).trans h
    rw [sq] at h'
    rcases (norm_nonneg (G0 - Dw)).eq_or_lt with h0' | h0'
    · rw [← h0']; positivity
    · exact le_of_mul_le_mul_right h' h0'
  have h3 : ‖Dw - Du‖ ≤ K' * ‖π‖ * ‖u - f‖ := by
    rw [← map_sub, norm_sub_rev u f]
    exact hK' π h0 _
  have h4 : ‖(s - s₀) • Du‖ ≤ |s - s₀| * (K' * ‖π‖ * ‖u‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hK' π h0 u) (abs_nonneg _)
  have hdec : hessianEnd P (s₀ • π) h0 u = (extendedHessianEnd h0 u + s • gradientField P hB π) -
      s • ((gradientField P hB π - G0) + (G0 - Dw) + (Dw - Du)) - (s - s₀) • Du := by
    rw [hessianEnd, LinearMap.add_apply, hlinD]
    simp only [smul_add, smul_sub, sub_smul]
    abel
  have hf : ‖f‖ ≤ ‖u‖ + ‖u - f‖ := norm_le_norm_add_norm_sub _ _
  have h5 : ‖s • ((gradientField P hB π - G0) + (G0 - Dw) + (Dw - Du))‖ ≤
      L * ‖π‖ * ‖u - f‖ + K * ‖π‖ * ρ * (‖u‖ + ‖u - f‖) + K' * ‖π‖ * ‖u - f‖ := by
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (norm_add₃_le.trans ?_)
    exact add_le_add (add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left hf (by positivity)))) h3
  rw [hdec]
  refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add le_rfl h5)) h4)).trans ?_
  have hn : 0 ≤ ‖π‖ := norm_nonneg _
  have h6 : 0 ≤ (L + K') * ‖π‖ * ρ * (‖u - f‖ + ‖u‖) := by positivity
  have h7 : 0 ≤ (L + K) * ‖π‖ * |s - s₀| * ‖u‖ := by positivity
  have h8 : 0 ≤ K * ‖π‖ * ‖u - f‖ := by positivity
  linarith

variable [ConnectedSpace M]

/-- **Abelian almost solutions tend to zero.**  Let abelian coclosed forms be near fields bounded
in every order and let their perturbed curvatures tend to zero, for coefficients in `[0, 1]` times
a perturbation of a ball without non-trivial reducible critical points.  Then the fields tend to
zero with two derivatives. -/
theorem tendsto_jetNorm_zero_of_abelian {π : P.Element} {r : ℝ} (hπr : P.norm π < r)
    (hball : ∀ η : P.Element, P.norm η < r → HasOnlyTrivialReducible P η)
    {s : ℕ → ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hs : Tendsto s atTop (𝓝 s₀))
    {c : ℕ → ℍ[ℝ]} {c₀ : ℍ[ℝ]} (hc : Tendsto c atTop (𝓝 c₀)) (hcre : ∀ m, (c m).re = 0)
    (hc1 : ∀ m, ‖c m‖ = 1) {B : ℕ → Form M} (hB : ∀ m, IsConnection (B m))
    (hab : ∀ m a x, B m a x = ⟪B m a x, c m⟫ • c m) {R : ℝ} (hBR : ∀ m, ‖formField e (B m) (hB m)‖ ≤ R)
    (hres : Tendsto (fun m => ‖extendedHessianEnd (isConnection_trivial (M := M))
      (formField e (B m) (hB m)) + s m • gradientField P (hB m) π‖) atTop (𝓝 0))
    {f : ℕ → PairFields e} (hf : ∀ j, ∃ D, ∀ m, jetNorm e.toFun j ⇑(f m) ≤ D)
    (hnear : Tendsto (fun m => ‖formField e (B m) (hB m) - f m‖) atTop (𝓝 0)) :
    Tendsto (fun m => jetNorm e.toFun 2 ⇑(f m)) atTop (𝓝 0) := by
  set h0 : IsConnection (0 : Form M) := isConnection_trivial
  set T := extendedHessianEnd (e := e) h0
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, F, hφ, hF, hlim⟩ := exists_subseq_tendsto_jetNorm e.isFrame
    (f := fun m => ⇑(f (ns m))) (fun m => (f (ns m)).contMDiff)
    fun j => (hf j).elim fun D hD => ⟨D, fun m => hD _⟩
  refine ⟨φ, ?_⟩
  set q : ℕ → ℕ := fun m => ns (φ m)
  have hq : Tendsto q atTop atTop := hns.comp hφ.tendsto_atTop
  set v : PairFields e := FrameFields.mk e.isFrame F hF
  have hfv : Tendsto (fun m => ‖f (q m) - v‖) atTop (𝓝 0) :=
    (hlim 0).congr fun m => (FrameFields.norm_eq _).symm
  have huv : Tendsto (fun m => ‖formField e (B (q m)) (hB _) - v‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun m => norm_sub_le_norm_sub_add_norm_sub _ (f (q m)) _)
      (by simpa using (hnear.comp hq).add hfv)
  -- the limit is the field of a form
  set b := (toPair v).2
  have hb : IsConnection b := (isSmoothPair_toPair v).2.2
  have hub : Tendsto (fun m => ‖formField e (B (q m)) (hB _) - formField e b hb‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) huv
    refine le_of_eq_of_le (congrArg _ ?_) (norm_formField_sub_le (hB (q m)) v)
    refine toPair_injective ?_
    rw [map_sub, toPair_formField, toPair_formField, toPair_formField]
    exact Prod.ext (sub_zero _) rfl
  have hvb : v = formField e b hb := sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using huv.add hub) fun m => by
      rw [norm_sub_rev (formField e (B (q m)) (hB _)) v]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _) (norm_nonneg _)))
  -- it solves the equation
  set η := s₀ • π
  have hη : P.norm η < r := (norm_smul_le_of_mem_Icc P π hs₀).trans_lt hπr
  obtain ⟨L, hL0, hL⟩ := exists_norm_gradientField_sub_le P
  have hG : Tendsto (fun m => s (q m) • gradientField P (hB (q m)) π) atTop
      (𝓝 (s₀ • gradientField P hb π)) := by
    refine (hs.comp hq).smul (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun m => hL π (hB _) hb ((hB _).sub hb)) ?_
    have h := hub.const_mul (L * ‖π‖)
    rw [mul_zero] at h
    refine h.congr fun m => congrArg (L * ‖π‖ * ‖·‖) (toPair_injective ?_)
    rw [map_sub, toPair_formField, toPair_formField, toPair_formField]
    exact Prod.ext (sub_zero _) rfl
  have hTlim : Tendsto (fun m => T (formField e (B (q m)) (hB _))) atTop
      (𝓝 (-(s₀ • gradientField P hb π))) := by
    have h := (tendsto_zero_iff_norm_tendsto_zero.2 (hres.comp hq)).sub hG
    rw [zero_sub] at h
    exact h.congr fun m => by simp [T]
  have hu : Tendsto (fun m => formField e (B (q m)) (hB _)) atTop (𝓝 (formField e b hb)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 hub
  have hsym := isSymmetric_extendedHessianEnd (e := e) h0
  have hTb : T (formField e b hb) = -(s₀ • gradientField P hb π) := by
    refine ext_inner_right ℝ fun w => tendsto_nhds_unique ?_ (hTlim.inner tendsto_const_nhds)
    rw [hsym]
    exact (hu.inner tendsto_const_nhds).congr fun m => (hsym _ w).symm
  have hbpair := congrArg toPair hTb
  rw [toPair_extendedHessianEnd, toPair_formField] at hbpair
  have hcob : covAdjoint e 0 b = 0 := by
    have h := congrArg Prod.fst hbpair
    rw [map_neg, map_smul] at h
    simpa [gradientField, toPair_formField, extendedHessian] using h
  have heq : starCovCurl e 0 b = -(s₀ • P.gradient π b) := by
    have h := congrArg Prod.snd hbpair
    rw [snd_extendedHessian_zero, map_neg, map_smul] at h
    simpa [gradientField, toPair_formField] using h
  -- it is abelian
  have hc₀re : c₀.re = 0 :=
    tendsto_nhds_unique ((Quaternion.continuous_re.tendsto c₀).comp hc)
      (tendsto_const_nhds.congr fun m => (hcre m).symm)
  have hc₀1 : ‖c₀‖ = 1 :=
    tendsto_nhds_unique hc.norm (tendsto_const_nhds.congr fun m => (hc1 m).symm)
  set t : M → Fin 3 → ℝ := fun x a => ⟪b a x, c₀⟫
  have habb : b = fun a x => t x a • c₀ := funext fun a => funext fun x =>
    eq_inner_smul_of_tendsto_abelian (fun m => hB (q m)) (hc.comp hq) (fun m => hc1 _) hc₀re hc₀1
      (fun m => hab _) hb (fun m => hBR _) hub a x
  -- it vanishes
  have hF : starCurvature e b = starCovCurl e 0 b := by
    rw [habb]; exact starCurvature_smul_const t c₀
  have hcrit : b ∈ criticalSet P η := by
    refine ⟨hb, ?_⟩
    rw [vectorField, hF, heq, gradient_smul_element P s₀ π hb, neg_add_cancel]
  have hirr : ¬ InstantonFloer.Closed.IsIrreducible e b := by
    rw [habb]; exact not_isIrreducible_smul_const t hc₀re hc₀1
  obtain ⟨g, hg, hbg⟩ := (hball η hη).2.2 b hcrit hirr
  have hcurl0 : starCovCurl e 0 b = 0 := by
    rw [← hF, hbg]
    exact starCurvature_gaugeTransform_zero e hg
  have hr : P.norm (0 : P.Element) < r := by
    show ‖(0 : P.Element)‖ < r
    rw [norm_zero]
    exact (norm_nonneg π).trans_lt hπr
  have hb0 : b = 0 := by
    refine ((hball 0 hr).2.1 ((0 : M → ℍ[ℝ]), b) ⟨contMDiff_const, fun _ => by simp, hb⟩ ?_).1
    rw [hessian, gradientDeriv_zero_element P]
    refine Prod.ext ?_ ?_
    · simpa [extendedHessian] using hcob
    · simp [snd_extendedHessian_zero, hcurl0]
  have hF0 : F = 0 := by
    have h : v = 0 := by
      rw [hvb]
      exact toPair_injective (by rw [toPair_formField, hb0, map_zero]; rfl)
    exact congrArg (fun u : PairFields e => ⇑u) h
  simpa [hF0] using hlim 2

/-- **The gap of small perturbations on reducible connections.**  For a small perturbation `π`
and `s` in `[0, 1]` the curvature of a reducible connection is bounded in square mean by its
curvature perturbed by `s π`. -/
theorem exists_l2Inner_starCurvature_le_of_isSmall {π : P.Element}
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsSmall P π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ B : Form M, IsConnection B →
      ¬ InstantonFloer.Closed.IsIrreducible e B →
        l2Inner e (starCurvature e B) (starCurvature e B) ≤
          C * l2Inner e (starCurvature e B + P.gradient (s • π) B)
            (starCurvature e B + P.gradient (s • π) B) := by
  obtain ⟨r, hπr, hball⟩ := hπ
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  set h0 : IsConnection (0 : Form M) := isConnection_trivial
  set T := extendedHessianEnd (e := e) h0
  obtain ⟨C₀, hC₀, hnormal⟩ := exists_gaugeTransform_eq_smul_const e
    (commutator_eq_top_of_isIntegralHomologySphere hM x₀)
  by_contra! hcon
  choose s hs B₀ hB₀ hirr hlt using fun m : ℕ => hcon (4 * ((m : ℝ) + 1)) (by positivity)
  choose g hg c t hcre hc1 ht hco hgB htb using fun m => hnormal (B₀ m) (hB₀ m) (hirr m)
  set B : ℕ → Form M := fun m k x => t m x k • c m with hBdef
  have hB : ∀ m, IsConnection (B m) := fun m k =>
    ⟨(contMDiff_pi_space.1 (ht m) k).smul contMDiff_const, fun x => by simp [B, hcre m]⟩
  have hco' : ∀ m, covAdjoint e 0 (B m) = 0 := fun m => funext fun x => by
    simp [B, covAdjoint_zero_smul_const (ht m), hco m x]
  -- the norms in the normal form
  set u := fun m => formField e (B m) (hB m)
  set res := fun m => T (u m) + s m • gradientField P (hB m) π
  have hsq : ∀ {p : Form M} (hp : IsConnection p), ‖formField e p hp‖ ^ 2 = l2Inner e p p :=
    fun hp => by rw [← real_inner_self_eq_norm_sq, inner_formField, toPair_formField]
  have hl2 : ∀ p p' : Form M, (∀ a x, ‖p a x‖ = ‖p' a x‖) → l2Inner e p p = l2Inner e p' p' :=
    fun p p' h => by simp [l2Inner, h]
  have hTu : ∀ m, T (u m) = formField e _ (isConnection_starCovCurl_zero (e := e) (hB m)) :=
    fun m => extendedHessianEnd_formField_of_coclosed (hB m) (hco' m)
  have hFB : ∀ m, starCovCurl e 0 (B m) = starCurvature e (gaugeTransform e (g m) (B₀ m)) :=
    fun m => by rw [hgB]; exact (starCurvature_smul_const _ _).symm
  have hT2 : ∀ m, ‖T (u m)‖ ^ 2 = l2Inner e (starCurvature e (B₀ m)) (starCurvature e (B₀ m)) :=
    fun m => by
      rw [hTu, hsq, hFB]
      refine hl2 _ _ fun a x => ?_
      rw [starCurvature_gaugeTransform e (hg m) (hB₀ m)]
      exact norm_star_mul_mul (hg m) x _
  have hres2 : ∀ m, ‖res m‖ ^ 2 =
      l2Inner e (starCurvature e (B₀ m) + P.gradient (s m • π) (B₀ m))
        (starCurvature e (B₀ m) + P.gradient (s m • π) (B₀ m)) := fun m => by
    have hG := P.isConnection_gradient (s m • π) (hB m)
    have h : res m = formField e (starCovCurl e 0 (B m) + P.gradient (s m • π) (B m))
        ((isConnection_starCovCurl_zero (e := e) (hB m)).add hG) := by
      refine toPair_injective ?_
      simp only [res, map_add, map_smul, hTu, gradientField, LinearMap.coe_mk, AddHom.coe_mk,
        toPair_formField, gradient_smul_element P (s m) π (hB m)]
      simp
    rw [h, hsq, hFB, show B m = gaugeTransform e (g m) (B₀ m) from (hgB m).symm]
    exact hl2 _ _ fun a x => norm_vectorField_gaugeTransform P (s m • π) (hB₀ m) (hg m) a x
  set ε := fun m => ‖T (u m)‖ / √((m : ℝ) + 1)
  have hrε : ∀ m, 2 * ‖res m‖ ≤ ε m ∧ 2 * ‖res m‖ ≤ ‖T (u m)‖ ∧ 0 < ε m := fun m => by
    have h := hlt m
    rw [← hT2, ← hres2] at h
    have hpos : 0 < ‖T (u m)‖ := by
      refine (norm_nonneg _).lt_of_ne fun h0 => ?_
      rw [← h0] at h
      nlinarith [sq_nonneg ‖res m‖]
    have hm : 0 < √((m : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    refine ⟨?_, ?_, div_pos hpos hm⟩
    · rw [le_div_iff₀ hm]
      refine le_of_pow_le_pow_left₀ two_ne_zero hpos.le ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    · refine le_of_pow_le_pow_left₀ two_ne_zero hpos.le ?_
      nlinarith [sq_nonneg ‖res m‖]
  -- bounds
  obtain ⟨Gm, hGm, hGmb⟩ := exists_norm_gradientField_le P (norm_nonneg π)
  have hG : ∀ m, ‖gradientField P (hB m) π‖ ≤ Gm := fun m => hGmb π le_rfl _ (hB m)
  have hTb : ∀ m, ‖T (u m)‖ ≤ 2 * Gm := fun m => by
    have h : ‖T (u m)‖ ≤ ‖res m‖ + ‖s m • gradientField P (hB m) π‖ := by
      conv_lhs => rw [show T (u m) = res m - s m • gradientField P (hB m) π by simp [res]]
      exact norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg (hs m).1] at h
    linarith [mul_le_of_le_one_left (norm_nonneg (gradientField P (hB m) π)) (hs m).2,
      (hrε m).2.1, hG m]
  set R := √C₀ * (2 * Gm) with hRdef
  have hu : ∀ m, ‖u m‖ ≤ R := fun m => by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [hRdef, mul_pow, Real.sq_sqrt hC₀, hsq]
    refine le_trans ?_ ((htb m).trans (mul_le_mul_of_nonneg_left ?_ hC₀))
    · refine le_of_eq (integral_congr_ae (ae_of_all _ fun x => Finset.sum_congr rfl fun a _ => ?_))
      simp [B, norm_smul, hc1 m]
    · rw [← hT2]
      exact pow_le_pow_left₀ (norm_nonneg _) (hTb m) 2
  have hR : 0 ≤ R := by positivity
  -- companions
  obtain ⟨D, hD⟩ := exists_smoothCompanion P (norm_nonneg π) hR
  have hcomp : ∀ m, ∃ w : Form M, ∃ hw : IsConnection w, (∀ j, formJet e j w ≤ D j) ∧
      ‖u m - formField e w hw‖ ≤ 2 * ε m := fun m => by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 / 2 : ℝ) ^ k * (2 * R) ≤ ε m :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (2 * R)
        |>.eventually (Iic_mem_nhds (by simpa using (hrε m).2.2))).exists
    obtain ⟨w, hw, hwD, hwB⟩ := hD (s m • π) (norm_smul_le_of_mem_Icc P π (hs m)) (B m) (hB m)
      ((hsq (hB m)).symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) (hu m) 2)) (hco' m) k
    refine ⟨w, hw, hwD, ?_⟩
    have h : u m - formField e w hw = formField e (B m - w) ((hB m).sub hw) :=
      toPair_injective (by
        rw [map_sub, toPair_formField, toPair_formField, toPair_formField]
        exact Prod.ext (sub_zero _) rfl)
    rw [h, norm_formField_eq_sqrt]
    refine hwB.trans ?_
    rw [show √(l2Inner e (starCovCurl e 0 (B m) + P.gradient (s m • π) (B m))
        (starCovCurl e 0 (B m) + P.gradient (s m • π) (B m))) = ‖res m‖ by
      rw [← Real.sqrt_sq (norm_nonneg (res m)), hres2, hFB,
        show B m = gaugeTransform e (g m) (B₀ m) from (hgB m).symm]
      exact congrArg _ (hl2 _ _ fun a x =>
        (norm_vectorField_gaugeTransform P (s m • π) (hB₀ m) (hg m) a x))]
    linarith [(hrε m).1]
  choose w hw hwD hwu using hcomp
  set f := fun m => formField e (w m) (hw m)
  have hε : Tendsto ε atTop (𝓝 0) := by
    refine squeeze_zero (fun m => (hrε m).2.2.le)
      (fun m => div_le_div_of_nonneg_right (hTb m) (Real.sqrt_nonneg _)) ?_
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  -- a convergent subsequence of the coefficients and directions
  obtain ⟨⟨s₀, c₀⟩, ⟨hs₀, -⟩, φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod (isCompact_sphere (0 : ℍ[ℝ]) 1)).tendsto_subseq
      (x := fun m => (s m, c m)) fun m => ⟨hs m, by simp [hc1 m]⟩
  have hsl : Tendsto (fun m => s (φ m)) atTop (𝓝 s₀) := (continuous_fst.tendsto _).comp hlim
  have hcl : Tendsto (fun m => c (φ m)) atTop (𝓝 c₀) := (continuous_snd.tendsto _).comp hlim
  have hεl := hε.comp hφ.tendsto_atTop
  have hJ : Tendsto (fun m => jetNorm e.toFun 2 ⇑(f (φ m))) atTop (𝓝 0) := by
    refine tendsto_jetNorm_zero_of_abelian P hπr hball hs₀ hsl hcl (fun m => hcre _)
      (fun m => hc1 _) (fun m => hB (φ m)) (fun m a x => ?_) (R := R)
      (fun m => hu _) ?_ (fun j => ?_) ?_
    · simp [B, real_inner_smul_left, hc1]
    · refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hεl
      have := (hrε (φ m)).1
      have h0 := norm_nonneg (res (φ m))
      exact le_trans (le_of_eq rfl) (by linarith : ‖res (φ m)‖ ≤ ε (φ m))
    · obtain ⟨F, hF, hFb⟩ := exists_jetNorm_formField_le_formJet (e := e) j
      exact ⟨F * D j, fun m => (hFb _ _).trans (mul_le_mul_of_nonneg_left (hwD _ j) hF)⟩
    · exact squeeze_zero (fun _ => norm_nonneg _) (fun m => hwu _)
        (by simpa using hεl.const_mul 2)
  -- the supremum of the companions tends to zero
  obtain ⟨S, hS, hSb⟩ := exists_norm_le_jetNorm (V := imaginaryValues) e.isFrame
    finrank_euclideanSpace_fin
  set ρ := fun m => S * jetNorm e.toFun 2 ⇑(f (φ m)) + ε (φ m)
  have hρ : Tendsto ρ atTop (𝓝 0) := by simpa using (hJ.const_mul S).add hεl
  have hρ0 : ∀ m, 0 < ρ m := fun m =>
    add_pos_of_nonneg_of_pos (mul_nonneg hS (jetNorm_nonneg _ _)) (hrε _).2.2
  have hwρ : ∀ m a x, ‖w (φ m) a x‖ ≤ ρ m := fun m a x => by
    refine le_trans ?_ (le_add_of_le_of_nonneg (hSb _ (f (φ m)).contMDiff x) (hrε _).2.2.le)
    rw [show w (φ m) a x = (f (φ m) x).1 a.succ by
      rw [← pairVec_toPair, toPair_formField]
      fin_cases a <;> rfl]
    exact PiLp.norm_apply_le (f (φ m) x).1 _
  -- the linearisation at zero
  obtain ⟨L, hL0, hL⟩ := exists_norm_gradientField_sub_le P
  obtain ⟨A, hA, hlin⟩ := exists_norm_hessianEnd_le_near_zero P
  set η := s₀ • π
  have hη : P.norm η < r := (norm_smul_le_of_mem_Icc P π hs₀).trans_lt hπr
  obtain ⟨κ, hκ, hgap⟩ := exists_gap_of_isNondegenerate P h0 (hball η hη).2.1
  have hgap' : ∀ m, ‖u m‖ ≤ √κ * ‖hessianEnd P η h0 (u m)‖ := fun m => by
    have h := hgap _ (isSmoothPair_toPair (u m)) (congrArg Prod.fst (toPair_formField (hB m)))
    rw [← toPair_hessianEnd P η h0, ← inner_eq_integral_pairInner, ← inner_eq_integral_pairInner,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rwa [mul_pow, Real.sq_sqrt hκ.le]
  set A' := A * ‖π‖ with hA'def
  have hA' : 0 ≤ A' := by positivity
  have hmain : ∀ m, ‖hessianEnd P η h0 (u (φ m))‖ ≤
      (1 + 2 * A' * (1 + ρ m)) * ε (φ m) + A' * (ρ m + |s (φ m) - s₀|) * ‖u (φ m)‖ := fun m => by
    have h : ‖hessianEnd P η h0 (u (φ m))‖ ≤ ‖res (φ m)‖ + A' * ((1 + ρ m) *
        ‖u (φ m) - f (φ m)‖ + (ρ m + |s (φ m) - s₀|) * ‖u (φ m)‖) :=
      hlin π (s (φ m)) (hs _) s₀ (hB _) (hw _) (hρ0 m) (hwρ m)
    have h1 := mul_le_mul_of_nonneg_left (hwu (φ m))
      (mul_nonneg hA' (show 0 ≤ 1 + ρ m by linarith [hρ0 m]))
    linarith [(hrε (φ m)).1, norm_nonneg (res (φ m))]
  -- the contradiction
  set Z := 1 + 4 * A'
  have hzero : Tendsto (fun m => √κ * (A' * (ρ m + |s (φ m) - s₀|))) atTop (𝓝 0) := by
    simpa using (((hρ.add (hsl.sub_const s₀).abs)).const_mul A').const_mul (√κ)
  have hroot : Tendsto (fun m => √((φ m : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add
      tendsto_const_nhds)
  obtain ⟨m, ⟨hm1, hm2⟩, hm3⟩ := (((hzero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
    (hρ.eventually (Iic_mem_nhds one_pos))).and
      (hroot.eventually_gt_atTop (1 + L * ‖π‖ * (2 * (√κ * Z))))).exists
  set n := φ m
  have hε0 := (hrε n).2.2
  have h1 : ‖u n‖ ≤ 2 * (√κ * Z) * ε n := by
    have h := (hgap' n).trans (mul_le_mul_of_nonneg_left (hmain m) (Real.sqrt_nonneg κ))
    have h2 : √κ * (A' * (ρ m + |s n - s₀|)) * ‖u n‖ ≤ 1 / 2 * ‖u n‖ :=
      mul_le_mul_of_nonneg_right hm1 (norm_nonneg _)
    have h3 : √κ * ((1 + 2 * A' * (1 + ρ m)) * ε n) ≤ √κ * (Z * ε n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by
        simp only [Z]
        nlinarith [mul_le_mul_of_nonneg_left (show ρ m ≤ 1 from hm2) hA']) hε0.le)
        (Real.sqrt_nonneg κ)
    linarith
  have hz : gradientField P h0 π = 0 := toPair_injective (by
    simp [gradientField, toPair_formField, gradient_zero P π])
  have hgrad : ‖gradientField P (hB n) π‖ ≤ L * ‖π‖ * ‖u n‖ := by
    have h := hL π (hB n) h0 ((hB n).sub h0)
    rw [hz, sub_zero] at h
    refine h.trans_eq (congrArg (L * ‖π‖ * ‖·‖) (toPair_injective ?_))
    simp [u, toPair_formField]
  have hF : ‖T (u n)‖ ≤ (1 + L * ‖π‖ * (2 * (√κ * Z))) * ε n := by
    have h : ‖T (u n)‖ ≤ ‖res n‖ + ‖s n • gradientField P (hB n) π‖ := by
      conv_lhs => rw [show T (u n) = res n - s n • gradientField P (hB n) π by simp [res]]
      exact norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg (hs n).1] at h
    have h2 := mul_le_of_le_one_left (norm_nonneg (gradientField P (hB n) π)) (hs n).2
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ L * ‖π‖ by positivity)
    linarith [(hrε n).1, norm_nonneg (res n)]
  have heq : ε n * √((n : ℝ) + 1) = ‖T (u n)‖ :=
    div_mul_cancel₀ _ (Real.sqrt_pos.2 (by positivity)).ne'
  nlinarith [mul_lt_mul_of_pos_left hm3 hε0]

end FarTopology.InstantonClosed

end
