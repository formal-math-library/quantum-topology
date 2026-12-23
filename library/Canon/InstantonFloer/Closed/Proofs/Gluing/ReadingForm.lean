/-
A form orthogonal to the orbit that is positive on a kernel vector.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.IrreducibleOpen
import Canon.InstantonFloer.Closed.Proofs.Gluing.GaugePoincare
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.HomotopyGaugeRow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.AnnihilatorUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.ReducibleSolution
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BrokenPairs
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndsSeparate
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliSpace
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.OrbitSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PureGaugeKernel

/-!
# Forms to read the moduli space with

At one connection a form that is no covariant derivative pairs positively with a coclosed form,
by the Fredholm alternative of the extended Hessian.  Along a solution with irreducible initial
end every time is irreducible, so the covariant derivatives are bounded below near each time and
a kernel vector other than zero is not pure gauge at some time.  So at each point of the moduli
space some time and some form orthogonal to the orbit are positive on the vectors of a ray.

* `FarTopology.InstantonClosed.exists_form_pos`: at one connection.
* `FarTopology.InstantonClosed.exists_readingForm`: along one solution.
* `FarTopology.InstantonClosed.exists_readingForm_moduli`: at each point of the moduli space.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Module MeasureTheory Filter InstantonFloer.Closed

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [T2Space M] in
/-- Fields without functions pair by their forms. -/
theorem inner_eq_l2Inner_of_fst_eq_zero {x : PairFields e} (hx : (toPair x).1 = 0)
    (y : PairFields e) : ⟪x, y⟫ = l2Inner e (toPair x).2 (toPair y).2 := by
  simp [inner_eq_integral_pairInner, pairInner, l2Inner, hx]

variable (e) in
/-- **A form that is no covariant derivative pairs positively with a form orthogonal to all
covariant derivatives**, in the frame of the connection. -/
theorem exists_coclosed_pos {B w : Form M} (hB : IsConnection B) (hw : IsConnection w)
    (hpure : ¬∃ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ ∧ (∀ x, (ψ x).re = 0) ∧
      w = covDeriv e B ψ) :
    ∃ b, IsConnection b ∧ covAdjoint e B b = 0 ∧ 0 < l2Inner e w b := by
  set K := extendedHessianEnd (e := e) hB
  have hsp : IsSmoothPair ((0 : M → ℍ[ℝ]), w) := ⟨contMDiff_const, fun _ => rfl, hw⟩
  set z := ofPair e (0, w) hsp
  have hz1 : (toPair z).1 = 0 := by rw [toPair_ofPair]
  have hzi : ∀ y, ⟪z, y⟫ = l2Inner e w (toPair y).2 := fun y => by
    rw [inner_eq_l2Inner_of_fst_eq_zero hz1, toPair_ofPair]
  have hco : ∀ u : PairFields e,
      covAdjoint e B (toPair u).2 = (toPair (K u)).1 := fun u => by
    rw [toPair_extendedHessianEnd]
    rfl
  by_cases hker : ∃ v, K v = 0 ∧ ⟪z, v⟫ ≠ 0
  · obtain ⟨v, hv, hne⟩ := hker
    refine ⟨(toPair (⟪z, v⟫ • v)).2, (isSmoothPair_toPair _).2.2, ?_, ?_⟩
    · rw [hco, map_smul, hv, smul_zero, map_zero]
      rfl
    · rw [← hzi, real_inner_smul_right]
      exact mul_self_pos.2 hne
  push Not at hker
  have hS := solvableOperator_extendedHessianEnd (e := e) hB
  obtain ⟨u, hu, -⟩ := hS.exists_apply_sub_eq 0 (f := z) fun v hv =>
    hker v (hv.trans (zero_smul ℝ v))
  rw [zero_smul, sub_zero] at hu
  set W := (LinearMap.ker (K - (0 : ℝ) • LinearMap.id)).map formPart
  have : FiniteDimensional ℝ (LinearMap.ker (K - (0 : ℝ) • LinearMap.id)) :=
    hS.toRegularOperator.finiteDimensional_ker_sub 0
  have : FiniteDimensional ℝ W := Module.Finite.map _ formPart
  obtain ⟨v, hv, hq⟩ : ∃ v, K v = 0 ∧ formPart v = W.starProjection (formPart u) := by
    obtain ⟨v, hv, he⟩ := Submodule.mem_map.1 (W.starProjection_apply_mem (formPart u))
    exact ⟨v, by simpa using hv, he⟩
  set r := formPart (u - v)
  have hr1 : (toPair r).1 = 0 := by rw [toPair_formPart]
  have hKuv : K (u - v) = z := by rw [map_sub, hu, hv, sub_zero]
  have hro : ∀ y, K y = 0 → ⟪r, y⟫ = 0 := fun y hy => by
    have h : ⟪formPart y, r⟫ = 0 := by
      rw [show r = formPart u - W.starProjection (formPart u) by rw [← hq, ← map_sub]]
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem (by simpa using hy))
        (W.sub_starProjection_mem_orthogonal _)
    rw [real_inner_comm, inner_eq_l2Inner_of_fst_eq_zero hr1, toPair_formPart y] at h
    rw [inner_eq_l2Inner_of_fst_eq_zero hr1]
    exact h
  by_cases hr : r = 0
  · obtain ⟨hs, hre, -⟩ := isSmoothPair_toPair (u - v)
    refine (hpure ⟨(toPair (u - v)).1, hs, hre, ?_⟩).elim
    have h0 : (toPair (u - v)).2 = 0 := by
      have h := toPair_formPart (e := e) (u - v)
      rw [show formPart (u - v) = 0 from hr, map_zero] at h
      exact (congrArg Prod.snd h).symm
    have h := congrArg (fun y => (toPair y).2) hKuv
    simp only [toPair_ofPair, z] at h
    rw [toPair_extendedHessianEnd] at h
    simp only [extendedHessian, h0] at h
    rw [← h]
    funext a x
    simp [starCovCurl, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact sub_self _
  obtain ⟨u', hu', -⟩ := hS.exists_apply_sub_eq 0 (f := r) fun y hy =>
    hro y (hy.trans (zero_smul ℝ y))
  rw [zero_smul, sub_zero] at hu'
  refine ⟨(toPair u').2, (isSmoothPair_toPair u').2.2, by rw [hco, hu', hr1], ?_⟩
  rw [← hzi, ← hKuv, isSymmetric_extendedHessianEnd hB (u - v) u', hu', real_inner_comm,
    inner_eq_l2Inner_of_fst_eq_zero hr1, show (toPair (u - v)).2 = (toPair r).2 by
      rw [toPair_formPart], ← inner_eq_l2Inner_of_fst_eq_zero hr1]
  exact real_inner_self_pos.2 hr

variable (e) in
/-- A coclosed form is orthogonal to the covariant derivatives. -/
theorem l2Inner_covDeriv_eq_zero {B b : Form M} (hB : IsConnection B) (hb : IsConnection b)
    (hco : covAdjoint e B b = 0) {ψ : M → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :
    l2Inner e (covDeriv e B ψ) b = 0 := by
  have h := integral_inner_extendedHessian e B hB (ψ, (0 : Form M)) (0, b) hψ
    (fun _ => contMDiff_const) contMDiff_const fun a => (hb a).1
  have hc : ∀ a x, starCovCurl e B 0 a x = 0 := fun a x => by
    simp [starCovCurl, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact sub_self _
  simpa [pairInner, extendedHessian, hc, hco, l2Inner] using h

variable (e) in
/-- **A form that is no covariant derivative in another frame** pairs positively with a form
orthogonal to all covariant derivatives there. -/
theorem exists_form_pos (f : OrientedFrame o) {B w : Form M} (hB : IsConnection B)
    (hw : IsConnection w)
    (hpure : ¬∃ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ ∧ (∀ x, (ψ x).re = 0) ∧
      w = covDeriv f B ψ) :
    ∃ h, IsConnection h ∧ (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
      l2Inner e (covDeriv f B ψ) h = 0) ∧ 0 < l2Inner e w h := by
  have hback : ∀ ψ, covDeriv f B ψ =
      matForm (e.transition f) (covDeriv e (matForm (f.transition e) B) ψ) := fun ψ => by
    rw [← covDeriv_matForm, matForm_transition_symm]
  obtain ⟨b, hb, hco, hpos⟩ := exists_coclosed_pos e (isConnection_matForm f e hB)
    (isConnection_matForm f e hw) fun ⟨ψ, hψ, hre, heq⟩ => hpure ⟨ψ, hψ, hre, by
      rw [hback, ← heq, matForm_transition_symm]⟩
  have hdual : ∀ v : Form M,
      l2Inner e (matForm (e.transition f) v)
        (matForm (fun x => (f.transition e x).transpose) b) = l2Inner e v b := fun v => by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [matForm, Matrix.transpose_apply, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, ← Matrix.mul_apply,
      transition_mul_transition_eq_one e f x, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine ⟨matForm (fun x => (f.transition e x).transpose) b, fun a =>
    ⟨contMDiff_finsetSum fun c _ => (contMDiff_transition f e c a).smul (hb c).1, fun x => by
      simp [matForm, Fin.sum_univ_three, (hb 0).2 x, (hb 1).2 x, (hb 2).2 x]⟩,
    fun ψ hψ => ?_, ?_⟩
  · rw [hback, hdual]
    exact l2Inner_covDeriv_eq_zero e (isConnection_matForm f e hB) hb hco hψ
  · rw [← matForm_transition_symm f e w, hdual]
    exact hpos

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- A matrix with bounded entries changes the squares of a form by a bounded factor. -/
theorem sum_norm_matForm_sq_le {T : M → Matrix (Fin 3) (Fin 3) ℝ} {C : ℝ} {x : M}
    (hT : ∀ a b, |T x a b| ≤ C) (v : Form M) :
    ∑ a, ‖matForm T v a x‖ ^ 2 ≤ 9 * C ^ 2 * ∑ a, ‖v a x‖ ^ 2 := by
  have hrow : ∀ a, ‖matForm T v a x‖ ^ 2 ≤ 3 * C ^ 2 * ∑ b, ‖v b x‖ ^ 2 := fun a => by
    have h : ‖matForm T v a x‖ ≤ C * ∑ b, ‖v b x‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hT a b) (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    simp only [Fin.sum_univ_three, mul_pow]
    nlinarith [sq_nonneg C, mul_nonneg (sq_nonneg C) (sq_nonneg (‖v 0 x‖ - ‖v 1 x‖)),
      mul_nonneg (sq_nonneg C) (sq_nonneg (‖v 0 x‖ - ‖v 2 x‖)),
      mul_nonneg (sq_nonneg C) (sq_nonneg (‖v 1 x‖ - ‖v 2 x‖))]
  refine (Finset.sum_le_sum fun a _ => hrow a).trans_eq ?_
  simp
  ring

variable [ConnectedSpace M]

variable (e) in
/-- **The covariant derivatives are bounded below near each time** of a smooth path of frames and
connections through an irreducible connection. -/
theorem eventually_mul_le_integral_covDeriv {F : ℝ → OrientedFrame o} {A : ℝ → Form M}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) (hA : IsSmoothPath A)
    (hc : ∀ t, IsConnection (A t)) {t₀ : ℝ} (hirr : IsIrreducible (F t₀) (A t₀)) :
    ∃ κ > 0, ∀ᶠ s in 𝓝 t₀, ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
      (∀ x, (ψ x).re = 0) → κ * ∫ x, ‖ψ x‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤
        ∫ x, ∑ a, ‖covDeriv (F s) (A s) ψ a x‖ ^ 2 ∂Manifold.frameVolume e.toFun := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set Ae : ℝ → Form M := fun s => matForm ((F s).transition e) (A s)
  have hAc : ∀ s, IsConnection (Ae s) := fun s => isConnection_matForm (F s) e (hc s)
  obtain ⟨κ, hκ, hbd⟩ := exists_mul_norm_le_gaugeEnd (hAc t₀)
    ((isIrreducible_matForm_iff (F t₀) (A t₀)).2 hirr)
  set ρ := κ / (4 * ‖hessianBracket‖ + 1)
  have hρ : 0 < ρ := by positivity
  obtain ⟨C, hC⟩ : ∃ C, ∀ s ∈ Icc (t₀ - 1) (t₀ + 1), ∀ a b x,
      |(F s).transition e x a b| ≤ C := by
    choose D hD using fun a b => ((isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).prod
      (isCompact_univ (X := M))).exists_bound_of_continuousOn
        (contMDiff_transition_path_inv hF a b).continuous.continuousOn
    exact ⟨∑ a, ∑ b, |D a b|, fun s hs a b x => ((hD a b (s, x) ⟨hs, trivial⟩).trans
      (le_abs_self _)).trans ((Finset.single_le_sum (f := fun b => |D a b|)
        (fun b _ => abs_nonneg _) (Finset.mem_univ b)).trans (Finset.single_le_sum
          (f := fun a => ∑ b, |D a b|) (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _)
            (Finset.mem_univ a)))⟩
  have hnear : ∀ᶠ s in 𝓝 t₀, ∀ x ∈ univ, ∀ a, ‖Ae s a x - Ae t₀ a x‖ < ρ := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
      eventually_all.2 fun a => ?_
    have hs : IsSmoothFamily fun s x => Ae s a x :=
      contMDiff_finsetSum fun b _ => (contMDiff_transition_path_inv hF a b).smul (hA b)
    have h0 : Tendsto (fun p : ℝ × M => ‖Ae p.1 a p.2 - Ae t₀ a p.2‖) (𝓝 (t₀, x)) (𝓝 0) :=
      ((hs.continuous.sub ((((hAc t₀) a).1.continuous).comp continuous_snd)).norm).tendsto'
        _ _ (by simp)
    exact h0.eventually (eventually_lt_nhds hρ)
  refine ⟨(κ / 2) ^ 2 / (9 * C ^ 2 + 1), by positivity, ?_⟩
  filter_upwards [hnear, Icc_mem_nhds (sub_one_lt t₀) (lt_add_one t₀)] with s hs hsI ψ hψ hre
  have hsp : IsSmoothPair (ψ, (0 : Form M)) :=
    ⟨hψ, hre, fun _ => ⟨contMDiff_const, fun _ => rfl⟩⟩
  set q : functionFields e := ⟨ofPair e (ψ, 0) hsp, mem_functionFields.2 (by rw [toPair_ofPair])⟩
  have h1 := norm_gaugeEnd_ge (hAc t₀) (hAc s) hρ.le (fun a x => (hs x trivial a).le) q (hbd q)
  have h2 : κ / 2 * ‖q‖ ≤ ‖gaugeEnd (hAc s) q‖ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) h1
    have h : 2 * ‖hessianBracket‖ * ρ ≤ κ / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [norm_nonneg hessianBracket]
    linarith
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, Submodule.coe_inner,
    Submodule.coe_inner, inner_eq_integral_pairInner, inner_eq_integral_pairInner] at h3
  simp only [q, pairInner, toPair_ofPair, mem_formFields.1 (gaugeEnd (hAc s) _).2,
    toPair_gaugeEnd, Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, add_zero, zero_add,
    real_inner_self_eq_norm_sq] at h3
  have hint : ∀ {f : M → ℝ}, Continuous f → Integrable f (Manifold.frameVolume e.toFun) :=
    fun hf => hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h4 : ∫ x, ∑ a, ‖covDeriv e (Ae s) ψ a x‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤
      9 * C ^ 2 * ∫ x, ∑ a, ‖covDeriv (F s) (A s) ψ a x‖ ^ 2 ∂Manifold.frameVolume e.toFun := by
    rw [← integral_const_mul]
    refine integral_mono (hint (continuous_finsetSum _ fun a _ => ((contMDiff_covDeriv e (hAc s)
      hψ a).continuous.norm.pow 2))) (hint (continuous_const.mul (continuous_finsetSum _ fun a _ =>
        ((contMDiff_covDeriv (F s) (hc s) hψ a).continuous.norm.pow 2)))) fun x => ?_
    simp only [Ae, covDeriv_matForm (F s) e]
    exact sum_norm_matForm_sq_le (fun a b => hC s hsI a b x) _
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h5 : 0 ≤ ∫ x, ∑ a, ‖covDeriv (F s) (A s) ψ a x‖ ^ 2 ∂Manifold.frameVolume e.toFun :=
    integral_nonneg fun x => Finset.sum_nonneg fun a _ => sq_nonneg _
  nlinarith

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {π' : P'.Element} {H : Homotopy P π P' π'} {α β : Form M} {A : ℝ → Form M} {k : PairPath M}

/-- **A kernel vector is read by some form orthogonal to the orbit**: along a solution with
irreducible initial end, a kernel vector other than zero has a time and a form orthogonal to the
orbit there that is positive on it. -/
theorem exists_readingForm (h : H.IsFlowLine α β A) (hα : IsConnection α) (hβ : IsConnection β)
    (hirr : IsIrreducible e α) (hk : k ∈ sections e) (hL : H.linearizedOperator A k = 0)
    (hne : k ≠ 0) :
    ∃ (t : ℝ) (b : Form M), IsConnection b ∧ (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
      l2Inner e (covDeriv (H.frame t) (A t) ψ) b = 0) ∧ 0 < l2Inner e (k t).2 b := by
  have hir : ∀ t, IsIrreducible (H.frame t) (A t) := fun t g hg hfix =>
    hirr g hg (homotopy_fixed_of_fixed H h hα hβ hg hfix).2.1
  obtain ⟨t, ht⟩ : ∃ t, ¬∃ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ ∧
      (∀ x, (ψ x).re = 0) ∧ (k t).2 = covDeriv (H.frame t) (A t) ψ := by
    by_contra hall
    push Not at hall
    exact hne (eq_zero_of_forms_pureGauge H.smooth_frame (hasChainRule_baseGradient H)
      (fun _ hg t _ hB => baseGradient_gaugeTransform H hg t hB) zero_le_one
      (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
      (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) h
      (fun t₀ => eventually_mul_le_integral_covDeriv e H.smooth_frame h.2.1 h.1 (hir t₀)) hk hL
      hall)
  exact ⟨t, exists_form_pos e (H.frame t) (h.1 t)
    (fun a => ⟨contMDiff_slice (F := fun t x => (k t).2 a x) (hk.2.1 a) t,
      fun x => (hk.2.2.1 t x).2 a⟩) ht⟩

/-- **The forms to read the moduli space with**: at each point a time and a form orthogonal to the
orbit that is positive on the positive vectors, which lie on one ray of the kernel. -/
theorem exists_readingForm_moduli {d : OrientationData P π} {d' : OrientationData P' π'}
    {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}
    {pos : moduliSpace H d d' a c → PairPath M → Prop}
    (hker : ∀ x k, pos x k → k ∈ sections e ∧ k ≠ 0 ∧
      H.linearizedOperator (pathForm x.1) k = 0)
    (hray : ∀ x k k', pos x k → pos x k' → ∃ r : ℝ, 0 < r ∧ k' = r • k)
    (x : moduliSpace H d d' a c) :
    ∃ (t : ℝ) (h : Form M), IsConnection h ∧
      (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        l2Inner e (fun i y => covDeriv (H.frame t) (pathForm x.1 t) ψ i y) h = 0) ∧
      ∀ k, pos x k → 0 < l2Inner e (k t).2 h := by
  by_cases hex : ∃ k, pos x k
  swap
  · exact ⟨0, 0, fun _ => ⟨contMDiff_const, fun _ => rfl⟩, fun _ _ => by simp [l2Inner],
      fun k hk => absurd ⟨k, hk⟩ hex⟩
  obtain ⟨k, hk⟩ := hex
  obtain ⟨hks, hne, hL⟩ := hker x k hk
  obtain ⟨B, g, hg, hB, hFB⟩ := x.2
  have hxB : pathForm x.1 = B := funext fun t => funext fun i => funext fun y => hFB t y i
  rw [hxB] at hL ⊢
  obtain ⟨t, h, hh, horth, hpos⟩ := exists_readingForm hB.1 (isConnection_rep d a)
    (isConnection_gaugeTransform e' hg (isConnection_rep d' c)) (isIrreducible_rep d a) hks hL hne
  refine ⟨t, h, hh, horth, fun k' hk' => ?_⟩
  obtain ⟨r, hr, rfl⟩ := hray x k k' hk hk'
  simp only [Pi.smul_apply, Prod.smul_snd, l2Inner, real_inner_smul_left, ← Finset.mul_sum,
    integral_const_mul]
  exact mul_pos hr hpos

end FarTopology.InstantonClosed

end
