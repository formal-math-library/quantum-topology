/-
Solutions of semilinear equations are smooth in the time.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Orders
import Canon.Lemmas.Analysis.SemilinearFlow.SmoothFlowLines
import Canon.Lemmas.Analysis.SemilinearFlow.WeakBounds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Regularity in the time

Let `v' + D v = F (t, v)` for a diagonal operator `D`, at the times in an open set.  The difference
quotients of `v` solve linear equations, and they converge in a weak norm, so they converge.  Hence
`v` has a derivative, which solves the linearised equation, and `v` is as smooth as `F`.

## Main results

* `SemilinearFlow.exists_hasDerivAt_of_isSolution`: the derivative.
* `SemilinearFlow.contDiffOn_of_isSolution`: the regularity.
-/

open Set Filter Topology Metric
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace SemilinearFlow

/-- The difference quotient of a path. -/
private def quotient {X : Type*} [AddCommGroup X] [Module ℝ X] (v : ℝ → X) (h s : ℝ) : X :=
  h⁻¹ • (v (s + h) - v s)

private theorem continuous_quotient {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {v : ℝ → X}
    (hv : Continuous v) (h : ℝ) : Continuous (quotient v h) := by
  unfold quotient
  fun_prop

/-- **Difference quotients along a path** are given by the derivative, uniformly over compact
sets. -/
private theorem eventually_norm_quotient_sub_le {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → E} {W : Set X}
    (hW : IsOpen W) (hF : ContDiffOn ℝ 1 F W) {u : ℝ → X} (hu : Continuous u) {K : Set ℝ}
    (huW : ∀ t ∈ K, u t ∈ W) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ s ∈ K,
      ‖quotient (fun t => F (u t)) h s - fderiv ℝ F (u s) (quotient u h s)‖ ≤
        ε * ‖quotient u h s‖ := by
  refine hK.eventually_forall_of_forall_eventually fun s hs => ?_
  have h1 := ((hF.contDiffAt (hW.mem_nhds (huW s hs))).hasStrictFDerivAt one_ne_zero).isLittleO.def
    (half_pos hε)
  have h2 : Tendsto (fun z : ℝ × ℝ => (u (z.2 + z.1), u z.2)) (𝓝 (0, s)) (𝓝 (u s, u s)) := by
    have h3 : Continuous fun z : ℝ × ℝ => (u (z.2 + z.1), u z.2) := by fun_prop
    simpa using h3.tendsto (0, s)
  have h3 : Tendsto (fun z : ℝ × ℝ => fderiv ℝ F (u z.2)) (𝓝 (0, s)) (𝓝 (fderiv ℝ F (u s))) :=
    ((hF.continuousOn_fderiv_of_isOpen hW le_rfl).continuousAt
      (hW.mem_nhds (huW s hs))).tendsto.comp ((hu.comp continuous_snd).tendsto (0, s))
  filter_upwards [h2.eventually h1, Metric.tendsto_nhds.1 h3 (ε / 2) (half_pos hε)] with z h4 h5
  rw [dist_eq_norm] at h5
  have h6 := (fderiv ℝ F (u z.2) - fderiv ℝ F (u s)).le_of_opNorm_le h5.le (u (z.2 + z.1) - u z.2)
  have h7 := norm_sub_le (F (u (z.2 + z.1)) - F (u z.2) - fderiv ℝ F (u s) (u (z.2 + z.1) - u z.2))
    ((fderiv ℝ F (u z.2) - fderiv ℝ F (u s)) (u (z.2 + z.1) - u z.2))
  rw [sub_apply, sub_sub, add_sub_cancel] at h7
  rw [sub_apply] at h6
  rw [quotient, quotient, map_smul, ← smul_sub, norm_smul, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ}

/-- The difference quotients of a solution solve the equation with the difference quotients of the
right side. -/
private theorem isSolution_quotient {f v : ℝ → H} (hs : IsSolution b lam f v) (h : ℝ) :
    IsSolution b lam (quotient f h) (quotient v h) := fun k s => by
  simp only [quotient, inner_smul_right, inner_sub_right]
  exact ((((hs k (s + h)).comp_add_const s h).sub (hs k s)).const_mul h⁻¹).congr_deriv (by ring)

/-- Near each time a solution on an open set of times is a solution on the line. -/
private theorem exists_isSolution_eqOn {f v : ℝ → H} {I : Set ℝ} (hI : IsOpen I)
    (hf : ContinuousOn f I) (hv : ContinuousOn v I) (hs : ∀ k, ∀ t ∈ I,
      HasDerivAt (fun s => ⟪b k, v s⟫) (⟪b k, f t⟫ - lam k * ⟪b k, v t⟫) t) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) : ∃ g w : ℝ → H, Continuous g ∧ Continuous w ∧ IsSolution b lam g w ∧
      ∃ V ⊆ I, IsOpen V ∧ t₀ ∈ V ∧ EqOn g f V ∧ EqOn w v V := by
  obtain ⟨r, hr, hrI⟩ := Metric.isOpen_iff.1 hI t₀ ht₀
  let χ : ContDiffBump t₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hχ : tsupport χ ⊆ I := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (half_lt_self hr)).trans hrI
  have hχ' : tsupport (deriv χ) ⊆ I := (closure_minimal (support_deriv_subset)
    (isClosed_tsupport χ)).trans hχ
  have hd (t : ℝ) : HasDerivAt χ (deriv χ t) t :=
    ((χ.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt
  have hc {τ : ℝ → ℝ} {g : ℝ → H} (hτ : Continuous τ) (hτI : tsupport τ ⊆ I)
      (hg : ContinuousOn g I) : Continuous fun t => τ t • g t := by
    refine continuous_of_tsupport fun t ht => ?_
    exact hτ.continuousAt.smul (hg.continuousAt (hI.mem_nhds
      (hτI (tsupport_smul_subset_left τ g ht))))
  refine ⟨fun t => χ t • f t + deriv χ t • v t, fun t => χ t • v t,
    (hc χ.continuous hχ hf).add (hc (χ.contDiff.continuous_deriv le_rfl) hχ' hv),
    hc χ.continuous hχ hv, fun k t => ?_, ball t₀ (r / 4), ?_, isOpen_ball,
    mem_ball_self (by positivity), fun t ht => ?_, fun t ht => ?_⟩
  · simp only [inner_add_right, real_inner_smul_right]
    by_cases ht : t ∈ I
    · exact ((hd t).mul (hs k t ht)).congr_deriv (by ring)
    · have h1 : ∀ᶠ s in 𝓝 t, χ s * ⟪b k, v s⟫ = 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => ht (hχ h)] with s h2
        rw [image_eq_zero_of_notMem_tsupport h2, zero_mul]
      rw [image_eq_zero_of_notMem_tsupport fun h => ht (hχ h),
        image_eq_zero_of_notMem_tsupport fun h => ht (hχ' h)]
      exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h1).congr_deriv (by ring)
  · exact (ball_subset_ball (by linarith)).trans hrI
  · have h1 : χ =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds ht] with s hs
      exact χ.one_of_mem_closedBall (ball_subset_closedBall hs)
    beta_reduce
    rw [h1.deriv_eq, h1.eq_of_nhds, deriv_const, zero_smul, add_zero, one_smul]
  · simp [χ.one_of_mem_closedBall (ball_subset_closedBall ht)]

variable [CompleteSpace H]

/-- **A weaker norm** in which solutions have derivatives. -/
private theorem exists_hasDerivAt_clm {f v : ℝ → H} (hf : Continuous f) (hv : Continuous v)
    (hs : IsSolution b lam f v) : ∃ (R : H →L[ℝ] H) (ρ : ι → ℝ) (p : ℝ → H),
      (∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) ∧ (∀ k, 1 ≤ |ρ k| * (1 + |lam k|) ^ 1) ∧ Continuous p ∧
        ∀ {K : Set ℝ}, IsCompact K → ∀ {ε : ℝ}, 0 < ε → ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ s ∈ K,
          ‖R (quotient v h s) - p s‖ ≤ ε := by
  have h0 (k : ι) : 0 < 1 + |lam k| := by positivity
  obtain ⟨R, hR⟩ := exists_clm_diagonal b (q := fun k => (1 + |lam k|)⁻¹) zero_le_one fun k => by
    rw [abs_of_pos (inv_pos.2 (h0 k))]
    exact inv_le_one_of_one_le₀ (by linarith [abs_nonneg (lam k)])
  obtain ⟨Q, hQ⟩ := exists_clm_diagonal b (q := fun k => (1 + |lam k|)⁻¹ * lam k) zero_le_one
    fun k => by
      rw [abs_mul, abs_of_pos (inv_pos.2 (h0 k)), inv_mul_le_one₀ (h0 k)]
      linarith
  have hp : Continuous fun t => R (f t) - Q (v t) := by fun_prop
  have hd (t : ℝ) : HasDerivAt (fun t => R (v t)) (R (f t) - Q (v t)) t :=
    hasDerivAt_of_forall_inner (b := b) hp (fun k t => by
      simp only [hR, inner_sub_right, hQ]
      exact ((hs k t).const_mul _).congr_deriv (by ring)) t
  have hd1 : ContDiff ℝ 1 fun t => R (v t) := contDiff_one_iff_deriv.2
    ⟨fun t => (hd t).differentiableAt, by rwa [funext fun t => (hd t).deriv]⟩
  refine ⟨R, _, _, hR, fun k => ?_, hp, fun hK ε hε => ?_⟩
  · rw [abs_of_pos (inv_pos.2 (h0 k)), pow_one, inv_mul_cancel₀ (h0 k).ne']
  · filter_upwards [(eventually_norm_quotient_sub_le isOpen_univ hd1.contDiffOn continuous_id'
      (fun _ _ => mem_univ _) hK hε).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with h h1 h2 s hsK
    have h3 : quotient (fun t : ℝ => t) h s = 1 := by
      rw [quotient, add_sub_cancel_left, smul_eq_mul, inv_mul_cancel₀ h2]
    have h4 := h1 s hsK
    rw [h3, norm_one, mul_one, fderiv_apply_one_eq_deriv, (hd s).deriv] at h4
    rwa [quotient, map_smul, map_sub]

section Quotients

variable {F : ℝ × H → H} {W : Set (ℝ × H)} (hW : IsOpen W) (hF : ContDiffOn ℝ 1 F W) {f v : ℝ → H}
  (hf : Continuous f) (hv : Continuous v) {I : Set ℝ} (hI : IsOpen I) (hvW : ∀ t ∈ I, (t, v t) ∈ W)
  (hfF : ∀ t ∈ I, f t = F (t, v t)) {K : Set ℝ} (hKI : K ⊆ I) (hK : IsCompact K)

include hW hF hv hI hvW hfF hKI hK

omit [CompleteSpace H] in
/-- The difference quotients of the right side. -/
private theorem eventually_quotient {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ s ∈ K, ‖quotient f h s -
      fderiv ℝ F (s, v s) (1, quotient v h s)‖ ≤ ε * (1 + ‖quotient v h s‖) := by
  have h0 : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ s ∈ K, s + h ∈ I := by
    refine hK.eventually_forall_of_forall_eventually fun s hs => ?_
    have h1 : Continuous fun z : ℝ × ℝ => z.2 + z.1 := by fun_prop
    exact h1.continuousAt.preimage_mem_nhds (hI.mem_nhds (by simpa using hKI hs))
  filter_upwards [(eventually_norm_quotient_sub_le hW hF (u := fun t => (t, v t)) (by fun_prop)
    (fun t ht => hvW t (hKI ht)) hK hε).filter_mono nhdsWithin_le_nhds, nhdsWithin_le_nhds h0,
    self_mem_nhdsWithin] with h h1 h0 h2 s hsK
  have h3 : quotient (fun t => (t, v t)) h s = (1, quotient v h s) := by
    refine Prod.ext ?_ rfl
    show h⁻¹ • (s + h - s) = 1
    rw [add_sub_cancel_left, smul_eq_mul, inv_mul_cancel₀ h2]
  have h4 := h1 s hsK
  have h5 : quotient (fun t => F (t, v t)) h s = quotient f h s := by
    rw [quotient, quotient, hfF _ (h0 s hsK), hfF _ (hKI hsK)]
  rw [h3, h5] at h4
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
  rw [Prod.norm_mk, norm_one]
  exact max_le (by linarith [norm_nonneg (quotient v h s)]) (by linarith)

variable (hs : IsSolution b lam f v)

include hf hs

/-- The difference quotients of a solution are bounded. -/
private theorem exists_norm_quotient_le :
    ∃ L, ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ s ∈ K, ‖quotient v h s‖ ≤ L := by
  obtain ⟨R, ρ, p, hR, hρ, hp, hRp⟩ := exists_hasDerivAt_clm hf hv hs
  obtain ⟨d, hd, hdI⟩ := hK.exists_cthickening_subset_open hI hKI
  have hK' : IsCompact (cthickening d K) := hK.cthickening
  obtain ⟨a, ha⟩ := hK'.exists_bound_of_continuousOn ((hF.continuousOn_fderiv_of_isOpen hW
    le_rfl).comp (f := fun t => (t, v t)) (by fun_prop) fun t ht => hvW t (hdI ht))
  obtain ⟨P, hP⟩ := hK'.exists_bound_of_continuousOn hp.continuousOn
  obtain ⟨C, hC⟩ := exists_norm_le_of_diagonal hR one_pos hρ (a + 1) hd
  refine ⟨C * (P + 1 + (a + 1)), ?_⟩
  filter_upwards [eventually_quotient hW hF hv hI hvW hfF hdI hK' one_pos, hRp hK' one_pos]
    with h h1 h2 s hsK
  have h3 {s' : ℝ} (hs' : |s' - s| ≤ d) : s' ∈ cthickening d K :=
    mem_cthickening_of_dist_le s' s d K hsK hs'
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha s (h3 (by simpa using hd.le)))
  refine hC _ _ (continuous_quotient hf h) (continuous_quotient hv h) (isSolution_quotient hs h)
    s _ _ (by positivity) (fun s' hs' => ?_) fun s' hs' => ?_
  · have h4 := h1 s' (h3 hs')
    have h5 := (fderiv ℝ F (s', v s')).le_of_opNorm_le (ha s' (h3 hs')) (1, quotient v h s')
    have h6 := norm_sub_norm_le (quotient f h s') (fderiv ℝ F (s', v s') (1, quotient v h s'))
    have h7 : ‖((1 : ℝ), quotient v h s')‖ ≤ 1 + ‖quotient v h s'‖ := by
      rw [Prod.norm_mk, norm_one]
      exact max_le (by linarith [norm_nonneg (quotient v h s')]) (by linarith)
    linarith [mul_le_mul_of_nonneg_left h7 ha0]
  · have h4 := h2 s' (h3 hs')
    have h5 := hP s' (h3 hs')
    have h6 := norm_sub_norm_le (R (quotient v h s')) (p s')
    linarith

/-- **The difference quotients of a solution converge.** -/
private theorem uniformCauchySeqOn_quotient : UniformCauchySeqOn (quotient v) (𝓝[≠] 0) K := by
  obtain ⟨R, ρ, p, hR, hρ, hp, hRp⟩ := exists_hasDerivAt_clm hf hv hs
  obtain ⟨d, hd, hdI⟩ := hK.exists_cthickening_subset_open hI hKI
  have hK' : IsCompact (cthickening d K) := hK.cthickening
  obtain ⟨a, ha⟩ := hK'.exists_bound_of_continuousOn ((hF.continuousOn_fderiv_of_isOpen hW
    le_rfl).comp (f := fun t => (t, v t)) (by fun_prop) fun t ht => hvW t (hdI ht))
  obtain ⟨L, hL⟩ := exists_norm_quotient_le hW hF hf hv hI hvW hfF hdI hK' hs
  obtain ⟨C, hC⟩ := exists_norm_le_of_diagonal hR one_pos hρ a hd
  intro u hu
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, C * (2 * δ + 2 * δ * (1 + L)) < ε := by
    have h1 : Continuous fun δ : ℝ => C * (2 * δ + 2 * δ * (1 + L)) := by fun_prop
    obtain ⟨δ, h2, h3⟩ := (((h1.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const
      (by simpa using hε) |>.and (self_mem_nhdsWithin (s := Ioi 0))).exists
    exact ⟨δ, h3, h2⟩
  have h1 := (eventually_quotient hW hF hv hI hvW hfF hdI hK' hδ).and ((hRp hK' hδ).and hL)
  filter_upwards [h1.prod_inl _, h1.prod_inr _] with ⟨h, h'⟩ ⟨h2, h3, h4⟩ ⟨h2', h3', h4'⟩ s hsK
  have h5 {s' : ℝ} (hs' : |s' - s| ≤ d) : s' ∈ cthickening d K :=
    mem_cthickening_of_dist_le s' s d K hsK hs'
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (h4 s (h5 (by simpa using hd.le)))
  refine hεu ?_
  rw [dist_eq_norm]
  refine (hC _ _ ((continuous_quotient hf h).sub (continuous_quotient hf h'))
    ((continuous_quotient hv h).sub (continuous_quotient hv h'))
    ((isSolution_quotient hs h).sub (isSolution_quotient hs h')) s _ _
    (show 0 ≤ 2 * δ * (1 + L) by positivity) (fun s' hs' => ?_) fun s' hs' => ?_).trans_lt hδε
  · have h6 := h5 hs'
    set A := fderiv ℝ F (s', v s')
    have h7 : A (1, quotient v h s') - A (1, quotient v h' s') =
        A (0, quotient v h s' - quotient v h' s') := by
      rw [← map_sub, Prod.mk_sub_mk, sub_self]
    have h8 := A.le_of_opNorm_le (ha s' h6) (0, quotient v h s' - quotient v h' s')
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), ← h7] at h8
    have h9 := norm_sub_le_norm_sub_add_norm_sub (quotient f h s') (A (1, quotient v h s'))
      (quotient f h' s')
    have h10 := norm_sub_le_norm_sub_add_norm_sub (A (1, quotient v h s'))
      (A (1, quotient v h' s')) (quotient f h' s')
    have h11 := h2' s' h6
    rw [norm_sub_rev] at h11
    have h12 := mul_le_mul_of_nonneg_left (h4 s' h6) hδ.le
    have h13 := mul_le_mul_of_nonneg_left (h4' s' h6) hδ.le
    have h14 := h2 s' h6
    simp only [Pi.sub_apply]
    linarith
  · have h6 := h5 hs'
    have h7 := norm_sub_le (R (quotient v h s') - p s') (R (quotient v h' s') - p s')
    rw [sub_sub_sub_cancel_right, ← map_sub] at h7
    have h8 := h3 s' h6
    have h9 := h3' s' h6
    simp only [Pi.sub_apply]
    linarith

end Quotients

variable {F : ℝ × H → H} {W : Set (ℝ × H)} (hW : IsOpen W) {v : ℝ → H} {I : Set ℝ} (hI : IsOpen I)
  (hv : ContinuousOn v I) (hvW : ∀ t ∈ I, (t, v t) ∈ W)

include hW hI hv hvW

/-- **The derivative of a solution** solves the linearised equation. -/
theorem exists_hasDerivAt_of_isSolution (hF : ContDiffOn ℝ 1 F W) (hs : ∀ k, ∀ t ∈ I,
    HasDerivAt (fun t => ⟪b k, v t⟫) (⟪b k, F (t, v t)⟫ - lam k * ⟪b k, v t⟫) t) :
    ∃ w : ℝ → H, ContinuousOn w I ∧ (∀ t ∈ I, HasDerivAt v (w t) t) ∧ ∀ k, ∀ t ∈ I,
      HasDerivAt (fun t => ⟪b k, w t⟫)
        (⟪b k, fderiv ℝ F (t, v t) (1, w t)⟫ - lam k * ⟪b k, w t⟫) t := by
  have hc : ContinuousOn (fun t => F (t, v t)) I :=
    hF.continuousOn.comp (continuousOn_id.prodMk hv) hvW
  have h1 {t : ℝ} (ht : t ∈ I) : DifferentiableAt ℝ v t ∧ ContinuousAt (deriv v) t := by
    obtain ⟨g, w, hg, hw, hgw, V, hVI, hV, htV, hgV, hwV⟩ := exists_isSolution_eqOn hI hc hv hs ht
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV t htV
    have h1 := uniformCauchySeqOn_quotient hW hF hg hw hV (fun s hs => by
      rw [hwV hs]
      exact hvW s (hVI hs)) (fun s hs => by rw [hgV hs, hwV hs])
      ((closedBall_subset_ball (half_lt_self hr)).trans hrV) (isCompact_closedBall t (r / 2)) hgw
    have hd {s : ℝ} (hs : s ∈ closedBall t (r / 2)) : HasDerivAt w (deriv w s) s := by
      obtain ⟨x, hx⟩ := cauchy_map_iff_exists_tendsto.1 (h1.cauchy_map hs)
      exact (hasDerivAt_iff_tendsto_slope_zero.2 hx).differentiableAt.hasDerivAt
    have h2 {s : ℝ} (hs : s ∈ V) : w =ᶠ[𝓝 s] v := hwV.eventuallyEq_of_mem (hV.mem_nhds hs)
    refine ⟨((h2 htV).differentiableAt_iff).1 (hd (mem_closedBall_self
      (half_pos hr).le)).differentiableAt, ?_⟩
    refine ContinuousAt.congr ?_ (Filter.mem_of_superset (hV.mem_nhds htV) fun s hs =>
      (h2 hs).deriv_eq)
    exact ((h1.tendstoUniformlyOn_of_tendsto fun s hs =>
      hasDerivAt_iff_tendsto_slope_zero.1 (hd hs)).continuousOn (Eventually.frequently
        (.of_forall fun h => (continuous_quotient hw h).continuousOn))).continuousAt
          (closedBall_mem_nhds t (half_pos hr))
  refine ⟨deriv v, fun t ht => (h1 ht).2.continuousWithinAt, fun t ht => (h1 ht).1.hasDerivAt,
    fun k t ht => ?_⟩
  have h2 {t : ℝ} (ht : t ∈ I) : ⟪b k, deriv v t⟫ = ⟪b k, F (t, v t)⟫ - lam k * ⟪b k, v t⟫ :=
    ((innerSL ℝ (b k)).hasFDerivAt.comp_hasDerivAt t (h1 ht).1.hasDerivAt).unique (hs k t ht)
  have h3 : HasDerivAt (fun t => F (t, v t)) (fderiv ℝ F (t, v t) (1, deriv v t)) t :=
    ((hF.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds (hvW t ht))).hasFDerivAt
      |>.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (h1 ht).1.hasDerivAt)
  refine (((innerSL ℝ (b k)).hasFDerivAt.comp_hasDerivAt t h3).sub
    ((hs k t ht).const_mul (lam k))).congr_of_eventuallyEq ?_ |>.congr_deriv (by rw [← h2 ht]; rfl)
  filter_upwards [hI.mem_nhds ht] with s hs using h2 hs

/-- **Solutions are smooth in the time**, as often as the equation. -/
theorem contDiffOn_of_isSolution {n : ℕ∞} (hF : ContDiffOn ℝ n F W) (hs : ∀ k, ∀ t ∈ I,
    HasDerivAt (fun t => ⟪b k, v t⟫) (⟪b k, F (t, v t)⟫ - lam k * ⟪b k, v t⟫) t) :
    ContDiffOn ℝ n v I := by
  refine contDiffOn_iff_forall_nat_le.2 fun m hm => ?_
  replace hF : ContDiffOn ℝ m F W := hF.of_le (by exact_mod_cast hm)
  clear hm
  induction m generalizing F W v with
  | zero => exact contDiffOn_zero.2 hv
  | succ m ih =>
    obtain ⟨w, hw, hd, hws⟩ := exists_hasDerivAt_of_isSolution hW hI hv hvW
      (hF.of_le (by exact_mod_cast m.succ_pos)) hs
    have h1 := ih hW hv hvW hs (hF.of_le (by exact_mod_cast m.le_succ))
    have h2 : ContDiffOn ℝ m (fun p : ℝ × H => fderiv ℝ F (p.1, v p.1) (1, p.2)) (I ×ˢ univ) :=
      ((hF.fderiv_of_isOpen hW le_rfl).comp (contDiffOn_fst.prodMk
        (h1.comp contDiffOn_fst fun p hp => hp.1)) fun p hp => hvW p.1 hp.1).clm_apply
          (contDiffOn_const.prodMk contDiffOn_snd)
    have h3 := ih (hI.prod isOpen_univ) hw (fun t ht => ⟨ht, mem_univ _⟩) hws h2
    exact (contDiffOn_succ_iff_deriv_of_isOpen (n := m) hI).2
      ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, by simp,
        h3.congr fun t ht => (hd t ht).deriv⟩

end SemilinearFlow
