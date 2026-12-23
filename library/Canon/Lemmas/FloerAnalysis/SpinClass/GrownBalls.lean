/-
Diffeomorphisms along a gradient-like field that enlarge sets about its zeros.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.FloerAnalysis.SpinClass.FieldFlows
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Sets that grow along the unstable discs

Let a function increase along a field with a standard zero `q`. Compact sets of points whose
trajectories come from `q` flow back into any neighbourhood of `q` in finite time. So a
diffeomorphism that moves the points along the trajectories takes the neighbourhood to a set that
contains them.

## Main results

* `FloerAnalysis.SpinClass.exists_forall_mem_of_tendsto_atBot`: the time is uniform.
* `FloerAnalysis.SpinClass.exists_diffeomorph_subset_image`: the diffeomorphism.
* `FloerAnalysis.SpinClass.exists_diffeomorph_of_isCompatibleField`: the lower discs of a diagram.
-/

open Filter HeegaardFloer.IsGeneratorSpinClass Manifold Metric Set Topology
open scoped ContDiff Manifold NNReal

noncomputable section

namespace FloerAnalysis.SpinClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {w : ∀ q : M, TangentSpace (𝓡 3) q}
  (hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M))
  {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
  (hpos : ∀ q, w q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (w q)))

include hw hf hpos

/-- Trajectories from a standard zero that have left a neighbourhood have gained height. -/
theorem exists_add_le_of_tendsto_atBot {e : OpenPartialHomeomorph M R3} {ε : Fin 3 → ℝ}
    (he : IsLinearIn w e ε) (hε : ∀ i, ε i = 1 ∨ ε i = -1) {q : M} (hq : q ∈ e.source)
    (hq0 : e q = 0) {O : Set M} (hO : O ∈ 𝓝 q) : ∃ δ > 0, ∀ γ : ℝ → M, IsMIntegralCurve γ w →
      Tendsto γ atBot (𝓝 q) → γ 0 ∉ O → f q + δ ≤ f (γ 0) := by
  have hfm : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) f := hf.mdifferentiable (by simp)
  have hqs : e.symm 0 = q := by rw [← hq0, e.left_inv hq]
  obtain ⟨r, hr, hrt, hrO⟩ : ∃ r, 0 < r ∧ closedBall 0 (2 * r) ⊆ e.target ∧
      ∀ y ∈ closedBall (0 : R3) r, e.symm y ∈ O := by
    have h1 : e.target ∩ e.symm ⁻¹' O ∈ 𝓝 (0 : R3) := by
      refine inter_mem (e.open_target.mem_nhds (hq0 ▸ e.map_source hq)) ?_
      have h2 := e.symm.continuousAt (x := 0) (hq0 ▸ e.map_source hq)
      exact h2.preimage_mem_nhds (by rwa [hqs])
    obtain ⟨r, hr, h2⟩ := nhds_basis_closedBall.mem_iff.1 h1
    exact ⟨r / 2, half_pos hr, fun y hy => (h2 (by simpa [mul_div_cancel₀] using hy)).1,
      fun y hy => (h2 (closedBall_subset_closedBall (half_le_self hr.le) hy)).2⟩
  have hray {y : R3} (hy : ∀ i, ε i = -1 → y i = 0) (t : ℝ) : expDiag ε t y = Real.exp t • y := by
    rw [expDiag_eq_smul (c := 1) fun i => (hε i).imp_right (hy i), one_mul]
  have hlin {γ : ℝ → M} (hγ : IsMIntegralCurve γ w) {T : ℝ} {y : R3}
      (hy : ∀ i, ε i = -1 → y i = 0) (hγy : γ T = e.symm y) {t : ℝ} (hT : T ≤ t)
      (ht : Real.exp (t - T) * ‖y‖ ≤ r) (s : ℝ) (hs : s ≤ t) :
      γ s = e.symm (Real.exp (s - T) • y) := by
    rw [← hray hy]
    refine he.eq_symm hw hγ (a := min s T - 1) (b := t + Real.log 2)
      ⟨by linarith [min_le_right s T], by linarith [Real.log_pos one_lt_two]⟩ hγy
      (fun s' hs' => hrt ?_) s
      ⟨by linarith [min_le_left s T], by linarith [Real.log_pos one_lt_two]⟩
    rw [hray hy, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : Real.exp (s' - T) ≤ Real.exp (t - T) * 2 := by
      refine (Real.exp_le_exp.2 (show s' - T ≤ t - T + Real.log 2 by linarith [hs'.2])).trans_eq ?_
      rw [Real.exp_add, Real.exp_log two_pos]
    calc Real.exp (s' - T) * ‖y‖ ≤ Real.exp (t - T) * 2 * ‖y‖ := by gcongr
      _ ≤ 2 * r := by linarith
  -- the heights on a small sphere
  have hS : IsCompact {y : R3 | ‖y‖ = r ∧ ∀ i, ε i = -1 → y i = 0} := by
    refine (isCompact_sphere (0 : R3) r).of_isClosed_subset ?_ fun y hy => by simpa using hy.1
    refine (isClosed_eq continuous_norm continuous_const).inter ?_
    have h1 : {y : R3 | ∀ i, ε i = -1 → y i = 0} = ⋂ i, ⋂ _ : ε i = -1, {y | y i = 0} := by
      ext y
      simp
    rw [show (fun y : R3 => ∀ i, ε i = -1 → y i = 0) = {y : R3 | ∀ i, ε i = -1 → y i = 0} from rfl,
      h1]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) i).continuous continuous_const
  have hSt : ∀ y ∈ {y : R3 | ‖y‖ = r ∧ ∀ i, ε i = -1 → y i = 0}, y ∈ e.target := fun y hy =>
    hrt (by rw [mem_closedBall_zero_iff, hy.1]; linarith)
  obtain ⟨Θ, -, hΘ0, hΘ, -, -⟩ := exists_flow hw
  obtain ⟨c, hc, hcS⟩ := hS.exists_forall_le' (f := fun y => f (e.symm y)) (a := f q)
    (hf.continuous.comp_continuousOn (e.continuousOn_symm.mono hSt)) fun y hy => by
      have h1 := hlin (hΘ (e.symm y)) (T := 0) hy.2 (hΘ0 _) le_rfl (by simp [hy.1])
      simp only [sub_zero] at h1
      have hne : ∀ t, w (Θ t (e.symm y)) ≠ 0 := fun t h => by
        have h2 := (eq_const_of_zero hw (hΘ _) h (-1)).trans (eq_const_of_zero hw (hΘ _) h 0).symm
        rw [h1 _ (by norm_num), hΘ0] at h2
        have h3 := e.symm.injOn (hrt ?_) (hSt y hy) h2
        · have h4 := congrArg norm h3
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hy.1] at h4
          have h5 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
          nlinarith
        · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hy.1]
          have h5 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
          nlinarith
      have hmono := strictMono_comp hfm hpos (hΘ (e.symm y)) hne
      have hlim : Tendsto (fun t => f (Θ t (e.symm y))) atBot (𝓝 (f q)) := by
        have h2 : Tendsto (fun t : ℝ => f (e.symm (Real.exp t • y))) atBot (𝓝 (f q)) := by
          have h3 : Tendsto (fun t : ℝ => Real.exp t • y) atBot (𝓝 0) := by
            simpa using Real.tendsto_exp_atBot.smul_const y
          have h4 := (e.symm.continuousAt (x := 0) (hq0 ▸ e.map_source hq)).tendsto.comp h3
          rw [hqs] at h4
          exact (hf.continuous.tendsto q).comp h4
        refine h2.congr' ?_
        filter_upwards [eventually_le_atBot 0] with t ht
        rw [h1 t ht]
      have h2 : f q ≤ f (Θ (-1) (e.symm y)) := le_of_tendsto hlim (by
        filter_upwards [eventually_le_atBot (-1)] with t ht
        exact hmono.monotone ht)
      have h3 := hmono (show (-1 : ℝ) < 0 by norm_num)
      simp only [Function.comp_apply, hΘ0] at h3
      exact h2.trans_lt h3
  refine ⟨c - f q, sub_pos.2 hc, fun γ hγ hlim h0 => ?_⟩
  have hne : ∀ t, w (γ t) ≠ 0 := fun t h => h0 (by
    have h1 : γ = fun _ => γ 0 := funext fun s =>
      (eq_const_of_zero hw hγ h s).trans (eq_const_of_zero hw hγ h 0).symm
    rw [h1] at hlim
    rw [tendsto_nhds_unique tendsto_const_nhds hlim]
    exact mem_of_mem_nhds hO)
  have hmono := strictMono_comp hfm hpos hγ hne
  obtain ⟨T, hT0, hT⟩ := exists_ray_atBot he hε hq hq0 hγ hlim
  have hsymm (t : ℝ) (ht : t ≤ T) : γ t = e.symm (Real.exp (t - T) • e (γ T)) := by
    rw [← (hT t ht).2, e.left_inv (hT t ht).1]
  have hy : 0 < ‖e (γ T)‖ := norm_pos_iff.2 fun h => by
    have h1 : f (γ (T - 1)) < f (γ T) := hmono (sub_one_lt T)
    have h2 := hsymm _ (sub_one_lt T).le
    have h3 := hsymm T le_rfl
    rw [h, smul_zero] at h2 h3
    rw [h2, ← h3] at h1
    exact h1.false
  set t₁ : ℝ := T + Real.log (r / ‖e (γ T)‖)
  have ht₁ : Real.exp (t₁ - T) * ‖e (γ T)‖ = r := by
    rw [add_sub_cancel_left, Real.exp_log (div_pos hr hy), div_mul_cancel₀ _ hy.ne']
  have h1 (t : ℝ) (ht : t ≤ t₁) : γ t = e.symm (Real.exp (t - T) • e (γ T)) := by
    obtain h | h := le_total t T
    · exact hsymm t h
    · exact hlin hγ hT0 (by rw [e.left_inv (hT T le_rfl).1]) (h.trans ht) ht₁.le t ht
  have h2 : t₁ ≤ 0 := by
    by_contra! h
    refine h0 (h1 0 h.le ▸ hrO _ ?_)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← ht₁]
    gcongr
  have h3 := hcS (Real.exp (t₁ - T) • e (γ T)) ⟨by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ht₁], fun i hi => by simp [hT0 i hi]⟩
  rw [← h1 t₁ le_rfl] at h3
  have h4 : f (γ t₁) ≤ f (γ 0) := hmono.monotone h2
  linarith

/-- **Back to a standard zero in finite time**: the trajectories of a compact set that come from a
standard zero are near it before some time. -/
theorem exists_forall_mem_of_tendsto_atBot {e : OpenPartialHomeomorph M R3} {ε : Fin 3 → ℝ}
    (he : IsLinearIn w e ε) (hε : ∀ i, ε i = 1 ∨ ε i = -1) {q : M} (hq : q ∈ e.source)
    (hq0 : e q = 0) {C : Set M} (hC : IsCompact C)
    (hCq : ∀ γ : ℝ → M, IsMIntegralCurve γ w → γ 0 ∈ C → Tendsto γ atBot (𝓝 q)) {O : Set M}
    (hO : O ∈ 𝓝 q) :
    ∃ T : ℝ, ∀ γ : ℝ → M, IsMIntegralCurve γ w → γ 0 ∈ C → ∀ t ≤ T, γ t ∈ O := by
  have hfm : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) f := hf.mdifferentiable (by simp)
  obtain ⟨δ, hδ, h1⟩ := exists_add_le_of_tendsto_atBot hw hf hpos he hε hq hq0 hO
  obtain ⟨Θ, hΘs, hΘ0, hΘ, -, hu⟩ := exists_flow hw
  have hmono {γ : ℝ → M} (hγ : IsMIntegralCurve γ w) : Monotone fun t => f (γ t) :=
    monotone_of_deriv_nonneg (fun t => (hasDerivAt_comp hfm hγ t).differentiableAt) fun t => by
      rw [show (fun t => f (γ t)) = f ∘ γ from rfl, (hasDerivAt_comp hfm hγ t).deriv]
      obtain h | h := eq_or_ne (w (γ t)) 0
      · rw [h]
        exact (map_zero _).ge
      · exact (hpos _ h).le
  obtain ⟨n, hn⟩ := hC.elim_directed_cover (fun n : ℕ => {p | f (Θ (-n) p) < f q + δ})
    (fun n => isOpen_lt (hf.continuous.comp (hΘs.continuous.comp
      (continuous_const.prodMk continuous_id))) continuous_const)
    (fun p hp => by
      have h2 := (hf.continuous.tendsto q).comp (hCq _ (hΘ p) (by rwa [hΘ0]))
      obtain ⟨n, hn⟩ := ((h2.comp (tendsto_neg_atTop_atBot.comp
        tendsto_natCast_atTop_atTop)).eventually_lt_const (lt_add_of_pos_right _ hδ)).exists
      exact mem_iUnion.2 ⟨n, hn⟩)
    (Monotone.directed_le fun m n hmn p hp =>
      (hmono (hΘ p) (neg_le_neg (Nat.cast_le.2 hmn))).trans_lt hp)
  refine ⟨-n, fun γ hγ h0 t ht => by_contra fun h => ?_⟩
  have h2 := h1 (fun s => γ (s + t)) (hγ.comp_add t)
    ((hCq γ hγ h0).comp (tendsto_atBot_add_const_right _ t tendsto_id)) (by simpa using h)
  have h3 := hmono hγ ht
  have h4 : f (Θ (-n) (γ 0)) < f q + δ := hn h0
  rw [← hu γ hγ] at h4
  simp only [zero_add] at h2
  linarith

omit hf hpos in
/-- The flow of a multiple of a field runs along the trajectories of the field. -/
theorem exists_flow_smul {χ : M → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ)
    (hχ01 : ∀ p, χ p ∈ Icc 0 1) : ∃ Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, (∀ t p, Ψ (-t) (Ψ t p) = p) ∧
      (∀ t p, χ p = 0 → Ψ t p = p) ∧ ∀ γ : ℝ → M, IsMIntegralCurve γ w → ∃ u : ℝ → ℝ, u 0 = 0 ∧
        (∀ t, HasDerivAt u (χ (γ (u t))) t) ∧ ∀ t, Ψ t (γ 0) = γ (u t) := by
  obtain ⟨Ψ, hΨs, hΨ0, -, hΨa, hΨ⟩ := exists_flow (w := fun q => χ q • w q) (hχ.smul_section hw)
  have hs (t : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (Ψ t) :=
    hΨs.comp (contMDiff_const.prodMk contMDiff_id)
  have hd : Continuous fun q => (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) χ q (w q)) :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous).comp
      ((hχ.continuous_tangentMap (by simp)).comp hw.continuous)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hd.continuousOn
  have hn (t : ℝ) (x : M) : Ψ (-t) (Ψ t x) = x := by rw [← hΨa, neg_add_cancel, hΨ0]
  refine ⟨fun t => ⟨⟨Ψ t, Ψ (-t), hn t, fun x => ?_⟩, hs t, hs (-t)⟩, hn, fun t p hp => ?_,
    fun γ hγ => ?_⟩
  · rw [← hΨa, add_neg_cancel, hΨ0]
  · exact (hΨ (fun _ => p) (isMIntegralCurve_const (by rw [hp, zero_smul])) t).symm
  have h1 (t : ℝ) := hasDerivAt_comp (hχ.mdifferentiable (by simp)) hγ t
  obtain ⟨u, hu0, hu⟩ := SmoothFlow.exists_flow (v := χ ∘ γ) (K := C.toNNReal) (C := 1)
    (lipschitzWith_of_nnnorm_deriv_le (fun t => (h1 t).differentiableAt) fun t => by
      rw [(h1 t).deriv]
      exact NNReal.le_toNNReal_of_coe_le (hC _ (mem_univ _)))
    fun t => by simpa [abs_of_nonneg (hχ01 (γ t)).1] using (hχ01 (γ t)).2
  refine ⟨fun t => u t 0, hu0 0, hu 0, fun t => ?_⟩
  refine (congrArg (Ψ t) ?_).trans (hΨ (fun t => γ (u t 0)) (fun t => ?_) t).symm
  · simp only [hu0]
  · refine ((hγ (u t 0)).comp t (hu 0 t).hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_
    ext
    exact smul_assoc (1 : ℝ) (χ (γ (u t 0))) (w (γ (u t 0)))

/-- **Sets that grow along unstable discs.** Let `χ` be one along the trajectories of the compact
sets `C j` before they arrive, and let these come from standard zeros `q j`. A diffeomorphism that
moves the points along the trajectories, where `χ` is not zero, takes a neighbourhood `O` of the
zeros to a set that contains these trajectories. -/
theorem exists_diffeomorph_subset_image {J : Type*} [Finite J] {q : J → M}
    {e : J → OpenPartialHomeomorph M R3} {ε : J → Fin 3 → ℝ} (he : ∀ j, IsLinearIn w (e j) (ε j))
    (hε : ∀ j i, ε j i = 1 ∨ ε j i = -1) (hq : ∀ j, q j ∈ (e j).source) (hq0 : ∀ j, e j (q j) = 0)
    {C : J → Set M} (hC : ∀ j, IsCompact (C j)) (hCq : ∀ j, ∀ γ : ℝ → M, IsMIntegralCurve γ w →
      γ 0 ∈ C j → Tendsto γ atBot (𝓝 (q j))) {χ : M → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ)
    (hχ01 : ∀ p, χ p ∈ Icc 0 1) (hχ1 : ∀ j, ∀ γ : ℝ → M, IsMIntegralCurve γ w → γ 0 ∈ C j →
      ∀ t ≤ 0, χ (γ t) = 1) {O : Set M} (hO : IsOpen O) (hqO : ∀ j, q j ∈ O) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, (∀ p, χ p = 0 → Φ p = p) ∧
      (∀ γ : ℝ → M, IsMIntegralCurve γ w → range γ ⊆ Φ '' range γ) ∧
      ∀ j, ∀ γ : ℝ → M, IsMIntegralCurve γ w → γ 0 ∈ C j → ∀ t ≤ 0, γ t ∈ Φ '' O := by
  cases nonempty_fintype J
  choose T hT using fun j => exists_forall_mem_of_tendsto_atBot hw hf hpos (he j) (hε j) (hq j)
    (hq0 j) (hC j) (hCq j) (hO.mem_nhds (hqO j))
  obtain ⟨T₀, hT₀, hT₀T⟩ : ∃ T₀ ≤ 0, ∀ j, T₀ ≤ T j :=
    ⟨-∑ j, |T j|, neg_nonpos.2 (Finset.sum_nonneg fun j _ => abs_nonneg _), fun j => neg_le.1 <|
      (neg_le_abs _).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (T j)) (Finset.mem_univ j))⟩
  obtain ⟨Ψ, hΨ, hΨ0, hu⟩ := exists_flow_smul hw hχ hχ01
  refine ⟨Ψ (-T₀), fun p hp => hΨ0 _ p hp, fun γ hγ => ?_, fun j γ hγ h0 t ht => ?_⟩
  · rintro _ ⟨s, rfl⟩
    obtain ⟨u, -, -, h1⟩ := hu _ (hγ.comp_add s)
    exact ⟨_, ⟨_, (h1 T₀).symm⟩, by simpa using hΨ T₀ (γ (0 + s))⟩
  obtain ⟨u, hu0, hud, h1⟩ := hu _ (hγ.comp_add t)
  have hmono : Monotone u :=
    monotone_of_deriv_nonneg (fun s => (hud s).differentiableAt) fun s => by
      rw [(hud s).deriv]
      exact (hχ01 _).1
  have h2 : u T₀ = T₀ := by
    have h3 := constant_of_has_deriv_right_zero (f := fun s => u s - s) (a := T₀) (b := 0)
      (fun s _ => ((hud s).continuousAt.sub continuousAt_id).continuousWithinAt) (fun s hs => by
        have h3 := (hud s).sub (hasDerivAt_id s)
        have h4 := hmono hs.2.le
        rw [hu0] at h4
        have h5 : χ ((γ ∘ fun s => s + t) (u s)) = 1 := hχ1 j γ hγ h0 _ (by linarith)
        rw [h5, sub_self] at h3
        exact h3.hasDerivWithinAt) 0 ⟨hT₀, le_rfl⟩
    simp only [hu0] at h3
    linarith
  refine ⟨Ψ T₀ (γ (0 + t)), ?_, by simpa using hΨ T₀ (γ (0 + t))⟩
  have h3 := h1 T₀
  simp only [Function.comp_apply, h2] at h3
  rw [h3]
  exact hT j γ hγ h0 _ (by linarith [hT₀T j])

omit hw in
/-- **Sets that grow along the lower discs** of a diagram: the compact sets `C i` consist of points
whose trajectories run through the lower circle with the number `i`. The points of the closed set
`D` stay where they are, if these trajectories keep away from it. -/
theorem exists_diffeomorph_of_isCompatibleField {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} (hw : IsCompatibleField H₁ H₂ α β w) {D A : Set M} (hD : IsClosed D)
    (hA : IsClosed A) (hDA : Disjoint D A) {C : Fin g → Set M} (hC : ∀ i, IsCompact (C i))
    (hCα : ∀ i, ∀ γ : ℝ → M, IsMIntegralCurve γ w → γ 0 ∈ C i →
      (∃ t, γ t ∈ range (α i)) ∧ ∀ t ≤ 0, γ t ∈ A) {O : Set M} (hO : IsOpen O)
    (hOα : ∀ i, ∃ γ : ℝ → M, IsMIntegralCurve γ w ∧ γ 0 ∈ range (α i) ∧ closure (range γ) ⊆ O) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, (∀ p ∈ D, Φ p = p) ∧
      (∀ γ : ℝ → M, IsMIntegralCurve γ w → range γ ⊆ Φ '' range γ) ∧
      ∀ i, ∀ γ : ℝ → M, IsMIntegralCurve γ w → γ 0 ∈ C i → ∀ t ≤ 0, γ t ∈ Φ '' O := by
  obtain ⟨hwc, -, -, q, -, -, -, -, -, -, -, -, -, -, ⟨-, h1, -, -⟩, -, -, -, hα, -⟩ := hw
  choose e hqe he0 he using fun i => exists_isLinearIn (h1 i)
  have hlim (i : Fin g) {γ : ℝ → M} (hγ : IsMIntegralCurve γ w) {t : ℝ} (ht : γ t ∈ range (α i)) :
      Tendsto γ atBot (𝓝 (q i)) := by
    rw [hα] at ht
    obtain ⟨-, γ', hγ', h0, h⟩ := ht
    have h2 := SpinBalls.curve_eq hwc hγ' (hγ.comp_add t) (by simpa using h0)
    have h3 := h.comp (tendsto_atBot_add_const_right _ (-t) tendsto_id)
    rw [h2] at h3
    simpa [Function.comp_def] using h3
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) hD hA hDA
  obtain ⟨Φ, hΦ, hΦγ, hΦC⟩ := exists_diffeomorph_subset_image hwc hf hpos he
    (fun i k => by split_ifs <;> simp) hqe he0 hC
    (fun i γ hγ h0 => hlim i hγ (hCα i γ hγ h0).1.choose_spec) χ.contMDiff hχ
    (fun i γ hγ h0 t ht => hχ1 ((hCα i γ hγ h0).2 t ht)) hO fun i => by
      obtain ⟨γ, hγ, h0, h⟩ := hOα i
      exact h (mem_closure_of_tendsto (hlim i hγ h0) (Eventually.of_forall mem_range_self))
  exact ⟨Φ, fun p hp => hΦ p (hχ0 hp), hΦγ, hΦC⟩

end FloerAnalysis.SpinClass
