/-
Smooth families of fixed points.
-/
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# Smooth families of fixed points

If `Φ (x, y)` is smooth near the origin and vanishes there with its derivative, then for each small
`x` there is a unique small `y` with `Φ (x, y) = y`, and it depends smoothly on `x`.

## Main results

* `HolomorphicDisc.exists_smooth_solution`: the implicit function theorem in Banach spaces.
* `HolomorphicDisc.exists_smooth_fixedPoint`: smooth families of fixed points.
* `HolomorphicDisc.exists_periodic_fixedPoint`: the same with a periodic parameter, for all its
  values.
-/

open Metric Set Filter
open scoped ContDiff Topology

namespace HolomorphicDisc

/-- **Smooth families of solutions.** -/
theorem exists_smooth_solution {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] {Φ : X × Y → Z} {r : ℝ} (hr : 0 < r)
    (hΦ : ContDiffOn ℝ ∞ Φ (ball 0 r)) (h0 : Φ 0 = 0)
    (hd : Function.Bijective fun y => fderiv ℝ Φ 0 (0, y)) :
    ∃ ε > 0, ∃ φ : X → Y, ContDiffOn ℝ ∞ φ (ball 0 ε) ∧ φ 0 = 0 ∧
      (∀ x, ‖x‖ < ε → Φ (x, φ x) = 0) ∧
      ∀ x y, ‖x‖ < ε → ‖y‖ < ε → Φ (x, y) = 0 → φ x = y := by
  have hA := hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : X × Y)) |>.prodMk
    ((hΦ.contDiffAt (ball_mem_nhds _ hr)).differentiableAt (by simp)).hasFDerivAt
  set L := (ContinuousLinearMap.fst ℝ X Y).prod (fderiv ℝ Φ 0)
  have hL (q : X × Y) : fderiv ℝ Φ 0 q = fderiv ℝ Φ 0 (q.1, 0) + fderiv ℝ Φ 0 (0, q.2) := by
    rw [← map_add]
    simp
  have hLb : Function.Bijective L := by
    refine ⟨(injective_iff_map_eq_zero L).2 fun q hq => ?_, fun p => ?_⟩
    · have h1 : q.1 = 0 := congrArg Prod.fst hq
      have h2 : fderiv ℝ Φ 0 q = 0 := congrArg Prod.snd hq
      rw [hL, h1, ← Prod.zero_eq_mk, map_zero, zero_add] at h2
      exact Prod.ext h1 (hd.1 (h2.trans (map_zero (fderiv ℝ Φ 0)).symm))
    · obtain ⟨y, hy⟩ := hd.2 (p.2 - fderiv ℝ Φ 0 (p.1, 0))
      refine ⟨(p.1, y), Prod.ext rfl ?_⟩
      show fderiv ℝ Φ 0 (p.1, y) = p.2
      rw [hL, show fderiv ℝ Φ 0 (0, y) = _ from hy, add_sub_cancel]
  obtain ⟨Γ, hΓ0, -, hΓ, -, hΓs⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn isOpen_ball
    (mem_ball_self hr) (contDiffOn_fst.prodMk hΦ) (A := .ofBijective L
      (LinearMap.ker_eq_bot.2 hLb.1) (LinearMap.range_eq_top.2 hLb.2))
    (by rwa [ContinuousLinearEquiv.coe_ofBijective])
  have hΓz : Γ 0 = 0 := by rw [hΓ, h0]; simp
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.isOpen_iff.1 Γ.open_source 0 hΓ0
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.isOpen_iff.1 Γ.open_target 0 (hΓz ▸ Γ.map_source hΓ0)
  have hmem : ∀ x : X, ‖x‖ < min ε₁ ε₂ → (x, (0 : Z)) ∈ Γ.target := fun x hx => h2 (by
    rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg x)]
    exact hx.trans_le (min_le_right _ _))
  have hsymm : ∀ x : X, ‖x‖ < min ε₁ ε₂ → (Γ.symm (x, 0)).1 = x ∧ Φ (Γ.symm (x, 0)) = 0 :=
    fun x hx => by
      have h := (hΓ _).symm.trans (Γ.right_inv (hmem x hx))
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun x => (Γ.symm (x, 0)).2, ?_, ?_, fun x hx => ?_,
    fun x y hx hy hxy => ?_⟩
  · exact contDiff_snd.comp_contDiffOn (hΓs.comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun x hx => hmem x (mem_ball_zero_iff.1 hx))
  · have h := Γ.left_inv hΓ0
    rw [hΓz] at h
    exact congrArg Prod.snd h
  · have h := hsymm x hx
    nth_rw 1 [← h.1]
    exact h.2
  · have h : (x, y) ∈ Γ.source := h1 (by
      rw [mem_ball_zero_iff, Prod.norm_mk]
      exact max_lt (hx.trans_le (min_le_left _ _)) (hy.trans_le (min_le_left _ _)))
    have h3 := Γ.left_inv h
    rw [hΓ, hxy] at h3
    exact congrArg Prod.snd h3

/-- **Smooth families of fixed points.** -/
theorem exists_smooth_fixedPoint {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {Φ : X × Y → Y}
    {r : ℝ} (hr : 0 < r) (hΦ : ContDiffOn ℝ ∞ Φ (ball 0 r)) (h0 : Φ 0 = 0)
    (hd : HasFDerivAt Φ (0 : X × Y →L[ℝ] Y) 0) :
    ∃ ε > 0, ∃ φ : X → Y, ContDiffOn ℝ ∞ φ (ball 0 ε) ∧ φ 0 = 0 ∧
      (∀ x, ‖x‖ < ε → Φ (x, φ x) = φ x) ∧
      ∀ x y, ‖x‖ < ε → ‖y‖ < ε → Φ (x, y) = y → φ x = y := by
  have hd' : fderiv ℝ (fun q : X × Y => q.2 - Φ q) 0 = .snd ℝ X Y :=
    (hasFDerivAt_snd.sub hd).fderiv.trans (sub_zero _)
  obtain ⟨ε, hε, φ, h1, h2, h3, h4⟩ := exists_smooth_solution hr (contDiffOn_snd.sub hΦ)
    (by simp [h0]) (by
      rw [hd']
      exact Function.bijective_id)
  exact ⟨ε, hε, φ, h1, h2, fun x hx => (sub_eq_zero.1 (h3 x hx)).symm, fun x y hx hy h =>
    h4 x y hx hy (sub_eq_zero.2 h.symm)⟩

/-- **Smooth families of fixed points** with a periodic parameter. -/
theorem exists_periodic_fixedPoint {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {Φ : ℝ × X × Y → Y} {r : ℝ} (hr : 0 < r) (hΦ : ContDiffOn ℝ ∞ Φ (univ ×ˢ ball 0 r))
    (hp : ∀ t q, Φ (t + 1, q) = Φ (t, q)) (h0 : ∀ t, Φ (t, 0) = 0)
    (hd : ∀ t, HasFDerivAt (fun q => Φ (t, q)) (0 : X × Y →L[ℝ] Y) 0) :
    ∃ ε > 0, ε ≤ r ∧ ∃ δ > 0, δ ≤ ε ∧ ∃ φ : ℝ × X → Y, ContDiffOn ℝ ∞ φ (univ ×ˢ ball 0 δ) ∧
      (∀ t x, φ (t + 1, x) = φ (t, x)) ∧ ∀ t x, ‖x‖ < δ → ‖φ (t, x)‖ < ε ∧
        Φ (t, x, φ (t, x)) = φ (t, x) ∧ ∀ y, ‖y‖ < ε → Φ (t, x, y) = y → φ (t, x) = y := by
  have hpn : ∀ (n : ℤ) t q, Φ (t - n, q) = Φ (t, q) := fun n t q => by
    have h : Function.Periodic (fun t => Φ (t, q)) 1 := fun t => hp t q
    have h' := h.sub_zsmul_eq n (x := t)
    rwa [zsmul_one] at h'
  -- the local families
  have hloc : ∀ t₀, ∃ ε > 0, ∃ φ : ℝ × X → Y, ContDiffOn ℝ ∞ φ (ball 0 ε) ∧ φ 0 = 0 ∧
      (∀ x, ‖x‖ < ε → Φ (t₀ + x.1, x.2, φ x) = φ x) ∧
      ∀ x y, ‖x‖ < ε → ‖y‖ < ε → Φ (t₀ + x.1, x.2, y) = y → φ x = y := fun t₀ => by
    let c : (ℝ × X) × Y → ℝ × X × Y := fun q => (t₀ + q.1.1, q.1.2, q.2)
    have hc : ContDiff ℝ ∞ c := by fun_prop
    refine exists_smooth_fixedPoint (Φ := fun q => Φ (c q)) hr
      (hΦ.comp hc.contDiffOn fun q hq => ⟨mem_univ _, ?_⟩) ?_ ?_
    · simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, c] at hq ⊢
      exact ⟨hq.1.2, hq.2⟩
    · exact h0 _
    · have h1 : HasFDerivAt Φ (fderiv ℝ Φ (t₀, 0)) (t₀, 0) :=
        ((hΦ.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds
          ⟨mem_univ _, mem_ball_self hr⟩)).differentiableAt (by simp)).hasFDerivAt
      have h2 : ∀ s, fderiv ℝ Φ (t₀, 0) (s, 0) = 0 := fun s => by
        have h3 : HasFDerivAt (fun t : ℝ => Φ (t, 0)) _ t₀ :=
          HasFDerivAt.comp (f := fun t : ℝ => (t, (0 : X × Y))) t₀ h1
            ((hasFDerivAt_id t₀).prodMk (hasFDerivAt_const _ _))
        simp only [h0] at h3
        exact DFunLike.congr_fun (h3.unique (hasFDerivAt_const _ _)) s
      have h4 : ∀ q, fderiv ℝ Φ (t₀, 0) (0, q) = 0 := fun q => by
        have h3 : HasFDerivAt (fun q : X × Y => Φ (t₀, q)) _ 0 :=
          HasFDerivAt.comp (f := fun q : X × Y => (t₀, q)) 0 h1
            ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
        exact DFunLike.congr_fun (h3.unique (hd t₀)) q
      have h5 : fderiv ℝ Φ (t₀, 0) = 0 := ContinuousLinearMap.ext fun q => by
        rw [← Prod.fst_add_snd q, map_add, h2, h4]
        simp
      rw [h5] at h1
      have h6 : c 0 = (t₀, 0) := Prod.ext (add_zero _) rfl
      rw [← h6] at h1
      exact (h1.comp 0 (hc.differentiable (by simp) 0).hasFDerivAt).congr_fderiv (by simp)
  choose ε hε φ hφ hφ0 hφe hφu using hloc
  have hpos : ∀ {P : ℝ → Prop} {b : ℝ}, 0 < b → (∀ᶠ a in 𝓝 0, P a) → ∃ a > 0, a ≤ b ∧ P a := by
    intro P b hb h
    obtain ⟨a, ha, h'⟩ := Metric.eventually_nhds_iff.1 (h.and (gt_mem_nhds hb))
    have h2 := h' (y := a / 2) (by
      rw [dist_zero_right, Real.norm_of_nonneg (half_pos ha).le]
      exact half_lt_self ha)
    exact ⟨a / 2, half_pos ha, h2.2.le, h2.1⟩
  -- a common radius
  obtain ⟨e, he, her, hloc'⟩ : ∃ e > 0, e ≤ r ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∃ ψ : ℝ × X → Y,
      (∀ x, ‖x‖ < e → ContDiffAt ℝ ∞ ψ (t, x)) ∧
      ∀ᶠ t' in 𝓝 t, ∀ x y, ‖x‖ < e → ‖y‖ < e → Φ (t', x, y) = y → ψ (t', x) = y := by
    refine hpos hr (isCompact_Icc.eventually_forall_of_forall_eventually fun t₀ _ => ?_)
    have h1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t₀), z.1 < ε t₀ ∧ |z.2 - t₀| < ε t₀ :=
      (continuous_fst.tendsto' (0, t₀) 0 rfl |>.eventually (gt_mem_nhds (hε t₀))).and
        (Continuous.tendsto' (by fun_prop) (0, t₀) 0 (by simp) |>.eventually
          (gt_mem_nhds (hε t₀)))
    refine h1.mono fun z hz => ⟨fun q => φ t₀ (q.1 - t₀, q.2), fun x hx => ?_, ?_⟩
    · refine ((hφ t₀).contDiffAt (isOpen_ball.mem_nhds (?_ : (z.2 - t₀, x) ∈ ball 0 (ε t₀)))).comp
        (f := fun q : ℝ × X => (q.1 - t₀, q.2)) (z.2, x) (ContDiff.contDiffAt (by fun_prop))
      rw [mem_ball_zero_iff, Prod.norm_mk]
      exact max_lt hz.2 (hx.trans hz.1)
    · have h2 : ∀ᶠ t' in 𝓝 z.2, |t' - t₀| < ε t₀ :=
        (Continuous.tendsto (f := fun t' => |t' - t₀|) (by fun_prop) z.2).eventually
          (gt_mem_nhds hz.2)
      refine h2.mono fun t' ht' x y hx hy hxy => hφu t₀ _ _ ?_ (hy.trans hz.1) ?_
      · rw [Prod.norm_mk]
        exact max_lt ht' (hx.trans hz.1)
      · rwa [add_sub_cancel]
  obtain ⟨δ, hδ, hδe, hex⟩ : ∃ δ > 0, δ ≤ e ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖x‖ < δ →
      ∃ y, ‖y‖ < e ∧ Φ (t, x, y) = y := by
    refine hpos he (isCompact_Icc.eventually_forall_of_forall_eventually fun t₀ _ => ?_)
    have h1 := ((hφ t₀).continuousOn.continuousAt (ball_mem_nhds 0 (hε t₀))).norm
    rw [ContinuousAt, hφ0, norm_zero] at h1
    obtain ⟨a, ha, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (gt_mem_nhds he))
    have h3 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t₀), z.1 < min a (ε t₀) ∧ |z.2 - t₀| < min a (ε t₀) :=
      (continuous_fst.tendsto' (0, t₀) 0 rfl |>.eventually (gt_mem_nhds (lt_min ha (hε t₀)))).and
        (Continuous.tendsto' (by fun_prop) (0, t₀) 0 (by simp) |>.eventually
          (gt_mem_nhds (lt_min ha (hε t₀))))
    refine h3.mono fun z hz x hx => ⟨φ t₀ (z.2 - t₀, x), h2 ?_, ?_⟩
    · rw [dist_zero_right, Prod.norm_mk]
      exact (max_lt hz.2 (hx.trans hz.1)).trans_le (min_le_left _ _)
    · have h4 := hφe t₀ (z.2 - t₀, x) (by
        rw [Prod.norm_mk]
        exact (max_lt hz.2 (hx.trans hz.1)).trans_le (min_le_right _ _))
      rwa [add_sub_cancel] at h4
  have hfr : ∀ t, Int.fract t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  let φ' : ℝ × X → Y := fun q => Classical.epsilon fun y => ‖y‖ < e ∧ Φ (q.1, q.2, y) = y
  have hφ' : ∀ t x, ‖x‖ < δ → ‖φ' (t, x)‖ < e ∧ Φ (t, x, φ' (t, x)) = φ' (t, x) := fun t x hx => by
    refine Classical.epsilon_spec (p := fun y => ‖y‖ < e ∧ Φ (t, x, y) = y) ?_
    obtain ⟨y, hy, h⟩ := hex _ (hfr t) x hx
    exact ⟨y, hy, (hpn ⌊t⌋ t _).symm.trans h⟩
  refine ⟨e, he, her, δ, hδ, hδe, φ', fun q hq => ?_, fun t x => ?_, fun t x hx =>
    ⟨(hφ' t x hx).1, (hφ' t x hx).2, fun y hy hxy => ?_⟩⟩
  · have hq2 := mem_ball_zero_iff.1 hq.2
    obtain ⟨ψ, h1, h2⟩ := hloc' _ (hfr q.1)
    have h3 : Tendsto (fun p : ℝ × X => p.1 - ⌊q.1⌋) (𝓝 q) (𝓝 (Int.fract q.1)) :=
      Continuous.tendsto (by fun_prop) q
    have h4 : ContDiffAt ℝ ∞ (fun p : ℝ × X => ψ (p.1 - ⌊q.1⌋, p.2)) q :=
      (h1 q.2 (hq2.trans_le hδe)).comp (f := fun p : ℝ × X => (p.1 - ⌊q.1⌋, p.2)) q
        (ContDiff.contDiffAt (by fun_prop))
    refine (h4.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [h3.eventually h2, (continuous_snd.norm.tendsto q).eventually
      (gt_mem_nhds hq2)] with p hp1 hp2
    obtain ⟨h5, h6⟩ := hφ' p.1 p.2 hp2
    rw [← hpn ⌊q.1⌋] at h6
    exact (hp1 _ _ (hp2.trans_le hδe) h5 h6).symm
  · simp only [φ', hp]
  · obtain ⟨ψ, -, h⟩ := hloc' _ (hfr t)
    obtain ⟨h1, h2⟩ := hφ' t x hx
    rw [← hpn ⌊t⌋] at h2 hxy
    have hx' := hx.trans_le hδe
    exact (h.self_of_nhds x _ hx' h1 h2).symm.trans (h.self_of_nhds x _ hx' hy hxy)

end HolomorphicDisc
