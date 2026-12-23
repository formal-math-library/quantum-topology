/-
Closed curves near the core of a band are graphs.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.FloerAnalysis.ISO.TwoCrossings

/-!
# Nearby curves are graphs

Let `c t` be a smooth family of closed curves whose member at the time `t₀` is, after an increasing
change of parameter that commutes with the period, the graph in a band of a function that is small
with its derivative; the core is the graph of zero.  Then the curves at nearby times are such
graphs too.

## Main results

* `FloerAnalysis.Isotopy.IsSmallGraph G ε γ`: the curve is an `ε`-small graph in the band `G`.
* `FloerAnalysis.Isotopy.IsBand.eventually_graph`: nearby curves are small graphs.
-/

noncomputable section

namespace FloerAnalysis

namespace Isotopy

open Set Function Filter
open scoped Topology Manifold ContDiff Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}

/-- The pairs `(θ, x)` for which some point of the strip within half a period of `θ` is sent to
`x`, as a set of points of the strip. -/
def window (θ : ℝ) : Set (ℝ × ℝ) :=
  {q | |q.2| < 1 ∧ |q.1 - θ| < π}

/-- The point of the window of `θ` over `x`. -/
def windowLift (G : ℝ × ℝ → S) (θ : ℝ) (x : S) : ℝ × ℝ :=
  invFunOn G (window θ) x

/-- The lift in a window is determined by its value. -/
theorem IsBand.windowLift_apply (hG : IsBand G) {θ : ℝ} {q : ℝ × ℝ} (hq : q ∈ window θ) :
    windowLift G θ (G q) = q := by
  have h1 : windowLift G θ (G q) ∈ window θ ∧ G (windowLift G θ (G q)) = G q :=
    ⟨invFunOn_mem ⟨q, hq, rfl⟩, invFunOn_eq ⟨q, hq, rfl⟩⟩
  refine hG.eq_of_abs_lt h1.1.1 hq.1 h1.2 ?_
  calc |(windowLift G θ (G q)).1 - q.1|
      ≤ |(windowLift G θ (G q)).1 - θ| + |θ - q.1| := abs_sub_le _ _ _
    _ < π + π := add_lt_add h1.1.2 (by rw [abs_sub_comm]; exact hq.2)
    _ = 2 * π := by ring

/-- Near a parameter with a point of the band in its window, centred at a continuous function of
the parameter, the lift is smooth and lifts. -/
theorem IsBand.contDiffAt_windowLift (hG : IsBand G) {c : ℝ × ℝ → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ c) {u : ℝ → ℝ} (hu : Continuous u) {z : ℝ × ℝ}
    {q : ℝ × ℝ} (hq : q ∈ window (u z.2)) (hcq : G q = c z) :
    ContDiffAt ℝ ∞ (fun w => windowLift G (u w.2) (c w)) z ∧
      ∀ᶠ w in 𝓝 z, windowLift G (u w.2) (c w) ∈ window (u w.2) ∧
        G (windowLift G (u w.2) (c w)) = c w := by
  have hloc := hG.isLocalDiffeomorphAt q hq.1
  set inv := hloc.localInverse
  have hsrc : c z ∈ inv.source := hcq ▸ hloc.localInverse_mem_source
  have hinv : inv (c z) = q := by
    rw [← hcq]; exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (inv ∘ c) z :=
    (hloc.localInverse_contMDiffOn.contMDiffAt (hloc.localInverse_open_source.mem_nhds hsrc)).comp
      z (hc z)
  have hwin : ∀ᶠ w in 𝓝 z, inv (c w) ∈ window (u w.2) := by
    have h1 : ContinuousAt (fun w => |(inv (c w)).2|) z :=
      (continuous_abs.comp continuous_snd).continuousAt.comp hsm.continuousAt
    have h2 : ContinuousAt (fun w : ℝ × ℝ => |(inv (c w)).1 - u w.2|) z :=
      continuous_abs.continuousAt.comp ((continuous_fst.continuousAt.comp hsm.continuousAt).sub
        (hu.comp continuous_snd).continuousAt)
    exact (h1.eventually_lt continuousAt_const (by rw [hinv]; exact hq.1)).and
      (h2.eventually_lt continuousAt_const (by rw [hinv]; exact hq.2))
  have heq : ∀ᶠ w in 𝓝 z, G (inv (c w)) = c w := by
    filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds
      (hloc.localInverse_open_source.mem_nhds hsrc)] with w hw
    exact hloc.localInverse_right_inv hw
  have hlift : ∀ᶠ w in 𝓝 z, windowLift G (u w.2) (c w) = inv (c w) := by
    filter_upwards [hwin, heq] with w hw hw'
    conv_lhs => rw [← hw']
    exact hG.windowLift_apply hw
  refine ⟨(contMDiffAt_iff_contDiffAt.1 hsm).congr_of_eventuallyEq hlift, ?_⟩
  filter_upwards [hwin, heq, hlift] with w h1 h2 h3
  rw [h3]
  exact ⟨h1, h2⟩

/-- The curve `γ` is, after an increasing change of parameter that commutes with the period, the
graph in the band `G` of a periodic function less than `ε` in value and derivative. -/
def IsSmallGraph (G : ℝ × ℝ → S) (ε : ℝ) (γ : ℝ → S) : Prop :=
  ∃ h g : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ θ, 0 < deriv h θ) ∧ (∀ θ, h (θ + 2 * π) = h θ + 2 * π) ∧
    ContDiff ℝ ∞ g ∧ Periodic g (2 * π) ∧ (∀ θ, |g θ| < ε) ∧ (∀ θ, |deriv g θ| < ε) ∧
    ∀ θ, γ θ = G (h θ, g (h θ))

/-- A continuous change of parameter that commutes with the period is onto. -/
theorem surjective_of_add_period {h : ℝ → ℝ} (hc : Continuous h)
    (hp : ∀ θ, h (θ + 2 * π) = h θ + 2 * π) : Surjective h := by
  intro v
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ, h 0 + k * (2 * π) ≤ v ∧ v ≤ h 0 + (k + 1 : ℤ) * (2 * π) := by
    refine ⟨⌊(v - h 0) / (2 * π)⌋, ?_, ?_⟩
    · linarith [(le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le ((v - h 0) / (2 * π)))]
    · push_cast
      linarith [(div_le_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one ((v - h 0) / (2 * π))).le]
  have hper : Periodic (fun θ => h θ - θ) (2 * π) := fun θ => by
    show h (θ + 2 * π) - (θ + 2 * π) = h θ - θ
    rw [hp]; ring
  have hk0 : ∀ j : ℤ, h (j * (2 * π)) = h 0 + j * (2 * π) := fun j => by
    have := hper.int_mul j 0
    simp only [zero_add] at this
    linarith
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc (a := k * (2 * π)) (b := (k + 1 : ℤ) * (2 * π))
    (by push_cast; linarith [Real.two_pi_pos]) hc.continuousOn
    (show v ∈ Icc _ _ from ⟨(hk0 k).trans_le hk, hk'.trans (hk0 _).ge⟩)
  exact ⟨u, hu⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The core is the small graph of zero. -/
theorem isSmallGraph_core {γ : ℝ → S} {ε : ℝ} (hε : 0 < ε) (h : ∀ θ, γ θ = G (θ, 0)) :
    IsSmallGraph G ε γ :=
  ⟨id, fun _ => 0, contDiff_id, fun θ => by simp, fun θ => rfl, contDiff_const, fun θ => rfl,
    fun θ => by simpa using hε, fun θ => by simpa using hε, h⟩

/-- **Nearby curves are small graphs.** -/
theorem IsBand.eventually_graph (hG : IsBand G) {c : ℝ × ℝ → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ c) (hper : ∀ t θ, c (t, θ + 2 * π) = c (t, θ))
    {t₀ : ℝ} {ε : ℝ} (hε1 : ε ≤ 1) (h0 : IsSmallGraph G ε fun θ => c (t₀, θ)) :
    ∀ᶠ t in 𝓝 t₀, IsSmallGraph G ε fun θ => c (t, θ) := by
  obtain ⟨h₀, g₀, hh₀, hh₀d, hh₀p, hg₀, -, hg₀b, hg₀d, hcg⟩ := h0
  replace hcg : ∀ θ, c (t₀, θ) = G (h₀ θ, g₀ (h₀ θ)) := hcg
  set P : ℝ × ℝ → ℝ × ℝ := fun w => windowLift G (h₀ w.2) (c w)
  set W : Set (ℝ × ℝ) := {w | ∃ q ∈ window (h₀ w.2), G q = c w}
  have hloc : ∀ z q, q ∈ window (h₀ z.2) → G q = c z → ContDiffAt ℝ ∞ P z ∧
      ∀ᶠ w in 𝓝 z, P w ∈ window (h₀ w.2) ∧ G (P w) = c w :=
    fun z q hq hqz => hG.contDiffAt_windowLift hc hh₀.continuous hq hqz
  have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun z ⟨q, hq, hqz⟩ => by
    filter_upwards [(hloc z q hq hqz).2] with w hw
    exact ⟨_, hw.1, hw.2⟩
  have hP : ∀ z ∈ W, ContDiffAt ℝ ∞ P z := fun z ⟨q, hq, hqz⟩ => (hloc z q hq hqz).1
  have hPW : ∀ z ∈ W, P z ∈ window (h₀ z.2) ∧ G (P z) = c z := fun z ⟨q, hq, hqz⟩ =>
    (hloc z q hq hqz).2.self_of_nhds
  have hmem : ∀ θ, ((h₀ θ, g₀ (h₀ θ)) : ℝ × ℝ) ∈ window (h₀ θ) := fun θ =>
    ⟨(hg₀b _).trans_le hε1, by simp [Real.pi_pos]⟩
  have hW0 : ∀ θ, (t₀, θ) ∈ W := fun θ => ⟨_, hmem θ, (hcg θ).symm⟩
  have hP0 : ∀ θ, P (t₀, θ) = (h₀ θ, g₀ (h₀ θ)) := fun θ => by
    show windowLift G (h₀ θ) (c (t₀, θ)) = _
    rw [hcg θ]
    exact hG.windowLift_apply (hmem θ)
  set DP : ℝ × ℝ → ℝ × ℝ := fun z => fderiv ℝ P z (0, 1)
  have hDP : ContinuousOn DP W := fun z hz =>
    (((hP z hz).continuousAt_fderiv (by simp)).clm_apply continuousAt_const).continuousWithinAt
  have hline : ∀ t θ, (t, θ) ∈ W → HasDerivAt (fun s => P (t, s)) (DP (t, θ)) θ := fun t θ h =>
    ((hP _ h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ
      ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))
  have hDP0 : ∀ θ, DP (t₀, θ) = (deriv h₀ θ, deriv g₀ (h₀ θ) * deriv h₀ θ) := fun θ =>
    (hline t₀ θ (hW0 θ)).unique (by
      have e := ((hh₀.differentiable (by simp)) θ).hasDerivAt
      simp only [hP0]
      exact e.prodMk (((hg₀.differentiable (by simp)) _).hasDerivAt.comp θ e))
  have hnear : ∀ᶠ t in 𝓝 t₀, ∀ θ ∈ Icc (0 : ℝ) (2 * π), (t, θ) ∈ W ∧ |(P (t, θ)).2| < ε ∧
      0 < (DP (t, θ)).1 ∧ |(DP (t, θ)).2| < ε * (DP (t, θ)).1 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => ?_
    have hz : W ∈ 𝓝 (t₀, θ) := hW.mem_nhds (hW0 θ)
    have h2 : ContinuousAt (fun z => (DP z).1) (t₀, θ) :=
      continuous_fst.continuousAt.comp (hDP.continuousAt hz)
    have e1 : ∀ᶠ z in 𝓝 (t₀, θ), |(P z).2| < ε :=
      (continuous_abs.continuousAt.comp (continuous_snd.continuousAt.comp
        (hP _ (hW0 θ)).continuousAt)).eventually_lt continuousAt_const
        (by simpa [hP0] using hg₀b (h₀ θ))
    have e2 : ∀ᶠ z in 𝓝 (t₀, θ), 0 < (DP z).1 :=
      continuousAt_const.eventually_lt h2 (by simpa [hDP0] using hh₀d θ)
    have e3 : ∀ᶠ z in 𝓝 (t₀, θ), |(DP z).2| < ε * (DP z).1 :=
      (continuous_abs.continuousAt.comp (continuous_snd.continuousAt.comp
        (hDP.continuousAt hz))).eventually_lt (continuousAt_const.mul h2) (by
          simp only [comp_apply, hDP0, abs_mul, abs_of_pos (hh₀d θ)]
          exact mul_lt_mul_of_pos_right (hg₀d _) (hh₀d θ))
    filter_upwards [hz, e1, e2, e3] with z h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  filter_upwards [hnear] with t ht
  -- all parameters, by periodicity
  have hh₀k : ∀ (k : ℤ) θ, h₀ (θ + k * (2 * π)) = h₀ θ + k * (2 * π) := fun k θ => by
    have := (show Periodic (fun s => h₀ s - s) (2 * π) from fun s => by
      simp [hh₀p s]).int_mul k θ
    linarith
  have hshift : ∀ (k : ℤ) θ, (t, θ) ∈ W →
      (t, θ + k * (2 * π)) ∈ W ∧ P (t, θ + k * (2 * π)) = P (t, θ) + (k * (2 * π), 0) := by
    intro k θ hθ
    obtain ⟨hq, hqc⟩ := hPW _ hθ
    have hq' : P (t, θ) + (k * (2 * π), 0) ∈ window (h₀ (θ + k * (2 * π))) :=
      ⟨by simpa using hq.1, by simpa [hh₀k, add_sub_add_right_eq_sub] using hq.2⟩
    have hc' : c (t, θ + k * (2 * π)) = c (t, θ) :=
      ((show Periodic (fun s => c (t, s)) (2 * π) from fun s => hper t s).int_mul k) θ
    have hG' : G (P (t, θ) + (k * (2 * π), 0)) = c (t, θ + k * (2 * π)) := by
      rw [hc', show P (t, θ) + ((k : ℝ) * (2 * π), (0 : ℝ)) =
        ((P (t, θ)).1 + k * (2 * π), (P (t, θ)).2) from Prod.ext rfl (add_zero _),
        hG.periodic_int]
      exact hqc
    refine ⟨⟨_, hq', hG'⟩, ?_⟩
    show windowLift G _ _ = _
    rw [← hG']
    exact hG.windowLift_apply hq'
  set h : ℝ → ℝ := fun θ => (P (t, θ)).1
  set p₂ : ℝ → ℝ := fun θ => (P (t, θ)).2
  have hall : ∀ θ, (t, θ) ∈ W := fun θ => by
    have h' := (hshift (toIcoDiv Real.two_pi_pos 0 θ) (toIcoMod Real.two_pi_pos 0 θ)
      (ht _ (Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 θ))).1).1
    rwa [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul] at h'
  have hPp : ∀ θ, P (t, θ + 2 * π) = P (t, θ) + (2 * π, 0) := fun θ => by
    simpa using (hshift 1 θ (hall θ)).2
  have hh : ∀ θ, h (θ + 2 * π) = h θ + 2 * π := fun θ => by simp [h, hPp θ]
  have hp₂ : Periodic p₂ (2 * π) := fun θ => by simp [p₂, hPp θ]
  have hPt : ContDiff ℝ ∞ fun θ => P (t, θ) := contDiff_iff_contDiffAt.2 fun θ =>
    (hP _ (hall θ)).comp θ (contDiffAt_const.prodMk contDiffAt_id)
  have hhs : ContDiff ℝ ∞ h := contDiff_fst.comp hPt
  have hhd : ∀ θ, HasDerivAt h (DP (t, θ)).1 θ := fun θ =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ (hline t θ (hall θ))
  have hpd : ∀ θ, HasDerivAt p₂ (DP (t, θ)).2 θ := fun θ =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ (hline t θ (hall θ))
  have hbd : ∀ θ, |p₂ θ| < ε ∧ 0 < deriv h θ ∧ |deriv p₂ θ| < ε * deriv h θ := by
    intro θ
    have hr := ht _ (Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 θ))
    set s := toIcoMod Real.two_pi_pos 0 θ
    have hθ : θ = s + toIcoDiv Real.two_pi_pos 0 θ * (2 * π) := by
      rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
    have hdh : Periodic (deriv h) (2 * π) := fun v => by
      rw [← deriv_comp_add_const h (2 * π) v]
      simp only [hh, deriv_add_const]
    rw [hθ, hp₂.int_mul, (periodic_deriv hp₂).int_mul, hdh.int_mul, (hhd s).deriv, (hpd s).deriv]
    exact ⟨hr.2.1, hr.2.2.1, hr.2.2.2⟩
  have hhp : ∀ θ, 0 < deriv h θ := fun θ => (hbd θ).2.1
  have hmono : StrictMono h := strictMono_of_deriv_pos hhp
  have hsurj : Surjective h := surjective_of_add_period hhs.continuous hh
  set e : ℝ ≃ₜ ℝ := (hmono.orderIsoOfSurjective h hsurj).toHomeomorph
  have he : ∀ θ, e θ = h θ := fun θ => rfl
  have hes : ContDiff ℝ ∞ (e.symm : ℝ → ℝ) :=
    e.contDiff_symm_deriv (f' := deriv h) (fun θ => (hhp θ).ne')
      (fun θ => (hhs.differentiable (by simp) θ).hasDerivAt) hhs
  set g : ℝ → ℝ := fun v => p₂ (e.symm v)
  have hgper : Periodic g (2 * π) := fun v => by
    have : e.symm (v + 2 * π) = e.symm v + 2 * π := by
      apply e.injective
      rw [e.apply_symm_apply, he, hh, ← he, e.apply_symm_apply]
    simp only [g, this, hp₂ (e.symm v)]
  have hcurve : ∀ θ, c (t, θ) = G (h θ, g (h θ)) := fun θ => by
    simp only [g, ← he, e.symm_apply_apply]
    rw [he]
    exact ((hPW _ (hall θ)).2).symm
  refine ⟨h, g, hhs, hhp, hh, (contDiff_snd.comp hPt).comp hes, hgper, fun v => (hbd _).1,
    fun v => ?_, hcurve⟩
  obtain ⟨θ, rfl⟩ := hsurj v
  have hge : g ∘ h = p₂ := funext fun θ => by simp [g, ← he]
  have hd : deriv p₂ θ = deriv g (h θ) * deriv h θ := by
    rw [← hge]
    exact deriv_comp θ ((((contDiff_snd.comp hPt).comp hes).differentiable (by simp)) _)
      ((hhs.differentiable (by simp)) θ)
  have h1 := (hbd θ).2.2
  rw [hd, abs_mul, abs_of_pos (hhp θ)] at h1
  exact lt_of_mul_lt_mul_right h1 (hhp θ).le

end Isotopy

end FloerAnalysis
