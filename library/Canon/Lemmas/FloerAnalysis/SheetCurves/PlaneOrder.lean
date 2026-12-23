/-
Orders of zeros of holomorphic functions of two variables.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CommonZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Orders along a line

If two holomorphic functions of two variables have the same orders in the second one, off a line,
their orders in the first one differ only by the order to which they vanish on this line.

## Main results

* `FloerAnalysis.norm_le_of_analyticOrderAt_le`: bounds from a comparison of the zeros.
* `FloerAnalysis.exists_analyticOrderAt_eq_add`: orders along a line.
-/

open Filter Metric Set Topology

noncomputable section

namespace FloerAnalysis

/-- If the zeros of `B` are also zeros of `A`, with orders at least as large, and `A` is bounded by
a multiple of `B` on a circle, it is bounded by the same multiple at the centre. -/
theorem norm_le_of_analyticOrderAt_le {A B : ℂ → ℂ} {w₀ : ℂ} {r C : ℝ} (hr : 0 < r)
    (hA : AnalyticOnNhd ℂ A (closedBall w₀ r)) (hB : AnalyticOnNhd ℂ B (closedBall w₀ r))
    (hAB : ∀ w ∈ ball w₀ r, analyticOrderAt B w ≤ analyticOrderAt A w)
    (hC : ∀ w ∈ sphere w₀ r, B w ≠ 0 ∧ ‖A w‖ ≤ C * ‖B w‖) : ‖A w₀‖ ≤ C * ‖B w₀‖ := by
  have hm : MeromorphicOn (A / B) (closedBall w₀ r) := fun w hw =>
    (hA w hw).meromorphicAt.div (hB w hw).meromorphicAt
  set g := toMeromorphicNFOn (A / B) (closedBall w₀ r)
  have hBt (w) (hw : w ∈ closedBall w₀ r) : analyticOrderAt B w ≠ ⊤ := by
    obtain ⟨w₁, hw₁⟩ := NormedSpace.sphere_nonempty (x := w₀).2 hr.le
    refine hB.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall _ _).isPreconnected
      (sphere_subset_closedBall hw₁) hw ?_
    rw [((hB _ (sphere_subset_closedBall hw₁)).analyticOrderAt_eq_zero).2 (hC _ hw₁).1]
    exact ENat.zero_ne_top
  have hg (w) (hw : w ∈ closedBall w₀ r) : AnalyticAt ℂ g w := by
    refine (meromorphicNFOn_toMeromorphicNFOn _ _ hw).meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_
    rw [meromorphicOrderAt_toMeromorphicNFOn hm hw, meromorphicOrderAt_div
      (hA w hw).meromorphicAt (hB w hw).meromorphicAt, (hA w hw).meromorphicOrderAt_eq,
      (hB w hw).meromorphicOrderAt_eq]
    have h1 : analyticOrderAt B w ≤ analyticOrderAt A w := by
      by_cases h2 : w ∈ ball w₀ r
      · exact hAB w h2
      · rw [(hB w hw).analyticOrderAt_eq_zero.2 (hC w ?_).1]
        · exact zero_le
        · exact le_antisymm hw (not_lt.1 h2)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hBt w hw)
    rw [← hn] at h1 ⊢
    obtain h3 | h3 := eq_or_ne (analyticOrderAt A w) ⊤
    · rw [h3]
      exact le_top
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 h3
      rw [← hk] at h1 ⊢
      have h4 : (n : ℤ) ≤ k := by exact_mod_cast h1
      exact WithTop.coe_le_coe.2 (sub_nonneg.2 h4)
  have hmul (w) (hw : w ∈ closedBall w₀ r) : A w = B w * g w := by
    have h1 : ∀ᶠ z in 𝓝[≠] w, A z = B z * g z := by
      filter_upwards [hm.toMeromorphicNFOn_eq_self_on_nhdsNE hw,
        (hB w hw).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h =>
          hBt w hw (analyticOrderAt_eq_top.2 h)] with z h2 h3
      rw [show g z = _ from h2, Pi.div_apply, mul_div_cancel₀ _ h3]
    exact tendsto_nhds_unique (((hA w hw).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      h1) (((hB w hw).continuousAt.mul (hg w hw).continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
  have hw₀ := mem_closedBall_self (x := w₀) hr.le
  rw [hmul w₀ hw₀, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (DifferentiableOn.diffContOnCl fun w hw => (hg w ?_).differentiableAt.differentiableWithinAt)
    (fun w hw => ?_) (subset_closure (mem_ball_self hr))
  · rwa [closure_ball _ hr.ne'] at hw
  · rw [frontier_ball _ hr.ne'] at hw
    have h1 := hmul w (sphere_subset_closedBall hw)
    have h2 := (hC w hw).2
    rw [h1, norm_mul, mul_comm] at h2
    exact le_of_mul_le_mul_right h2 (norm_pos_iff.2 (hC w hw).1)

/-- A holomorphic function that is bounded by a multiple of another one near a point vanishes there
at least to the same order. -/
theorem analyticOrderAt_le_of_norm_le {a b : ℂ → ℂ} {s₀ : ℂ} {C : ℝ} (ha : AnalyticAt ℂ a s₀)
    (hb : AnalyticAt ℂ b s₀) (h : ∀ᶠ s in 𝓝[≠] s₀, ‖a s‖ ≤ C * ‖b s‖) :
    analyticOrderAt b s₀ ≤ analyticOrderAt a s₀ := by
  obtain h1 | h1 := eq_or_ne (analyticOrderAt a s₀) ⊤
  · exact h1 ▸ le_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h1
  obtain ⟨g, hg, hg0, hag⟩ := ha.analyticOrderAt_eq_natCast.1 hn.symm
  rw [← hn]
  by_contra h2
  obtain ⟨b', hb', hbb'⟩ := (natCast_le_analyticOrderAt hb (n := n + 1)).1 (by
    exact_mod_cast Order.add_one_le_of_lt (not_le.1 h2))
  have h3 : ∀ᶠ s in 𝓝[≠] s₀, ‖g s‖ ≤ C * (‖s - s₀‖ * ‖b' s‖) := by
    filter_upwards [h, hag.filter_mono nhdsWithin_le_nhds, hbb'.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s h3 h4 h5 h6
    have h7 : 0 < ‖s - s₀‖ ^ n := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 h6)) n
    rw [h4, h5, norm_smul, norm_smul, norm_pow, norm_pow, pow_succ] at h3
    refine le_of_mul_le_mul_left (h3.trans_eq ?_) h7
    ring
  have h4 : Tendsto (fun s => C * (‖s - s₀‖ * ‖b' s‖)) (𝓝[≠] s₀) (𝓝 0) := by
    have h5 : ContinuousAt (fun s => C * (‖s - s₀‖ * ‖b' s‖)) s₀ :=
      continuousAt_const.mul ((by fun_prop : ContinuousAt (fun s => ‖s - s₀‖) s₀).mul
        hb'.continuousAt.norm)
    simpa using h5.tendsto.mono_left nhdsWithin_le_nhds
  exact hg0 (norm_le_zero_iff.1 (le_of_tendsto_of_tendsto
    (hg.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds) h4 h3))

/-- If for `s ≠ 0` the zeros of `B` are also zeros of `A`, with orders at least as large, the
function `A` is bounded by a multiple of `B` on the line `w = 0`. -/
theorem exists_norm_le_of_analyticOrderAt_le {A B : ℂ × ℂ → ℂ} {ρ r : ℝ} (hr : 0 < r)
    (hA : DifferentiableOn ℂ A (ball 0 ρ)) (hB : DifferentiableOn ℂ B (ball 0 ρ)) (hrρ : r < ρ)
    (hB0 : ∀ w ∈ sphere (0 : ℂ) r, B (w, 0) ≠ 0) (h : ∀ p ∈ ball (0 : ℂ × ℂ) ρ, p.2 ≠ 0 →
      analyticOrderAt (fun w => B (w, p.2)) p.1 ≤ analyticOrderAt (fun w => A (w, p.2)) p.1) :
    ∃ C, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖A (0, s)‖ ≤ C * ‖B (0, s)‖ := by
  have hmem {w s : ℂ} (hw : ‖w‖ ≤ r) (hs : ‖s‖ < ρ) : (w, s) ∈ ball (0 : ℂ × ℂ) ρ := by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨hw.trans_lt hrρ, hs⟩
  have hρ : ‖(0 : ℂ)‖ < ρ := by simpa using hr.trans hrρ
  have hc {F : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 ρ)) {w : ℂ}
      (hw : w ∈ sphere (0 : ℂ) r) : ContinuousAt F (w, 0) :=
    (hF.differentiableAt (isOpen_ball.mem_nhds
      (hmem (mem_sphere_zero_iff_norm.1 hw).le hρ))).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    (f := fun w => A (w, 0) / B (w, 0)) fun w hw => by
      have h1 : ContinuousAt (fun w : ℂ => (w, (0 : ℂ))) w := by fun_prop
      exact (((hc hA hw).comp_of_eq h1 rfl).div ((hc hB hw).comp_of_eq h1 rfl)
        (hB0 w hw)).continuousWithinAt
  refine ⟨C + 1, ?_⟩
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ w ∈ sphere (0 : ℂ) r,
      B (w, s) ≠ 0 ∧ ‖A (w, s) / B (w, s)‖ < C + 1 := by
    refine (isCompact_sphere (0 : ℂ) r).eventually_forall_of_forall_eventually fun w hw => ?_
    have h2 : Tendsto (fun x : ℂ × ℂ => (x.2, x.1)) (𝓝 ((0 : ℂ), w)) (𝓝 (w, 0)) :=
      continuous_swap.tendsto _
    exact h2.eventually (((hc hB hw).eventually_ne (hB0 w hw)).and
      (((hc hA hw).div (hc hB hw) (hB0 w hw)).norm.eventually_lt continuousAt_const
        ((hC w hw).trans_lt (lt_add_one C))))
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ < ρ :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const hρ
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s h3 h4 h5
  have h6 {F : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 ρ)) :
      AnalyticOnNhd ℂ (fun w => F (w, s)) (closedBall 0 r) := fun w hw =>
    DifferentiableOn.analyticAt (s := (fun w : ℂ => (w, s)) ⁻¹' ball 0 ρ)
      (hF.comp (by fun_prop) fun z hz => hz) ((isOpen_ball.preimage (by fun_prop)).mem_nhds
        (hmem (mem_closedBall_zero_iff.1 hw) h4))
  refine norm_le_of_analyticOrderAt_le hr (h6 hA) (h6 hB)
    (fun w hw => h (w, s) (hmem (mem_ball_zero_iff.1 hw).le h4) h5) fun w hw => ?_
  have h7 := h3 w hw
  rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 h7.1)] at h7
  exact ⟨h7.1, h7.2.le⟩

/-- **Orders along a line.** Let the functions `f` and `H` have the same orders in `w` for `σ ≠ σ₀`,
and let `H` not vanish for `σ = σ₀`. Then the order of `f` in `σ` is that of `H` plus a number `k`,
which is not zero if `f` vanishes for `σ = σ₀`. -/
theorem exists_analyticOrderAt_eq_add {f H : ℂ × ℂ → ℂ} {σ₀ w₀ : ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ f (σ₀, w₀)) (hm : analyticOrderAt (fun σ => f (σ, w₀)) σ₀ = m)
    (hH : AnalyticAt ℂ H (σ₀, w₀)) (hH0 : analyticOrderAt (fun w => H (σ₀, w)) w₀ ≠ ⊤)
    (h : ∀ᶠ x in 𝓝 (σ₀, w₀), x.1 ≠ σ₀ → analyticOrderAt (fun w => f (x.1, w)) x.2 =
      analyticOrderAt (fun w => H (x.1, w)) x.2) :
    ∃ k : ℕ, m = k + analyticOrderAt (fun σ => H (σ, w₀)) σ₀ ∧
      (k = 0 → analyticOrderAt (fun w => f (σ₀, w)) w₀ ≠ ⊤) := by
  have hT : Continuous fun p : ℂ × ℂ => (σ₀ + p.2, w₀ + p.1) := by fun_prop
  have hT0 : (σ₀ + (0 : ℂ × ℂ).2, w₀ + (0 : ℂ × ℂ).1) = (σ₀, w₀) := by simp
  have hTa (p : ℂ × ℂ) : AnalyticAt ℂ (fun p : ℂ × ℂ => (σ₀ + p.2, w₀ + p.1)) p :=
    (analyticAt_const.add analyticAt_snd).prod (analyticAt_const.add analyticAt_fst)
  have hsh (g : ℂ → ℂ) (c z : ℂ) :
      analyticOrderAt (fun z => g (c + z)) z = analyticOrderAt g (c + z) :=
    analyticOrderAt_comp_of_deriv_ne_zero (f := g) (g := fun z => c + z) (by fun_prop) (by simp)
  let q : ℂ × ℂ → ℂ := fun p => f (σ₀ + p.2, w₀ + p.1)
  let P : ℂ × ℂ → ℂ := fun p => H (σ₀ + p.2, w₀ + p.1)
  obtain ⟨ρ, hρ, hU⟩ := Metric.eventually_nhds_iff_ball.1 ((hT.tendsto' 0 _ hT0).eventually
    (hf.eventually_analyticAt.and (hH.eventually_analyticAt.and h)))
  have hmem (p : ℂ × ℂ) : p ∈ ball (0 : ℂ × ℂ) ρ ↔ ‖p.1‖ < ρ ∧ ‖p.2‖ < ρ := by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
  have hq : DifferentiableOn ℂ q (ball 0 ρ) := fun p hp =>
    ((hU p hp).1.comp_of_eq (hTa p) rfl).differentiableAt.differentiableWithinAt
  have hP : DifferentiableOn ℂ P (ball 0 ρ) := fun p hp =>
    ((hU p hp).2.1.comp_of_eq (hTa p) rfl).differentiableAt.differentiableWithinAt
  obtain ⟨k, q₁, hq₁, ⟨x, hx, hx0⟩, hk⟩ := FurtherTheory.exists_eq_pow_snd_mul isOpen_ball
    (fun p hp => (hmem _).2 ⟨((hmem p).1 hp).1, by simpa using hρ⟩)
    (x₁ := (0 : ℂ)) (mem_ball_self hρ) m hq (by simpa [q, hsh (fun σ => f (σ, w₀))] using hm)
  have ha {F : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 ρ)) {s : ℂ} (hs : ‖s‖ < ρ) :
      AnalyticOnNhd ℂ (fun w => F (w, s)) (ball 0 ρ) :=
    (hF.comp (f := fun w : ℂ => (w, s)) (by fun_prop)
      fun w hw => (hmem _).2 ⟨by simpa using hw, hs⟩).analyticOnNhd isOpen_ball
  have ha' {F : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 ρ)) :
      AnalyticAt ℂ (fun s => F (0, s)) 0 :=
    (hF.comp (f := fun s : ℂ => ((0 : ℂ), s)) (by fun_prop)
      fun s hs => (hmem _).2 ⟨by simpa using hρ, by simpa using hs⟩).analyticAt (ball_mem_nhds 0 hρ)
  have hρ0 : ‖(0 : ℂ)‖ < ρ := by simpa using hρ
  have hq₁0 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), q₁ (w, 0) ≠ 0 := by
    by_contra hcon
    exact hx0 ((ha hq₁ hρ0).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball _ _).isPreconnected (mem_ball_self hρ)
      (by simpa only [not_eventually, not_not] using hcon) (by simpa using ((hmem _).1 hx).1))
  have hP0 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), P (w, 0) ≠ 0 := by
    refine ((ha hP hρ0) 0 (mem_ball_self hρ)).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      fun h1 => hH0 ?_
    have h2 := analyticOrderAt_eq_top.2 h1
    simpa [P, hsh (fun w => H (σ₀, w))] using h2
  obtain ⟨r, hr, hrw⟩ := nhds_basis_closedBall.eventually_iff.1
    ((eventually_nhdsWithin_iff.1 (hq₁0.and hP0)).and (ball_mem_nhds (0 : ℂ) hρ))
  have hrρ : r < ρ := by
    have h1 := (hrw (x := (r : ℂ)) (by simp [abs_of_pos hr])).2
    simpa [abs_of_pos hr] using h1
  have hne {w : ℂ} (hw : w ∈ sphere (0 : ℂ) r) : q₁ (w, 0) ≠ 0 ∧ P (w, 0) ≠ 0 :=
    (hrw (sphere_subset_closedBall hw)).1 (ne_of_mem_sphere hw hr.ne')
  have hord (p) (hp : p ∈ ball (0 : ℂ × ℂ) ρ) (hp2 : p.2 ≠ 0) :
      analyticOrderAt (fun w => q₁ (w, p.2)) p.1 = analyticOrderAt (fun w => P (w, p.2)) p.1 := by
    have h1 := (hU p hp).2.2 (by simpa using hp2)
    rw [← hsh (fun w => f (σ₀ + p.2, w)), ← hsh (fun w => H (σ₀ + p.2, w))] at h1
    have hp' := (hmem p).1 hp
    have h2 : (fun w => q (w, p.2)) =ᶠ[𝓝 p.1] (fun _ => p.2 ^ k) * fun w => q₁ (w, p.2) := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hp'.1] with w hw
      exact hk (w, p.2) ((hmem _).2 ⟨hw, hp'.2⟩)
    have h3 := analyticOrderAt_congr h2
    rw [analyticOrderAt_mul analyticAt_const (ha hq₁ hp'.2 p.1 (mem_ball_zero_iff.2 hp'.1)),
      analyticAt_const.analyticOrderAt_eq_zero.2 (pow_ne_zero k hp2), zero_add] at h3
    exact h3.symm.trans h1
  obtain ⟨C, hC⟩ := exists_norm_le_of_analyticOrderAt_le hr hq₁ hP hrρ (fun w hw => (hne hw).2)
    fun p hp hp2 => (hord p hp hp2).ge
  obtain ⟨C', hC'⟩ := exists_norm_le_of_analyticOrderAt_le hr hP hq₁ hrρ (fun w hw => (hne hw).1)
    fun p hp hp2 => (hord p hp hp2).le
  have h1 : analyticOrderAt (fun s => q₁ (0, s)) 0 = analyticOrderAt (fun σ => H (σ, w₀)) σ₀ := by
    rw [le_antisymm (analyticOrderAt_le_of_norm_le (ha' hP) (ha' hq₁) hC')
      (analyticOrderAt_le_of_norm_le (ha' hq₁) (ha' hP) hC)]
    simpa [P] using hsh (fun σ => H (σ, w₀)) σ₀ 0
  refine ⟨k, ?_, ?_⟩
  · rw [← h1, ← hm]
    have h2 : (fun s => q (0, s)) =ᶠ[𝓝 0] ((· - (0 : ℂ)) ^ k) * fun s => q₁ (0, s) := by
      filter_upwards [ball_mem_nhds 0 hρ] with s hs
      simpa using hk (0, s) ((hmem _).2 ⟨hρ0, by simpa using hs⟩)
    rw [← analyticOrderAt_centeredMonomial (z₀ := (0 : ℂ)) (n := k),
      ← analyticOrderAt_mul (by fun_prop) (ha' hq₁), ← analyticOrderAt_congr h2]
    simpa [q] using (hsh (fun σ => f (σ, w₀)) σ₀ 0).symm
  · rintro rfl h2
    have h3 : ∀ᶠ w in 𝓝 (0 : ℂ), q (w, 0) = 0 := by
      have h4 : Tendsto (fun w : ℂ => w₀ + w) (𝓝 0) (𝓝 w₀) :=
        (by fun_prop : Continuous fun w : ℂ => w₀ + w).tendsto' _ _ (add_zero w₀)
      simpa [q] using h4.eventually (analyticOrderAt_eq_top.1 h2)
    obtain ⟨w, h4, h5, h6⟩ := (hq₁0.and ((h3.and (ball_mem_nhds (0 : ℂ) hρ)).filter_mono
      nhdsWithin_le_nhds)).exists
    refine h4 ?_
    have h7 := hk (w, 0) ((hmem _).2 ⟨by simpa using h6, hρ0⟩)
    rw [pow_zero, one_mul] at h7
    exact h7.symm.trans h5

end FloerAnalysis
