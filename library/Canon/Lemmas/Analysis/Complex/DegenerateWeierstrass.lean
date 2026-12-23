/-
Even periodic solutions of Weierstrass' equation with at most one period.
-/
import Canon.Lemmas.Analysis.Complex.CubicODE
import Canon.Lemmas.Analysis.Complex.DegenerateSine
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Weierstrass' equation with at most one period

An even function with one period `ω` (possibly `0`), analytic off `ℤ ω` with double poles there,
whose squared derivative is a cubic in it, is `h⁻² + a` for a degenerate sine `h`: a simple root of
the cubic would be the value at a half period, and there are not three half periods.

## Main results

* `Complex.IsDegenerateWeierstrass.exists_degenerateSine`: the degenerate sine.
-/

noncomputable section

open Filter Topology Set

namespace Complex

/-- A Weierstrass function with at most one period, up to an additive constant: an even function `ψ`
with period `ω` (possibly `0`), analytic off `ℤ ω` with derivative `φ`, with a double pole `u⁻²` at
`0`, whose squared derivative is a cubic polynomial in `ψ` with leading coefficient `4`.  The cubic
may have a quadratic term; adding a constant to `ψ` removes it. -/
structure IsDegenerateWeierstrass (ψ φ : ℂ → ℂ) (ω : ℂ) : Prop where
  hasDerivAt : ∀ u, u ∉ AddSubgroup.zmultiples ω → HasDerivAt ψ (φ u) u
  discrete : ∀ p, ∀ᶠ u in 𝓝[≠] p, u ∉ AddSubgroup.zmultiples ω
  periodic : Function.Periodic ψ ω
  even : ∀ u, ψ (-u) = ψ u
  tendsto : Tendsto (fun t => t ^ 2 * ψ t) (𝓝[≠] 0) (𝓝 1)
  meromorphic : MeromorphicAt ψ 0
  cubic : ∃ P : Polynomial ℂ, P.natDegree = 3 ∧ P.leadingCoeff = 4 ∧
    ∀ u, u ∉ AddSubgroup.zmultiples ω → φ u ^ 2 = P.eval (ψ u)

namespace IsDegenerateWeierstrass

variable {ψ φ : ℂ → ℂ} {ω : ℂ}

theorem isOpen_compl (h : IsDegenerateWeierstrass ψ φ ω) :
    IsOpen ((AddSubgroup.zmultiples ω : Set ℂ)ᶜ) :=
  isOpen_iff_mem_nhds.2 fun p hp => (eventually_nhdsWithin_iff.1 (h.discrete p)).mono fun u hu =>
    (eq_or_ne u p).elim (fun e => e ▸ hp) hu

theorem countable_poles (ω : ℂ) : (AddSubgroup.zmultiples ω : Set ℂ).Countable :=
  countable_range fun n : ℤ => n • ω

theorem analyticAt (h : IsDegenerateWeierstrass ψ φ ω) {u : ℂ}
    (hu : u ∉ AddSubgroup.zmultiples ω) : AnalyticAt ℂ ψ u :=
  (show DifferentiableOn ℂ ψ ((AddSubgroup.zmultiples ω : Set ℂ)ᶜ) from
    fun v hv => (h.hasDerivAt v hv).differentiableAt.differentiableWithinAt).analyticAt
      (h.isOpen_compl.mem_nhds hu)

/-- The function grows at every pole. -/
theorem tendsto_norm_atTop (h : IsDegenerateWeierstrass ψ φ ω) {γ : ℂ}
    (hγ : γ ∈ AddSubgroup.zmultiples ω) :
    Tendsto (fun u => ‖ψ u‖) (𝓝[≠] γ) atTop := by
  have h0 : Tendsto (fun t => ‖ψ t‖) (𝓝[≠] 0) atTop := by
    have h2 : Tendsto (fun t : ℂ => (‖t ^ 2‖)⁻¹) (𝓝[≠] 0) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        _ ?_ ?_)
      · exact ((continuous_pow 2).norm.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact norm_pos_iff.2 (pow_ne_zero 2 ht)
    refine (h2.atTop_mul_pos one_pos (by simpa using h.tendsto.norm)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [norm_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 ht))]
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hγ
  have ht : Tendsto (fun u => u - n • ω) (𝓝[≠] (n • ω)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_sub_right _).tendsto' _ 0 (sub_self _)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact sub_ne_zero.2 hu
  exact (h0.comp ht).congr fun u => by rw [Function.comp_apply, h.periodic.sub_zsmul_eq]

theorem isPreconnected_compl (_h : IsDegenerateWeierstrass ψ φ ω) (c : ℂ) :
    IsPreconnected {u | u ∉ AddSubgroup.zmultiples ω ∧ c + u ∉ AddSubgroup.zmultiples ω} := by
  have := (((countable_poles ω).union ((countable_poles ω).preimage
    (add_right_injective c))).isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  rw [compl_union] at this
  exact this

/-- A simple root of the cubic is the value at the half period. -/
theorem eq_apply_half_period (h : IsDegenerateWeierstrass ψ φ ω) {e a b : ℂ} (ha : e ≠ a)
    (hb : e ≠ b)
    (hode : ∀ u, u ∉ AddSubgroup.zmultiples ω → φ u ^ 2 = 4 * (ψ u - e) * (ψ u - a) * (ψ u - b)) :
    e = ψ (ω / 2) := by
  classical
  set Γ := AddSubgroup.zmultiples ω
  have hne0 : ∀ {γ : ℂ}, γ ∈ Γ → ∀ᶠ u in 𝓝[≠] γ, ψ u ≠ e := fun hγ =>
    ((h.tendsto_norm_atTop hγ).eventually_gt_atTop ‖e‖).mono fun u hu he => by simp [he] at hu
  -- the root is attained
  obtain ⟨c, hc, hce⟩ : ∃ c, c ∉ Γ ∧ ψ c = e := by
    by_contra! hno
    set q : ℂ → ℂ := fun u => if u ∈ Γ then 0 else (ψ u - e)⁻¹ with hq
    have hloc : ∀ u, u ∉ Γ → q =ᶠ[𝓝 u] fun v => (ψ v - e)⁻¹ := fun u hu =>
      eventually_of_mem (h.isOpen_compl.mem_nhds hu) fun v hv => if_neg hv
    have hd : ∀ u, u ∉ Γ → HasDerivAt q (-φ u / (ψ u - e) ^ 2) u := fun u hu =>
      (((h.hasDerivAt u hu).sub_const e).inv (sub_ne_zero.2 (hno u hu))).congr_of_eventuallyEq
        (hloc u hu)
    have hqd : Differentiable ℂ q := fun u => by
      by_cases hu : u ∈ Γ
      · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
          ((h.discrete u).mono fun v hv => (hd v hv).differentiableAt) ?_).differentiableAt
        rw [continuousAt_iff_punctured_nhds, show q u = 0 from if_pos hu,
          tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ (-‖e‖) (h.tendsto_norm_atTop hu)))
        · exact Eventually.of_forall fun v => norm_nonneg _
        · filter_upwards [h.discrete u,
            (h.tendsto_norm_atTop hu).eventually_gt_atTop ‖e‖] with v hv hve
          rw [Function.comp_apply, show q v = (ψ v - e)⁻¹ from if_neg hv, norm_inv]
          exact inv_anti₀ (by linarith) (by linarith [norm_sub_norm_le (ψ v) e])
      · exact (hd u hu).differentiableAt
    set P : Polynomial ℂ := Polynomial.C (4 * (e - a) * (e - b)) * Polynomial.X ^ 3 +
      Polynomial.C (4 * ((e - a) + (e - b))) * Polynomial.X ^ 2 +
        Polynomial.C 4 * Polynomial.X + Polynomial.C 0 with hPdef
    have hP : P.natDegree = 3 := Polynomial.natDegree_cubic
      (by simp [sub_ne_zero.2 ha, sub_ne_zero.2 hb])
    have hon : ∀ u, u ∉ Γ → deriv q u ^ 2 = P.eval (q u) := fun u hu => by
      have h0 : ψ u - e ≠ 0 := sub_ne_zero.2 (hno u hu)
      rw [(hd u hu).deriv, show q u = (ψ u - e)⁻¹ from if_neg hu, div_pow, neg_sq, hode u hu]
      simp [hPdef]
      field_simp
      ring
    have hall : ∀ u, deriv q u ^ 2 = P.eval (q u) := fun u => by
      have hl : Continuous fun u => deriv q u ^ 2 :=
        ((hqd.contDiff (n := 1)).continuous_deriv le_rfl).pow 2
      exact tendsto_nhds_unique (l := 𝓝[≠] u) (hl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (((P.continuous.comp hqd.continuous).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).congr' ((h.discrete u).mono fun v hv => (hon v hv).symm))
    obtain ⟨v, hv, hve⟩ := ((h.discrete 0).and (hne0 (zero_mem Γ))).exists
    have := Complex.eq_const_of_deriv_sq_eq_cubic hqd hP hall v 0
    rw [show q 0 = 0 from if_pos (zero_mem Γ), show q v = _ from if_neg hv, inv_eq_zero] at this
    exact hve (sub_eq_zero.1 this)
  -- the translate by a root
  have hshift : ∀ u, c + u ∉ Γ → HasDerivAt (fun u => ψ (c + u)) (φ (c + u)) u := fun u hu =>
    (h.hasDerivAt (c + u) hu).comp_const_add c u
  set g : ℂ → ℂ := fun u => ψ (c + u) - e with hg
  have hgan : AnalyticAt ℂ g 0 :=
    ((h.analyticAt hc).comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)).sub
      analyticAt_const
  have hgd : ∀ᶠ u in 𝓝 (0 : ℂ), c + u ∉ Γ :=
    ((continuous_const_add c).tendsto' 0 c (add_zero c)).eventually
      (h.isOpen_compl.mem_nhds hc)
  obtain ⟨n, w, hw, hw0, hgw⟩ : ∃ (n : ℕ) (w : ℂ → ℂ), AnalyticAt ℂ w 0 ∧ w 0 ≠ 0 ∧
      ∀ᶠ u in 𝓝 (0 : ℂ), g u = u ^ n * w u := by
    obtain ⟨n, w, hw, hw0, hgw⟩ := hgan.exists_eventuallyEq_pow_smul_nonzero_iff.2 fun hzero => by
      have hconst : EqOn (fun u => ψ u) (fun _ => e) ((AddSubgroup.zmultiples ω : Set ℂ)ᶜ) := by
        refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun u hu => h.analyticAt hu)
          analyticOnNhd_const
          ((countable_poles ω).isPathConnected_compl_of_one_lt_rank
            (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected hc ?_
        have := ((continuous_sub_right c).tendsto' c 0 (sub_self c)).eventually hzero
        filter_upwards [this] with u hu
        simpa [hg, sub_eq_zero] using hu
      obtain ⟨v, hv, hve⟩ := ((h.discrete 0).and (hne0 (zero_mem Γ))).exists
      exact hve (hconst hv)
    exact ⟨n, w, hw, hw0, hgw.mono fun u hu => by simpa using hu⟩
  have hw2 : n = 2 ∧ w 0 = (e - a) * (e - b) := by
    have hn : n ≠ 0 := fun hn => hw0 <| by
      have := hgw.self_of_nhds
      simpa [hn, hg, hce, eq_comm] using this
    have hd : ∀ᶠ u in 𝓝 (0 : ℂ), (u ^ (n - 1) * ((n : ℂ) * w u + u * deriv w u)) ^ 2 =
        4 * (u ^ n * w u) * (u ^ n * w u + (e - a)) * (u ^ n * w u + (e - b)) := by
      filter_upwards [hgd, hgw.eventually_nhds, hw.eventually_analyticAt, hgw] with u hu hgu hwu hge
      have h1 : HasDerivAt g (φ (c + u)) u := (hshift u hu).sub_const e
      have h2 : HasDerivAt g (n * u ^ (n - 1) * w u + u ^ n * deriv w u) u :=
        ((hasDerivAt_pow n u).mul hwu.differentiableAt.hasDerivAt).congr_of_eventuallyEq hgu
      have h3 := hode (c + u) hu
      rw [h1.unique h2, show ψ (c + u) - e = u ^ n * w u from hge,
        show ψ (c + u) - a = u ^ n * w u + (e - a) by rw [← hge, hg]; ring,
        show ψ (c + u) - b = u ^ n * w u + (e - b) by rw [← hge, hg]; ring] at h3
      rw [← h3]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [pow_succ]
      ring
    obtain rfl | hn2 : n = 1 ∨ 2 ≤ n := by omega
    · exfalso
      have := hd.self_of_nhds
      simp [hw0] at this
    have hd' : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ^ (n - 2) * ((n : ℂ) * w u + u * deriv w u) ^ 2 =
        4 * w u * (u ^ n * w u + (e - a)) * (u ^ n * w u + (e - b)) := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hd, self_mem_nhdsWithin]
        with u hu hu0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn2
      refine mul_left_cancel₀ (pow_ne_zero (2 + m) (show u ≠ 0 from hu0)) ?_
      rw [show 2 + m - 1 = m + 1 by omega] at hu
      rw [show 2 + m - 2 = m by omega]
      linear_combination hu
    have hlim : (0 : ℂ) ^ (n - 2) * ((n : ℂ) * w 0 + 0 * deriv w 0) ^ 2 =
        4 * w 0 * ((0 : ℂ) ^ n * w 0 + (e - a)) * ((0 : ℂ) ^ n * w 0 + (e - b)) := by
      have hwd := hw.deriv.continuousAt
      have hwc := hw.continuousAt
      have hL : ContinuousAt (fun u => u ^ (n - 2) * ((n : ℂ) * w u + u * deriv w u) ^ 2) 0 := by
        fun_prop
      have hR : ContinuousAt
          (fun u => 4 * w u * (u ^ n * w u + (e - a)) * (u ^ n * w u + (e - b))) 0 := by
        fun_prop
      exact tendsto_nhds_unique (l := 𝓝[≠] (0 : ℂ)) (hL.tendsto.mono_left nhdsWithin_le_nhds)
        ((hR.tendsto.mono_left nhdsWithin_le_nhds).congr' (hd'.mono fun u hu => hu.symm))
    simp only [zero_pow (show n ≠ 0 from hn), zero_mul, zero_add, add_zero] at hlim
    obtain rfl | hn3 : n = 2 ∨ 3 ≤ n := by omega
    · refine ⟨rfl, mul_left_cancel₀ hw0 ?_⟩
      norm_num at hlim
      linear_combination hlim / 4
    · rw [zero_pow (by omega : n - 2 ≠ 0), zero_mul] at hlim
      simp [hw0, sub_ne_zero.2 ha, sub_ne_zero.2 hb] at hlim
  obtain ⟨rfl, hw0'⟩ := hw2
  set A := (e - a) * (e - b)
  have hA : A ≠ 0 := mul_ne_zero (sub_ne_zero.2 ha) (sub_ne_zero.2 hb)
  set M : ℂ → ℂ := fun u => e + A / g u with hM
  have hMlim : Tendsto (fun t => t ^ 2 * M t) (𝓝[≠] 0) (𝓝 1) := by
    have hc0 : ContinuousAt (fun t => t ^ 2 * e + A / w t) 0 :=
      (by fun_prop : ContinuousAt (fun t : ℂ => t ^ 2 * e) 0).add
        (continuousAt_const.div hw.continuousAt hw0)
    have hval : (0 : ℂ) ^ 2 * e + A / w 0 = 1 := by simp [hw0', hA]
    refine ((hval ▸ hc0.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hgw, self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (hw.continuousAt.eventually_ne hw0)]
        with t ht ht0 htw
    have ht0' : t ≠ 0 := ht0
    simp only [hM, ht]
    field_simp
  have hMode : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      deriv M t ^ 2 = 4 * (M t - e) * (M t - a) * (M t - b) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hgw, self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (hw.continuousAt.eventually_ne hw0),
      eventually_nhdsWithin_of_eventually_nhds hgd] with t ht ht0 htw htc
    have hg0 : g t ≠ 0 := ht ▸ mul_ne_zero (pow_ne_zero 2 ht0) htw
    have hdM : HasDerivAt M _ t :=
      (((hasDerivAt_const t A).div ((hshift t htc).sub_const e) hg0).const_add e)
    rw [hdM.deriv, div_pow, zero_mul, zero_sub, neg_sq, mul_pow, hode (c + t) htc,
      show M t - a = (e - a) + A / g t by rw [hM]; ring,
      show M t - b = (e - b) + A / g t by rw [hM]; ring,
      show M t - e = A / g t by rw [hM]; ring,
      show ψ (c + t) - a = g t + (e - a) by rw [hg]; ring,
      show ψ (c + t) - b = g t + (e - b) by rw [hg]; ring,
      show ψ (c + t) - e = g t from rfl]
    field_simp
    ring
  have hψode : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      deriv ψ t ^ 2 = 4 * (ψ t - e) * (ψ t - a) * (ψ t - b) :=
    (h.discrete 0).mono fun t ht => by rw [(h.hasDerivAt t ht).deriv, hode t ht]
  have hMψ := Complex.eventuallyEq_of_deriv_sq_eq_cubic
    ((MeromorphicAt.const e 0).add ((MeromorphicAt.const A 0).div hgan.meromorphicAt))
    h.meromorphic hMlim h.tendsto hMode hψode
  have hgne : ∀ᶠ u in 𝓝[≠] (0 : ℂ), g u ≠ 0 := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hgw, self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (hw.continuousAt.eventually_ne hw0)]
        with t ht ht0 htw
    exact ht ▸ mul_ne_zero (pow_ne_zero 2 ht0) htw
  have hprod : ∀ u, u ∉ Γ → c + u ∉ Γ → g u * (ψ u - e) = A := fun u hu hcu => by
    obtain ⟨δ, ⟨⟨hδ, hδc⟩, hδg⟩, hδe⟩ := ((((h.discrete 0).and
      (eventually_nhdsWithin_of_eventually_nhds hgd)).and hgne).and
        ((eventually_eventually_nhdsWithin.2 hMψ).and self_mem_nhdsWithin)).exists
    have hev : ∀ᶠ v in 𝓝 δ, M v = ψ v := by
      have := hδe.1
      rwa [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds hδe.2)] at this
    have hgc : ∀ᶠ v in 𝓝 δ, g v ≠ 0 :=
      ((hshift δ hδc).continuousAt.sub continuousAt_const).eventually_ne hδg
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
      (f := fun u => g u * (ψ u - e))
      (g := fun _ => A) (fun v hv => ?_) analyticOnNhd_const (h.isPreconnected_compl c)
      (show δ ∈ _ from ⟨hδ, hδc⟩) ?_ ⟨hu, hcu⟩
    · exact (((h.analyticAt hv.2).comp_of_eq (analyticAt_const.add analyticAt_id) rfl).sub
        analyticAt_const).mul ((h.analyticAt hv.1).sub analyticAt_const)
    · filter_upwards [hev, hgc] with v hv hgv
      rw [← hv, hM]
      field_simp
      ring
  -- the root is the value at the half period
  have h2c : c + c ∈ Γ := by
    by_contra hcc
    have hc' : -c ∉ Γ := fun hh => hc (by simpa using Γ.neg_mem hh)
    have := hprod (-c - c) (fun hh => hcc (by simpa [sub_eq_add_neg] using Γ.neg_mem hh))
      (by simpa using hc')
    simp only [hg, add_sub_cancel] at this
    rw [h.even, hce, sub_self, zero_mul] at this
    exact hA this.symm
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 h2c
  rcases Int.even_or_odd m with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · refine absurd (AddSubgroup.mem_zmultiples_iff.2 ⟨l, ?_⟩) hc
    rw [add_zsmul, ← two_smul ℂ, ← two_smul ℂ] at hm
    exact smul_right_injective ℂ (two_ne_zero) hm
  · rw [← hce, show c = ω / 2 + l • ω by
      rw [zsmul_eq_mul] at hm ⊢
      push_cast at hm
      linear_combination -hm / 2]
    exact h.periodic.zsmul l (ω / 2)

/-- **The degenerate sine**: such a function is `h⁻² + a`, and its poles are the zeros of `h`. -/
theorem exists_degenerateSine (h : IsDegenerateWeierstrass ψ φ ω) :
    ∃ k a : ℂ, (∀ u, u ∈ AddSubgroup.zmultiples ω ↔ degenerateSine k u = 0) ∧
      ∀ u, u ∉ AddSubgroup.zmultiples ω → ψ u = (degenerateSine k u ^ 2)⁻¹ + a := by
  obtain ⟨P, hP, hlead, hode⟩ := h.cubic
  set Γ := AddSubgroup.zmultiples ω
  obtain ⟨e₁, e₂, e₃, hr⟩ : ∃ e₁ e₂ e₃, P.roots = {e₁, e₂, e₃} :=
    Multiset.card_eq_three.1
      (((IsAlgClosed.splits P).natDegree_eq_card_roots).symm.trans hP)
  have heval : ∀ z, P.eval z = 4 * (z - e₁) * (z - e₂) * (z - e₃) := fun z => by
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots, hlead, hr]
    simp
    ring
  obtain ⟨a, b, hab⟩ : ∃ a b, ∀ z, P.eval z = 4 * (z - a) * (z - a) * (z - b) := by
    by_cases h12 : e₁ = e₂
    · exact ⟨e₁, e₃, fun z => by rw [heval, h12]⟩
    by_cases h13 : e₁ = e₃
    · exact ⟨e₁, e₂, fun z => by rw [heval, h13]; ring⟩
    by_cases h23 : e₂ = e₃
    · exact ⟨e₂, e₁, fun z => by rw [heval, h23]; ring⟩
    exfalso
    have h1 := h.eq_apply_half_period h12 h13 fun u hu => (hode u hu).trans (heval _)
    have h2 := h.eq_apply_half_period (e := e₂) (Ne.symm h12) h23 fun u hu => by
      rw [hode u hu, heval]; ring
    exact h12 (h1.trans h2.symm)
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (a - b) (n := 2) two_pos
  set s := degenerateSine k
  have hs : AnalyticAt ℂ s 0 := (differentiable_degenerateSine k).analyticAt 0
  have hfm : MeromorphicAt (fun t => (s t ^ 2)⁻¹ + a) 0 :=
    (hs.meromorphicAt.pow 2).inv.add (MeromorphicAt.const a 0)
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), s t ≠ 0 := by
    have h1 := (hasDerivAt_degenerateSine k 0).eventually_ne (c := 0)
      (show degenerateCosine k 0 ≠ 0 by simp [degenerateCosine])
    simpa [s] using h1
  have hlim : Tendsto (fun t => t ^ 2 * ((s t ^ 2)⁻¹ + a)) (𝓝[≠] 0) (𝓝 1) := by
    have h1 : Tendsto (fun t => t⁻¹ * s t) (𝓝[≠] 0) (𝓝 1) := by
      simpa [degenerateCosine, s] using
        hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_degenerateSine k 0)
    have h2 : Tendsto (fun t : ℂ => t ^ 2 * a) (𝓝[≠] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun t : ℂ => t ^ 2 * a).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    have h3 := ((h1.inv₀ one_ne_zero).pow 2).add h2
    rw [inv_one, one_pow, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [mul_add, mul_pow, mul_comm]
  have hfode : ∀ᶠ t in 𝓝[≠] (0 : ℂ), deriv (fun t => (s t ^ 2)⁻¹ + a) t ^ 2 =
      4 * ((s t ^ 2)⁻¹ + a - a) * ((s t ^ 2)⁻¹ + a - a) * ((s t ^ 2)⁻¹ + a - b) := by
    filter_upwards [hne] with t ht
    have hd : HasDerivAt (fun t => (s t ^ 2)⁻¹ + a) _ t :=
      (((hasDerivAt_degenerateSine k t).pow 2).inv (pow_ne_zero 2 ht)).add_const a
    rw [hd.deriv]
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, s] at ht ⊢
    field_simp
    linear_combination 4 * degenerateCosine_sq k t + 4 * s t ^ 2 * hk
  have heq := Complex.eventuallyEq_of_deriv_sq_eq_cubic h.meromorphic hfm h.tendsto hlim
    ((h.discrete 0).mono fun t ht => by rw [(h.hasDerivAt t ht).deriv, hode t ht, hab]) hfode
  have hid : ∀ u, u ∉ Γ → (ψ u - a) * s u ^ 2 = 1 := fun u hu => by
    obtain ⟨δ, ⟨hδ, hδs⟩, hδe, hδ0⟩ := (((h.discrete 0).and hne).and
      ((eventually_eventually_nhdsWithin.2 heq).and self_mem_nhdsWithin)).exists
    rw [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds hδ0)] at hδe
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
      (f := fun u => (ψ u - a) * s u ^ 2) (g := fun _ => 1)
      (fun v hv => ((h.analyticAt hv).sub analyticAt_const).mul
        (((differentiable_degenerateSine k).analyticAt v).pow 2)) analyticOnNhd_const
      ((countable_poles ω).isPathConnected_compl_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
      (show δ ∈ _ from hδ) ?_ hu
    filter_upwards [hδe, (hasDerivAt_degenerateSine k δ).continuousAt.eventually_ne hδs]
      with v hv hvs
    rw [hv, add_sub_cancel_right, inv_mul_cancel₀ (pow_ne_zero 2 hvs)]
  refine ⟨k, a, fun u => ⟨fun hu => by_contra fun hsu => ?_, fun hsu => by_contra fun hu => ?_⟩,
    fun u hu => ?_⟩
  · have hc : ContinuousAt (fun v => ‖(s v ^ 2)⁻¹ + a‖) u :=
      ((((differentiable_degenerateSine k).continuous.continuousAt).pow 2).inv₀
        (pow_ne_zero 2 hsu) |>.add continuousAt_const).norm
    refine not_tendsto_atTop_of_tendsto_nhds (hc.tendsto.mono_left nhdsWithin_le_nhds)
      ((h.tendsto_norm_atTop hu).congr' ?_)
    filter_upwards [h.discrete u] with v hv
    rw [← eq_sub_iff_add_eq.1 (inv_eq_of_mul_eq_one_left (hid v hv))]
  · have := hid u hu
    simp [s, hsu] at this
  · rw [← eq_sub_iff_add_eq.1 (inv_eq_of_mul_eq_one_left (hid u hu))]

end IsDegenerateWeierstrass

end Complex
