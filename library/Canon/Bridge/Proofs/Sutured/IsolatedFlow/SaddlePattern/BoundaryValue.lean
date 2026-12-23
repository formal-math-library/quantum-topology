/-
The boundary value of a domain on a sheet along the rim.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.FootSide
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Subdivided
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The boundary value of a domain

A domain has along the rim, where orbits enter, the value at which they enter.  It is locally
constant off the feet of the saddles, zero where `0 ≤ s`, and next to a foot its two values are
those of two quadrants of the saddle.  Since the rim consists of periodic orbits, the jumps at
the feet sum to zero, and without jumps the value is zero as soon as every component of the rim
has a zero of `s`.

## Main definitions

* `Canon.Sutured.SheetFlow.entryValue`, `Canon.Sutured.SheetFlow.HasQuadrants`

## Main results

* `Canon.Sutured.SheetFlow.eventually_entryValue_foot`
* `Canon.Sutured.SheetFlow.sum_jump_eq_zero`
* `Canon.Sutured.SheetFlow.entryValue_eq_zero`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.SheetFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {P : Piece N} {s : N → ℝ}
  {φ : N → ℂ} {θ ψ : ℝ → N → N} {T : N → EuclideanSpace ℝ (Fin 3)}
  (G : SheetFlow o P.height s φ) {d : N → ℤ}

open Classical in
/-- The value of a function on the sheet just after the orbit of a point of the rim enters, zero
where it does not enter. -/
def entryValue (_G : SheetFlow o P.height s φ) (θ : ℝ → N → N) (d : N → ℤ) (q : N) : ℤ :=
  if h : s q < 0 ∧ ∃ t > 0, ∀ u ∈ Ioc 0 t, 0 < P.height (θ u q) then d (θ h.2.choose q) else 0

/-- The values of a function in the four quadrants at a saddle. -/
def HasQuadrants (d : N → ℤ) (z : Fin G.size) (v : Bool → Bool → ℤ) : Prop :=
  ∀ᶠ q in 𝓝[G.regular] G.saddle z, G.chart z q 0 ≠ 0 → G.chart z q 1 ≠ 0 →
    d q = v (decide (0 < G.chart z q 0)) (decide (0 < G.chart z q 1))

/-- A locally constant function takes one value on a preconnected set of regular points. -/
theorem eq_of_isPreconnected (hd : ∀ q ∈ G.regular, ∀ᶠ r in 𝓝[G.regular] q, d r = d q)
    {S : Set N} (hS : IsPreconnected S) (hSR : S ⊆ G.regular) {a b : N} (ha : a ∈ S) (hb : b ∈ S) :
    d a = d b := by
  refine hS.constant (fun x hx => ?_) ha hb
  rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
  exact (hd x (hSR hx)).filter_mono (nhdsWithin_mono x hSR)

variable [T2Space N]

/-- The entry value is the value at any time at which the orbit has only run in the open side. -/
theorem entryValue_eq (hφ : P.IsSheet φ) (hθ : IsFlowOf θ G.field)
    (hd : ∀ q ∈ G.regular, ∀ᶠ r in 𝓝[G.regular] q, d r = d q) {q : N} (hq : q ∈ P.rim φ)
    (hsq : s q < 0) (hfoot : ∀ z, ¬ G.IsFoot θ z q) {t : ℝ} (ht : 0 < t)
    (hin : ∀ u ∈ Ioc 0 t, 0 < P.height (θ u q)) : G.entryValue θ d q = d (θ t q) := by
  have h : s q < 0 ∧ ∃ t > 0, ∀ u ∈ Ioc 0 t, 0 < P.height (θ u q) := ⟨hsq, t, ht, hin⟩
  rw [entryValue, dif_pos h]
  obtain ⟨ht', hin'⟩ := h.2.choose_spec
  refine G.eq_of_isPreconnected hd ((isPreconnected_uIcc (a := h.2.choose) (b := t)).image
    (fun u => θ u q) (hθ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn) ?_
    ⟨_, left_mem_uIcc, rfl⟩ ⟨_, right_mem_uIcc, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact G.flow_mem_regular hφ hθ hq hsq hfoot (ht'.trans_le h1) fun r hr =>
      hin r ⟨hr.1, hr.2.trans h2⟩
  · exact G.flow_mem_regular hφ hθ hq hsq hfoot (ht.trans_le h1) fun r hr =>
      hin' r ⟨hr.1, hr.2.trans h2⟩

omit [T2Space N] in
/-- The entry value is zero where orbits do not enter. -/
theorem entryValue_of_nonneg {q : N} (hsq : 0 ≤ s q) : G.entryValue θ d q = 0 :=
  dif_neg fun h => hsq.not_gt h.1

/-- **Off the feet the entry value is locally constant on the rim.** -/
theorem eventually_entryValue_eq (hφ : P.IsSheet φ) (hs : Continuous s)
    (hθ : IsFlowOf θ G.field) (hd : ∀ q ∈ G.regular, ∀ᶠ r in 𝓝[G.regular] q, d r = d q)
    (hd0 : ∀ q, P.height q = 0 → φ q = 1 → s q = 0 → ∀ᶠ r in 𝓝[G.regular] q, d r = 0) {q : N}
    (hq : q ∈ P.rim φ) (hfoot : ∀ z, ¬ G.IsFoot θ z q) :
    ∀ᶠ x in 𝓝[P.rim φ] q, G.entryValue θ d x = G.entryValue θ d q := by
  have hnon : ∀ᶠ x in 𝓝[P.rim φ] q, ∀ z, ¬ G.IsFoot θ z x :=
    eventually_nhdsWithin_of_eventually_nhds (mem_of_superset
      ((G.finite_isFoot hφ hθ).isClosed.isOpen_compl.mem_nhds fun ⟨z, hz⟩ => hfoot z hz)
      fun x hx z hz => hx ⟨z, hz⟩)
  have hrim : ∀ᶠ x in 𝓝[P.rim φ] q, x ∈ P.rim φ := self_mem_nhdsWithin
  rcases lt_trichotomy (s q) 0 with hlt | heq | hgt
  · obtain ⟨δ, hδ, hev⟩ := G.eventually_enter hθ hq hlt
    have hin := hev.self_of_nhds hq.1.ge
    have hx := G.flow_mem_regular hφ hθ hq hlt hfoot hδ hin
    obtain ⟨U, hU, hUo, hxU⟩ :=
      eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hd _ hx))
    have hc : Continuous (θ δ) := hθ.continuous.comp (continuous_const.prodMk continuous_id)
    filter_upwards [hnon, hrim, eventually_nhdsWithin_of_eventually_nhds (hev.and
      ((hs.continuousAt.eventually (eventually_lt_nhds hlt)).and
        (hc.continuousAt.eventually_mem (hUo.mem_nhds hxU))))]
      with x hxf hxr ⟨hxin, hxs, hxU'⟩
    rw [G.entryValue_eq hφ hθ hd hxr hxs hxf hδ (hxin hxr.1.ge),
      G.entryValue_eq hφ hθ hd hq hlt hfoot hδ hin]
    exact hU _ hxU' (G.flow_mem_regular hφ hθ hxr hxs hxf hδ (hxin hxr.1.ge))
  · rw [G.entryValue_of_nonneg heq.ge]
    obtain ⟨U, hU, hUo, hqU⟩ :=
      eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hd0 q hq.1 hq.2 heq))
    filter_upwards [hnon, hrim, eventually_nhdsWithin_of_eventually_nhds (hUo.mem_nhds hqU)]
      with x hxf hxr hxU
    rcases lt_or_ge (s x) 0 with hxs | hxs
    swap
    · exact G.entryValue_of_nonneg hxs
    obtain ⟨δ, hδ, hev⟩ := G.eventually_enter hθ hxr hxs
    obtain ⟨t, htU, ht0, htδ⟩ : ∃ t, θ t x ∈ U ∧ 0 < t ∧ t < δ := by
      have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), θ t x ∈ U :=
        ((hθ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 x
          (hθ.map_zero x)).eventually (hUo.mem_nhds hxU)
      obtain ⟨t, ht, ht'⟩ := ((eventually_nhdsWithin_of_eventually_nhds h1).and
        (Ioo_mem_nhdsGT hδ)).exists
      exact ⟨t, ht, ht'.1, ht'.2⟩
    have hin : ∀ u ∈ Ioc 0 t, 0 < P.height (θ u x) := fun u hu =>
      hev.self_of_nhds hxr.1.ge u ⟨hu.1, hu.2.trans htδ.le⟩
    rw [G.entryValue_eq hφ hθ hd hxr hxs hxf ht0 hin]
    exact hU _ htU (G.flow_mem_regular hφ hθ hxr hxs hxf ht0 hin)
  · rw [G.entryValue_of_nonneg hgt.le]
    exact eventually_nhdsWithin_of_eventually_nhds
      ((hs.continuousAt.eventually (eventually_gt_nhds hgt)).mono fun x hx =>
        G.entryValue_of_nonneg hx.le)

/-- Short times along the rim from a point miss the feet, the point itself excepted. -/
theorem eventually_not_isFoot (hφ : P.IsSheet φ) (hθ : IsFlowOf θ G.field)
    (hψ : P.IsRimFlow o φ ψ T) {q : N} (hq : q ∈ P.rim φ) :
    ∀ᶠ r in 𝓝[≠] (0 : ℝ), ∀ z, ¬ G.IsFoot θ z (ψ r q) := by
  have hF := ((G.finite_isFoot hφ hθ).sdiff (t := {q})).isClosed.isOpen_compl
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), ψ r q ∈ ({x | ∃ z, G.IsFoot θ z x} \ {q})ᶜ :=
    ((hψ.isFlow.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 q
      (hψ.isFlow.map_zero q)).eventually (hF.mem_nhds fun h => h.2 rfl)
  filter_upwards [nhdsWithin_le_nhds h1, hψ.eventually_ne hφ hq] with r hr hne z hz
  exact hr ⟨⟨z, hz⟩, hne⟩

/-- **The values next to a foot are those of two quadrants.** -/
theorem eventually_entryValue_foot (hφ : P.IsSheet φ) (hs : Continuous s)
    (hθ : IsFlowOf θ G.field) (hψ : P.IsRimFlow o φ ψ T)
    (hd : ∀ q ∈ G.regular, ∀ᶠ r in 𝓝[G.regular] q, d r = d q) {z : Fin G.size}
    {v : Bool → Bool → ℤ} (hv : G.HasQuadrants d z v) {σ : Bool} {q : N}
    (hf : G.IsFootAt θ z σ q) :
    ∀ᶠ r in 𝓝[≠] (0 : ℝ), G.entryValue θ d (ψ r q) = v (if 0 < r then σ else !σ) σ := by
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hv)
  obtain ⟨t, ht, hev⟩ := hf.eventually_quadrant G hφ hs hθ hψ (hUo.mem_nhds hzU)
  filter_upwards [nhdsWithin_le_nhds hev, G.eventually_not_isFoot hφ hθ hψ hf.1.1,
    self_mem_nhdsWithin] with r ⟨hrs, hrin, hrU, h1, h1σ, h0⟩ hrf (hr0 : r ≠ 0)
  have hrim := hψ.mem_rim q hf.1.1 r
  obtain ⟨h0ne, h0σ⟩ := h0 hr0
  rw [G.entryValue_eq hφ hθ hd hrim hrs hrf ht hrin,
    hU _ hrU.1 (G.flow_mem_regular hφ hθ hrim hrs hrf ht hrin) h0ne h1, h0σ, h1σ]

/-- The value along an orbit of the rim is constant on an interval free of feet. -/
theorem entryValue_eq_of_Ioo (hφ : P.IsSheet φ) (hs : Continuous s) (hθ : IsFlowOf θ G.field)
    (hψ : P.IsRimFlow o φ ψ T) (hd : ∀ q ∈ G.regular, ∀ᶠ r in 𝓝[G.regular] q, d r = d q)
    (hd0 : ∀ q, P.height q = 0 → φ q = 1 → s q = 0 → ∀ᶠ r in 𝓝[G.regular] q, d r = 0) {q : N}
    (hq : q ∈ P.rim φ) {a b : ℝ} (hfree : ∀ t ∈ Ioo a b, ∀ z, ¬ G.IsFoot θ z (ψ t q))
    {t t' : ℝ} (ht : t ∈ Ioo a b) (ht' : t' ∈ Ioo a b) :
    G.entryValue θ d (ψ t q) = G.entryValue θ d (ψ t' q) := by
  refine isPreconnected_Ioo.constant (f := fun t => G.entryValue θ d (ψ t q)) (fun u hu => ?_)
    ht ht'
  rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
  refine eventually_nhdsWithin_of_eventually_nhds ?_
  have hc : Tendsto (fun r => ψ r q) (𝓝 u) (𝓝[P.rim φ] ψ u q) :=
    tendsto_nhdsWithin_iff.2 ⟨(hψ.isFlow.continuous.comp
      (continuous_id.prodMk continuous_const)).tendsto u,
      Eventually.of_forall fun r => hψ.mem_rim q hq r⟩
  exact hc.eventually
    (G.eventually_entryValue_eq hφ hs hθ hd hd0 (hψ.mem_rim q hq u) (hfree u hu))

variable [CompactSpace N]

/-- **The jumps of the entry value at the feet sum to zero.** -/
theorem sum_jump_eq_zero (hφ : P.IsSheet φ) (hs : Continuous s) (hθ : IsFlowOf θ G.field)
    (hψ : P.IsRimFlow o φ ψ T) (hd : ∀ q ∈ G.regular, ∀ᶠ r in 𝓝[G.regular] q, d r = d q)
    (hd0 : ∀ q, P.height q = 0 → φ q = 1 → s q = 0 → ∀ᶠ r in 𝓝[G.regular] q, d r = 0)
    {F : Finset N} (hF : ∀ q, q ∈ F ↔ ∃ z, G.IsFoot θ z q) {R L : N → ℤ}
    (hR : ∀ a ∈ F, ∀ᶠ r in 𝓝[>] (0 : ℝ), G.entryValue θ d (ψ r a) = R a)
    (hL : ∀ a ∈ F, ∀ᶠ r in 𝓝[<] (0 : ℝ), G.entryValue θ d (ψ r a) = L a) :
    ∑ a ∈ F, (R a - L a) = 0 := by
  have hrim : ∀ a ∈ F, a ∈ P.rim φ := fun a ha => ((hF a).1 ha).choose_spec.1
  -- the next foot along the rim
  have hnext : ∀ a ∈ F, ∃ τ > 0, ψ τ a ∈ F ∧ ∀ t ∈ Ioo 0 τ, ψ t a ∉ F := by
    intro a ha
    obtain ⟨ε, hε, hfree⟩ := Metric.mem_nhdsWithin_iff.1
      (G.eventually_not_isFoot hφ hθ hψ (hrim a ha))
    obtain ⟨p, hp, hpa⟩ := hψ.exists_period hφ (hrim a ha) ε
    set S := Icc ε p ∩ (fun t => ψ t a) ⁻¹' ↑F
    have hS : IsClosed S := isClosed_Icc.inter (F.finite_toSet.isClosed.preimage
      (hψ.isFlow.continuous.comp (continuous_id.prodMk continuous_const)))
    have hne : S.Nonempty := ⟨p, ⟨hp.le, le_rfl⟩, by simpa [hpa] using ha⟩
    have hbd : BddBelow S := ⟨ε, fun t ht => ht.1.1⟩
    have hmem := hS.csInf_mem hne hbd
    refine ⟨sInf S, hε.trans_le hmem.1.1, hmem.2, fun t ht htF => ?_⟩
    by_cases htε : t < ε
    · obtain ⟨z, hz⟩ := (hF _).1 htF
      exact hfree ⟨by simpa [abs_of_pos ht.1] using htε, ht.1.ne'⟩ z hz
    · exact (csInf_le hbd ⟨⟨not_lt.1 htε, ht.2.le.trans hmem.1.2⟩, htF⟩).not_gt ht.2
  choose! τ hτ hτF hτfree using hnext
  let n : F → F := fun a => ⟨ψ (τ a) a, hτF a a.2⟩
  have hinj : Injective n := by
    have key : ∀ a b : F, τ a ≤ τ b → ψ (τ a) (a : N) = ψ (τ b) b → a = b := fun a b hle h => by
      have hab : (a : N) = ψ (τ b - τ a) b := by
        rw [sub_eq_neg_add, hψ.isFlow.map_add, ← h, ← hψ.isFlow.map_add, neg_add_cancel,
          hψ.isFlow.map_zero]
      rcases hle.lt_or_eq with hlt | heq
      · exact absurd (hab ▸ a.2) (hτfree b b.2 _
          ⟨sub_pos.2 hlt, sub_lt_self _ (hτ a a.2)⟩)
      · exact Subtype.ext (by rw [hab, heq, sub_self, hψ.isFlow.map_zero])
    intro a b h
    rcases le_total (τ a) (τ b) with hle | hle
    · exact key a b hle (congrArg Subtype.val h)
    · exact (key b a hle (congrArg Subtype.val h).symm).symm
  have hstep : ∀ a : F, R a = L (n a) := by
    intro a
    obtain ⟨r, hr, hr'⟩ := ((hR a a.2).and (Ioo_mem_nhdsGT (hτ a a.2))).exists
    obtain ⟨u, hu, hu'⟩ := ((hL _ (n a).2).and
      (Ioo_mem_nhdsLT (show -τ a < 0 from neg_neg_of_pos (hτ a a.2)))).exists
    change G.entryValue θ d (ψ u (ψ (τ a) a)) = _ at hu
    rw [← hψ.isFlow.map_add] at hu
    rw [← hr, ← hu]
    exact G.entryValue_eq_of_Ioo hφ hs hθ hψ hd hd0 (hrim a a.2)
      (fun t ht z hz => hτfree a a.2 t ht ((hF _).2 ⟨z, hz⟩)) hr'
      ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
  rw [Finset.sum_sub_distrib, sub_eq_zero, ← Finset.sum_coe_sort F R,
    ← Finset.sum_coe_sort F L]
  simp only [hstep]
  exact Fintype.sum_bijective n ((Fintype.bijective_iff_injective_and_card n).2 ⟨hinj, rfl⟩) _ _
    fun _ => rfl

omit [CompactSpace N] in
/-- **Without jumps the entry value is zero** as soon as every component of the rim has a zero of
`s`. -/
theorem entryValue_eq_zero (hφ : P.IsSheet φ) (hs : Continuous s) (hθ : IsFlowOf θ G.field)
    (hψ : P.IsRimFlow o φ ψ T) (hd : ∀ q ∈ G.regular, ∀ᶠ r in 𝓝[G.regular] q, d r = d q)
    (hd0 : ∀ q, P.height q = 0 → φ q = 1 → s q = 0 → ∀ᶠ r in 𝓝[G.regular] q, d r = 0)
    (hzero : ∀ q ∈ P.rim φ, ∃ y ∈ connectedComponentIn (P.rim φ) q, s y = 0)
    (hjump : ∀ a z, G.IsFoot θ z a → ∃ c, ∀ᶠ r in 𝓝[≠] (0 : ℝ), G.entryValue θ d (ψ r a) = c)
    {q : N} (hq : q ∈ P.rim φ) (hfoot : ∀ z, ¬ G.IsFoot θ z q) :
    G.entryValue θ d q = 0 := by
  obtain ⟨y, hy, hsy⟩ := hzero q hq
  obtain ⟨t₁, rfl⟩ := hψ.exists_time hφ hq hy
  set f : ℝ → ℤ := fun t => G.entryValue θ d (ψ t q)
  -- fill in the value at the feet
  have hfill : ∀ t, ∃ c, (∀ᶠ r in 𝓝[≠] t, f r = c) ∧ ((∀ z, ¬ G.IsFoot θ z (ψ t q)) → f t = c) := by
    intro t
    by_cases h : ∀ z, ¬ G.IsFoot θ z (ψ t q)
    · refine ⟨f t, ?_, fun _ => rfl⟩
      have hc : Tendsto (fun r => ψ r q) (𝓝[≠] t) (𝓝[P.rim φ] ψ t q) :=
        tendsto_nhdsWithin_iff.2 ⟨((hψ.isFlow.continuous.comp
          (continuous_id.prodMk continuous_const)).tendsto t).mono_left nhdsWithin_le_nhds,
          Eventually.of_forall fun r => hψ.mem_rim q hq r⟩
      exact hc.eventually (G.eventually_entryValue_eq hφ hs hθ hd hd0 (hψ.mem_rim q hq t) h)
    · push Not at h
      obtain ⟨z, hz⟩ := h
      obtain ⟨c, hc⟩ := hjump _ z hz
      refine ⟨c, ?_, fun h' => absurd hz (h' z)⟩
      have hsub : Tendsto (fun r => r - t) (𝓝[≠] t) (𝓝[≠] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_sub_right t).tendsto' t 0 (sub_self t)).mono_left
          nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun r hr => sub_ne_zero.2 hr⟩
      filter_upwards [hsub.eventually hc] with r hr
      rwa [← hψ.isFlow.map_add, sub_add_cancel] at hr
  choose g hg hgeq using hfill
  have hloc : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq g).2 fun t => ?_
    obtain ⟨ε, hε, hin⟩ := Metric.mem_nhdsWithin_iff.1 (hg t)
    refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun {r} hr => ?_⟩
    by_cases hrt : r = t
    · rw [hrt]
    obtain ⟨u, hu, hu'⟩ := ((hg r).and (eventually_nhdsWithin_of_eventually_nhds
      ((Metric.isOpen_ball.eventually_mem (show r ∈ Metric.ball t ε from hr)).and
        (eventually_ne_nhds hrt)))).exists
    exact hu.symm.trans (hin ⟨hu'.1, hu'.2⟩)
  have h0 : g t₁ = 0 := by
    rw [← hgeq t₁ fun z hz => hz.2.1.ne hsy]
    exact G.entryValue_of_nonneg hsy.ge
  have h1 : f 0 = g 0 := hgeq 0 fun z => by rw [hψ.isFlow.map_zero]; exact hfoot z
  rw [hloc.apply_eq_of_preconnectedSpace 0 t₁, h0] at h1
  simpa [f, hψ.isFlow.map_zero] using h1

end Canon.Sutured.SheetFlow

end
