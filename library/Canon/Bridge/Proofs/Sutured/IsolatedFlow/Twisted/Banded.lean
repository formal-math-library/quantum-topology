/-
A glued flow with a gated band, and what a twist between the band and the cut keeps of it.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.MiddleForced
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Outer
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Twisted.Band

/-!
# Glued flows with a band

Between the edges of the side and of the cut a level with the sign of the cut increases where it
vanishes, so an orbit is there before it enters the cut and after it leaves, and in a band of
zeros between the edges no orbit leaves and comes back.  An orbit out of a zero of the band that
is still between the edges has left the band at a gate, a bounded time before.  A field changed
off the band, in a set reached from the edge of the cut off the band and the level zero, has
these properties as well.

## Main definitions

* `Canon.Sutured.IsBandedFlow`

## Main results

* `Canon.Sutured.IsBandedFlow.exists_low_gate`, `Canon.Sutured.IsBandedFlow.exists_high_gate`
* `Canon.Sutured.IsBandedFlow.exists_time_bound`
* `Canon.Sutured.IsBandedFlow.congr`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A glued flow with the segment property, a level and a gated band outside the cut that no
orbit between the edges leaves and enters again. -/
structure IsBandedFlow {o : Manifold.Orientation (𝓡 3) N} {h₀ s₀ : N → ℝ}
    (F₀ : SideFlow o h₀ s₀) (h s u : N → ℝ) (K : Set N) {ι κ : Type} (pl ph : ι → N)
    (up dn : κ → ℝ → N) (uk dk : κ → ι) (J : Set ℝ) (H : N → ℝ) (Z : N → E3)
    (ψ : ℝ → N → N) : Prop where
  glued : IsGluedFlow F₀ h s pl ph Z H
  edge : IsEdgeFlow h s Z ψ
  cut : IsEdgeFlow h₀ s₀ Z ψ
  segment : ∀ (x : N) (a b : ℝ), 0 ≤ h (ψ a x) → 0 ≤ h (ψ b x) → ∀ t ∈ Icc a b, 0 ≤ h (ψ t x)
  contMDiff_level : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u
  level_sign : ∀ y, h₀ y = 0 → (0 < u y ↔ 0 < s₀ y) ∧ (u y = 0 ↔ s₀ y = 0)
  level_rate : ∀ y, 0 ≤ h y → h₀ y ≤ 0 → u y = 0 → 0 < rateAlong Z u y
  band : IsGatedBand h s K Z pl ph up dn uk dk J
  band_cut : ∀ x ∈ K, h₀ x < 0
  convex : ∀ (x : N) (a b : ℝ), (∀ t ∈ Icc a b, 0 ≤ h (ψ t x) ∧ h₀ (ψ t x) ≤ 0) →
    ψ a x ∈ K → ψ b x ∈ K → ∀ t ∈ Icc a b, ψ t x ∈ K

namespace IsEdgeFlow

variable {h s : N → ℝ} {X : N → E3} {φ : ℝ → N → N}

/-- A tube from a point where orbits cross the edge, that misses a set, is not reached from that
set along a segment outside. -/
theorem notMem_of_tube (hE : IsEdgeFlow h s X φ) {S : Set N} {y z : N} {t a b c : ℝ}
    (hy : h y = 0) (hsy : s y ≠ 0) (ht : 0 < t) (htube : ∀ r ∈ Icc 0 t, φ r y ∉ S)
    (hc : c ∈ Icc a b) (hz : φ c z = φ t y) (hout : ∀ r ∈ Icc a b, h (φ r z) ≤ 0) :
    φ a z ∉ S := by
  intro ha
  have hshift : ∀ r, φ r z = φ (r - (c - t)) y := fun r => by
    rw [show r - (c - t) = (r - c) + t by ring, hE.isFlow.map_add, ← hz, ← hE.isFlow.map_add,
      sub_add_cancel]
  rcases le_or_gt (c - t) a with hle | hlt
  · exact htube (a - (c - t)) ⟨by linarith, by linarith [hc.1]⟩ (hshift a ▸ ha)
  have hey : φ (c - t) z = y := by rw [hshift, sub_self, hE.isFlow.map_zero]
  have hmax : IsLocalMax (fun r => h (φ r z)) (c - t) := by
    filter_upwards [Ioo_mem_nhds hlt (show c - t < b by linarith [hc.2])] with r hr
    simpa [hey, hy] using hout r (Ioo_subset_Icc_self hr)
  have h0 := hmax.hasDerivAt_eq_zero (hE.hasDerivAt_height z (c - t))
  obtain ⟨k, -, hk⟩ := hE.rate_edge
  rw [hey, (hk y hy).2, neg_eq_zero, mul_eq_zero] at h0
  exact h0.elim (hk y hy).1.ne' hsy

end IsEdgeFlow

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] in
/-- A curve that is at first in a closed set and does not come back to it leaves it for good at
a point of its frontier. -/
theorem exists_last_exit [TopologicalSpace N] {K : Set N} (hK : IsClosed K) {c : ℝ → N}
    (hc : Continuous c)
    (hconv : ∀ a b, b ≤ 0 → c a ∈ K → c b ∈ K → ∀ t ∈ Icc a b, c t ∈ K)
    (hev : ∀ᶠ t in atBot, c t ∈ K) (h0 : c 0 ∉ K) :
    ∃ T < 0, (∀ t ≤ T, c t ∈ K) ∧ c T ∈ frontier K ∧ ∀ r ∈ Ioc T 0, c r ∉ K := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 hev
  set S := Iic 0 ∩ c ⁻¹' K
  have hne : S.Nonempty := ⟨min a 0, min_le_right a 0, ha _ (min_le_left a 0)⟩
  have hbdd : BddAbove S := ⟨0, fun t ht => ht.1⟩
  have hT : sSup S ∈ S := (isClosed_Iic.inter (hK.preimage hc)).csSup_mem hne hbdd
  set T := sSup S
  have hT0 : T < 0 := lt_of_le_of_ne hT.1 fun e => h0 (e ▸ hT.2)
  have hafter : ∀ r ∈ Ioc T 0, c r ∉ K := fun r hr hrK =>
    (le_csSup hbdd ⟨hr.2, hrK⟩).not_gt hr.1
  refine ⟨T, hT0, fun t ht => ?_, ?_, hafter⟩
  · exact hconv (min a t) T hT.1 (ha _ (min_le_left a t)) hT.2 t ⟨min_le_right a t, ht⟩
  · rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure hT.2, mem_closure_of_tendsto
      (hc.continuousWithinAt (s := Ioi T)) ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hT0] with r hr
    exact hafter r (Ioo_subset_Ioc_self hr)

/-- An orbit stays only a bounded time in a compact set where a function increases along it. -/
theorem exists_time_le {Z : N → E3} {ψ : ℝ → N → N} (hψ : IsFlowOf ψ Z)
    (hZ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) N))
    {H : N → ℝ} (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) {C : Set N} (hC : IsCompact C)
    (hrate : ∀ x ∈ C, 0 < rateAlong Z H x) :
    ∃ τ > 0, ∀ (x : N) (a b : ℝ), (∀ t ∈ Icc a b, ψ t x ∈ C) → b - a ≤ τ := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, one_pos, fun x a b hin => ?_⟩
    by_contra hlt
    exact hin a (left_mem_Icc.2 (by linarith))
  obtain ⟨x₀, hx₀, hmin⟩ := hC.exists_isMinOn hne (contMDiff_rateAlong hH hZ).continuous.continuousOn
  obtain ⟨B, hB⟩ := hC.bddAbove_image hH.continuous.continuousOn
  obtain ⟨A, hA⟩ := hC.bddBelow_image hH.continuous.continuousOn
  set r₀ := rateAlong Z H x₀
  refine ⟨|B - A| / r₀ + 1, by have := hrate x₀ hx₀; positivity, fun x a b hin => ?_⟩
  rcases le_or_gt b a with hba | hab
  · have : 0 ≤ |B - A| / r₀ := div_nonneg (abs_nonneg _) (hrate x₀ hx₀).le
    linarith
  have hd : ∀ t, HasDerivAt (fun t => H (ψ t x)) (rateAlong Z H (ψ t x)) t := fun t =>
    hψ.hasDerivAt_comp (hH.mdifferentiable (by simp)) x t
  have h1 : r₀ * (b - a) ≤ H (ψ b x) - H (ψ a x) := by
    refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
      a (left_mem_Icc.2 hab.le) b (right_mem_Icc.2 hab.le) hab.le
    rw [(hd t).deriv]
    exact hmin (hin t (interior_subset ht))
  have h2 := hB ⟨_, hin b (right_mem_Icc.2 hab.le), rfl⟩
  have h3 := hA ⟨_, hin a (left_mem_Icc.2 hab.le), rfl⟩
  have h4 : b - a ≤ |B - A| / r₀ := by
    rw [le_div_iff₀ (hrate x₀ hx₀)]
    nlinarith [le_abs_self (B - A)]
  linarith

namespace IsBandedFlow

variable {o : Manifold.Orientation (𝓡 3) N} {h₀ s₀ h s u : N → ℝ} {F₀ : SideFlow o h₀ s₀}
  {K : Set N} {ι κ : Type} {pl ph : ι → N} {up dn : κ → ℝ → N} {uk dk : κ → ι} {J : Set ℝ}
  {H : N → ℝ} {Z : N → E3} {ψ : ℝ → N → N}
  (hB : IsBandedFlow F₀ h s u K pl ph up dn uk dk J H Z ψ)
include hB

/-- The flow in the band. -/
theorem bandFlow : IsBandFlow h K Z ψ pl ph up dn uk dk J :=
  hB.band.discs Z ψ hB.edge.contMDiff_field hB.edge.isFlow fun _ _ => rfl

/-- The opposite level for the opposite flow. -/
theorem level_reverse : (∀ y, h₀ y = 0 → (0 < -u y ↔ 0 < -s₀ y) ∧ (-u y = 0 ↔ -s₀ y = 0)) ∧
    ∀ y, 0 ≤ h y → h₀ y ≤ 0 → -u y = 0 → 0 < rateAlong (fun z => -Z z) (fun z => -u z) y := by
  refine ⟨fun y hy => ?_, fun y hy hy₀ h0 => ?_⟩
  · obtain ⟨h1, h2⟩ := hB.level_sign y hy
    refine ⟨⟨fun hp => ?_, fun hp => ?_⟩, by simpa using h2⟩
    · rcases lt_trichotomy (s₀ y) 0 with h3 | h3 | h3
      · linarith
      · linarith [h2.2 h3]
      · linarith [h1.2 h3]
    · rcases lt_trichotomy (u y) 0 with h3 | h3 | h3
      · linarith
      · linarith [h2.1 h3]
      · linarith [h1.1 h3]
  · rw [rate_neg (hB.contMDiff_level.mdifferentiable (by simp) y)]
    exact hB.level_rate y hy hy₀ (neg_eq_zero.1 h0)

theorem pos_of_cut {x : N} (hx : 0 ≤ h₀ x) : 0 < h x := hB.glued.side x hx

/-- Before an orbit enters the cut it is between the edges. -/
theorem past_between {y : N} (hy : h₀ y = 0) (hsy : s₀ y ≤ 0) {t : ℝ} (ht : t ≤ 0)
    (hin : ∀ r ∈ Icc t 0, 0 ≤ h (ψ r y)) : h₀ (ψ t y) ≤ 0 :=
  (hB.cut.level_backward (hB.contMDiff_level.mdifferentiable (by simp)) hB.level_sign
    hB.level_rate hy.le (not_lt.1 fun hp => hsy.not_gt ((hB.level_sign y hy).1.1 hp)) ht hin).1

/-- After an orbit leaves the cut it is between the edges. -/
theorem future_between {y : N} (hy : h₀ y = 0) (hsy : 0 ≤ s₀ y) {t : ℝ} (ht : 0 ≤ t)
    (hin : ∀ r ∈ Icc 0 t, 0 ≤ h (ψ r y)) : h₀ (ψ t y) ≤ 0 :=
  (hB.cut.level_forward (hB.contMDiff_level.mdifferentiable (by simp)) hB.level_sign
    hB.level_rate hy.le (hsy.lt_or_eq.elim (fun hp => ((hB.level_sign y hy).1.2 hp).le)
      fun h0 => ((hB.level_sign y hy).2.2 h0.symm).ge) ht hin).1

/-- An orbit that leaves the cut does not come back. -/
theorem neg_after {y : N} (hy : h₀ y = 0) (hsy : 0 < s₀ y) {t : ℝ} (ht : 0 < t) :
    h₀ (ψ t y) < 0 :=
  hB.cut.cut_neg_after hB.glued.side hB.segment (hB.contMDiff_level.mdifferentiable (by simp))
    hB.level_sign hB.level_rate hy hsy ht

/-- An orbit that enters the cut was never in it before. -/
theorem neg_before {y : N} (hy : h₀ y = 0) (hsy : s₀ y < 0) {t : ℝ} (ht : t < 0) :
    h₀ (ψ t y) < 0 := by
  simpa using hB.cut.reverse.cut_neg_after hB.glued.side
    (fun x a b ha hb r hr => hB.segment x (-b) (-a) hb ha (-r)
      ⟨neg_le_neg hr.2, neg_le_neg hr.1⟩)
    (hB.contMDiff_level.neg.mdifferentiable (by simp)) hB.level_reverse.1 hB.level_reverse.2 hy
    (neg_pos.2 hsy) (neg_pos.2 ht)

variable [T2Space N]

/-- **The last gate.**  An orbit out of a zero of index one of the band that has stayed between
the edges and is off the band left it at one of its upper gates. -/
theorem exists_low_gate {k : ι} {x : N} (hx : x ∈ unstableIn h Z (pl k))
    (hout : ∀ t ≤ (0 : ℝ), h₀ (ψ t x) ≤ 0) (hxK : x ∉ K) :
    ∃ T < 0, ∃ l, ∃ v ∈ J, ψ T x = up l v ∧ uk l = k ∧ ∀ r ∈ Ioc T 0, ψ r x ∉ K := by
  obtain ⟨hp, hl⟩ := (mem_unstableIn_iff hB.edge.contMDiff_field hB.edge.isFlow).1 hx
  obtain ⟨T, hT, hbef, hfr, haft⟩ := exists_last_exit hB.band.isClosed (hB.edge.continuous_orbit x)
    (fun a b hb ha hb' => hB.convex x a b
      (fun t ht => ⟨(hp t (ht.2.trans hb)).le, hout t (ht.2.trans hb)⟩) ha hb')
    (hl.eventually (mem_interior_iff_mem_nhds.1 (hB.band.zeros_mem k).1))
    (by rwa [hB.edge.isFlow.map_zero])
  have hTu : ψ T x ∈ unstableIn h Z (pl k) :=
    (flow_mem_unstableIn_iff hB.edge.contMDiff_field hB.edge.isFlow fun r hr =>
      hp r (by rw [uIcc_of_ge hT.le] at hr; exact hr.2)).2 hx
  obtain ⟨l, v, hv, he⟩ := hB.bandFlow.low_gate k _ hTu
    (fun t ht => by rw [← hB.edge.isFlow.map_add]; exact hbef _ (by linarith)) hfr
  refine ⟨T, hT, l, v, hv, he, ?_, haft⟩
  have hg := hB.bandFlow.up_mem l v hv (he ▸ hp T hT.le)
  rw [he] at hTu
  simpa using @hB.glued.injective_outside (.inl (uk l)) (.inl k) (tendsto_nhds_unique
    ((mem_unstableIn_iff hB.edge.contMDiff_field hB.edge.isFlow).1 hg).2
    ((mem_unstableIn_iff hB.edge.contMDiff_field hB.edge.isFlow).1 hTu).2)

/-- **The first gate.**  An orbit into a zero of index two of the band that stays between the
edges and is off the band enters it at one of its lower gates. -/
theorem exists_high_gate {k : ι} {x : N} (hx : x ∈ stableIn h Z (ph k))
    (hout : ∀ t, (0 : ℝ) ≤ t → h₀ (ψ t x) ≤ 0) (hxK : x ∉ K) :
    ∃ T > 0, ∃ l, ∃ v ∈ J, ψ T x = dn l v ∧ dk l = k ∧ ∀ r ∈ Ico 0 T, ψ r x ∉ K := by
  obtain ⟨hp, hl⟩ := (mem_stableIn_iff hB.edge.contMDiff_field hB.edge.isFlow).1 hx
  obtain ⟨T, hT, hbef, hfr, haft⟩ := exists_last_exit hB.band.isClosed
    (c := fun t => ψ (-t) x) ((hB.edge.continuous_orbit x).comp continuous_neg)
    (fun a b hb ha hb' t ht => hB.convex x (-b) (-a)
      (fun r hr => ⟨(hp r (by linarith [hr.1])).le, hout r (by linarith [hr.1])⟩) hb' ha (-t)
      ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩)
    ((hl.comp tendsto_neg_atBot_atTop).eventually
      (mem_interior_iff_mem_nhds.1 (hB.band.zeros_mem k).2))
    (by simpa [hB.edge.isFlow.map_zero] using hxK)
  have hTu : ψ (-T) x ∈ stableIn h Z (ph k) :=
    (flow_mem_stableIn_iff hB.edge.contMDiff_field hB.edge.isFlow fun r hr =>
      hp r (by rw [uIcc_of_le (neg_pos.2 hT).le] at hr; exact hr.1)).2 hx
  obtain ⟨l, v, hv, he⟩ := hB.bandFlow.high_gate k _ hTu (fun t ht => by
    rw [← hB.edge.isFlow.map_add, ← neg_neg (t + -T)]
    exact hbef _ (by linarith)) hfr
  refine ⟨-T, neg_pos.2 hT, l, v, hv, he, ?_, fun r hr => ?_⟩
  · have hg := hB.bandFlow.dn_mem l v hv (he ▸ hp (-T) (neg_pos.2 hT).le)
    rw [he] at hTu
    simpa using @hB.glued.injective_outside (.inr (dk l)) (.inr k) (tendsto_nhds_unique
      ((mem_stableIn_iff hB.edge.contMDiff_field hB.edge.isFlow).1 hg).2
      ((mem_stableIn_iff hB.edge.contMDiff_field hB.edge.isFlow).1 hTu).2)
  · simpa using haft (-r) ⟨by linarith [hr.2], neg_nonpos.2 hr.1⟩

omit [T2Space N] in
/-- **Times between the edges off the band are bounded.** -/
theorem exists_time_bound : ∃ τ > 0, ∀ (x : N) (a b : ℝ),
    (∀ t ∈ Icc a b, 0 ≤ h (ψ t x) ∧ h₀ (ψ t x) ≤ 0 ∧ ψ t x ∉ interior K) → b - a ≤ τ := by
  refine exists_time_le hB.edge.isFlow hB.edge.contMDiff_field hB.glued.contMDiff_height
    (C := {x | 0 ≤ h x} ∩ ({x | h₀ x ≤ 0} ∩ (interior K)ᶜ))
    (hB.edge.side.isCompact.inter_right
      ((isClosed_le hB.cut.side.contMDiff.continuous continuous_const).inter
        isOpen_interior.isClosed_compl)) ?_
  rintro x ⟨hx, hx₀, hxK⟩
  refine hB.glued.increases x hx fun h0 => ?_
  rcases (show h₀ x ≤ 0 from hx₀).lt_or_eq with hlt | heq
  · rcases hB.glued.zeros x hx hlt h0 with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact hxK (hB.band.zeros_mem k).1
    · exact hxK (hB.band.zeros_mem k).2
  · have h1 := hB.cut.rate_sign x heq
    obtain ⟨c, -, hc⟩ := hB.cut.rate_edge
    rcases eq_or_ne (s₀ x) 0 with hs | hs
    · have h2 := h1 hs
      rw [rateAlong, h0] at h2
      exact h2.ne' (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s₀ x).map_zero
    · have h2 := (hc x heq).2
      rw [rateAlong, h0] at h2
      exact mul_ne_zero (hc x heq).1.ne' hs
        (neg_eq_zero.1 (h2.symm.trans (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h₀ x).map_zero))

omit hB in
/-- **A twist keeps a banded flow.**  The change is in the open side outside the cut, off the
band and the level zero, and is reached from the edge of the cut off both. -/
theorem congr [CompactSpace N] (hB : IsBandedFlow F₀ h s u K pl ph up dn uk dk J H Z ψ)
    {Z' : N → E3} {ψ' : ℝ → N → N} (hψ' : IsFlowOf ψ' Z')
    (hZ' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Z' x⟩ : TangentBundle (𝓡 3) N))
    {M : Set N} (hM : IsClosed M) (hMh : ∀ x ∈ M, 0 < h x ∧ h₀ x < 0 ∧ x ∉ K ∧ u x ≠ 0)
    (hMH : ∀ x ∈ M, 0 < rateAlong Z' H x) (heq : ∀ x ∉ M, Z' x = Z x)
    (hreach : ∀ x ∈ M, ∃ y t, t ≠ 0 ∧ ψ' t y = x ∧ h₀ y = 0 ∧
      ∀ r ∈ uIcc 0 t, ψ' r y ∉ K ∧ u (ψ' r y) ≠ 0) :
    IsBandedFlow F₀ h s u K pl ph up dn uk dk J H Z' ψ' := by
  have hev : ∀ x ∉ M, ∀ᶠ y in 𝓝 x, Z' y = Z y := fun x hx =>
    eventually_of_mem (hM.isOpen_compl.mem_nhds hx) heq
  have hr : ∀ (v : N → ℝ) x, x ∉ M → rateAlong Z' v x = rateAlong Z v x := fun v x hx => by
    rw [rateAlong, rateAlong, heq x hx]
  have hedge : ∀ x, h x = 0 → x ∉ M := fun x hx hm => (hMh x hm).1.ne' hx
  have hcut : ∀ x, 0 ≤ h₀ x → x ∉ M := fun x hx hm => (hMh x hm).2.1.not_ge hx
  have hband : ∀ x ∈ K, x ∉ M := fun x hx hm => (hMh x hm).2.2.1 hx
  have hlow := fun k => hband _ (interior_subset (hB.band.zeros_mem k).1)
  have hhigh := fun k => hband _ (interior_subset (hB.band.zeros_mem k).2)
  have hG := hB.glued
  have hE' : IsEdgeFlow h₀ s₀ Z' ψ' := by
    obtain ⟨c, hc, hcr⟩ := hB.cut.rate_edge
    exact ⟨hB.cut.side, hB.cut.contMDiff_sign, hψ', hZ', ⟨c, hc, fun x hx => by
      rw [hr _ x (hcut x hx.ge)]; exact hcr x hx⟩,
      fun x hx hsx => by rw [hr _ x (hcut x hx.ge)]; exact hB.cut.rate_sign x hx hsx⟩
  obtain ⟨c, hc, hcr⟩ := hG.rate_edge
  refine
    { glued :=
        { hG with
          contMDiff_field := hZ'
          field_eq := fun x hx => (heq x (hcut x hx)).trans (hG.field_eq x hx)
          low_child := fun i => ⟨(hG.low_child i).1.congr (hev _ (hcut _ (F₀.low_zero i).1.le)),
            (hG.low_child i).2⟩
          high_child := fun j => ⟨(hG.high_child j).1.congr (hev _ (hcut _ (F₀.high_zero j).1.le)),
            (hG.high_child j).2⟩
          low_outside := fun k => ⟨(hG.low_outside k).1, (hG.low_outside k).2.1,
            (hG.low_outside k).2.2.1.congr (hev _ (hlow k)), (hG.low_outside k).2.2.2⟩
          high_outside := fun k => ⟨(hG.high_outside k).1, (hG.high_outside k).2.1,
            (hG.high_outside k).2.2.1.congr (hev _ (hhigh k)), (hG.high_outside k).2.2.2⟩
          zeros := fun x hx hx₀ h0 => ?_
          increases := fun x hx h0 => ?_
          rate_edge := ⟨c, hc, fun x hx => by rw [hr h x (hedge x hx)]; exact hcr x hx⟩
          rate_sign := fun x hx hsx => by
            rw [hr s x (hedge x hx)]; exact hG.rate_sign x hx hsx }
      edge := ⟨hB.edge.side, hB.edge.contMDiff_sign, hψ', hZ', ⟨c, hc, fun x hx => by
        rw [hr h x (hedge x hx)]; exact hcr x hx⟩,
        fun x hx hsx => by rw [hr s x (hedge x hx)]; exact hG.rate_sign x hx hsx⟩
      cut := hE'
      segment := fun x a b ha hb t ht => ?_
      contMDiff_level := hB.contMDiff_level
      level_sign := hB.level_sign
      level_rate := fun y hy hy₀ h0 => by
        rw [hr u y fun hm => (hMh y hm).2.2.2 h0]; exact hB.level_rate y hy hy₀ h0
      band := hB.band.congr fun x hx => heq x (hband x hx)
      band_cut := hB.band_cut
      convex := fun x a b hin ha hb => ?_ }
  · by_cases hm : x ∈ M
    · have := hMH x hm
      rw [rateAlong, h0] at this
      exact absurd (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x).map_zero this.ne'
    · exact hG.zeros x hx hx₀ (heq x hm ▸ h0)
  · by_cases hm : x ∈ M
    · exact hMH x hm
    · rw [hr H x hm]; exact hG.increases x hx (heq x hm ▸ h0)
  · -- an excursion out of the side is one of the old flow
    by_contra! hneg
    have hcont : Continuous fun r => h (ψ' r x) := hB.edge.side.contMDiff.continuous.comp
      (hψ'.continuous.comp (continuous_id.prodMk continuous_const))
    set P := fun r => 0 ≤ h (ψ' r x)
    have hP : IsClosed {r | P r} := isClosed_le continuous_const hcont
    obtain ⟨c₁, ⟨hc₁, hc₁'⟩, hmax⟩ := (isCompact_Icc.inter_right hP).exists_isGreatest
      (⟨a, left_mem_Icc.2 ht.1, ha⟩ : (Icc a t ∩ {r | P r}).Nonempty)
    obtain ⟨c₂, ⟨hc₂, hc₂'⟩, hmin⟩ := (isCompact_Icc.inter_right hP).exists_isLeast
      (⟨b, right_mem_Icc.2 ht.2, hb⟩ : (Icc t b ∩ {r | P r}).Nonempty)
    have hmid : ∀ r ∈ Ioo c₁ c₂, h (ψ' r x) < 0 := fun r hr => not_le.1 fun hr' => by
      rcases le_total r t with hrt | hrt
      · exact hr.1.not_ge (hmax ⟨⟨hc₁.1.trans hr.1.le, hrt⟩, hr'⟩)
      · exact hr.2.not_ge (hmin ⟨⟨hrt, hr.2.le.trans hc₂.2⟩, hr'⟩)
    have hlt : c₁ < t := lt_of_le_of_ne hc₁.2 fun e => hneg.not_ge (e ▸ hc₁')
    have hlt' : t < c₂ := lt_of_le_of_ne hc₂.1 fun e => hneg.not_ge (e ▸ hc₂')
    have hle : ∀ r ∈ Icc c₁ c₂, h (ψ' r x) ≤ 0 := fun r hr => by
      have hsub : closure (Ioo c₁ c₂) ⊆ {r | h (ψ' r x) ≤ 0} :=
        (isClosed_le hcont continuous_const).closure_subset_iff.2 fun r hr => (hmid r hr).le
      exact hsub (by rwa [closure_Ioo (hlt.trans hlt').ne])
    have hold : ∀ r ∈ Icc c₁ c₂, ψ' r x = ψ (r - c₁) (ψ' c₁ x) := fun r hr => by
      rw [← flow_eq_of_field_eq hB.edge.contMDiff_field hψ' hB.edge.isFlow
        (y := ψ' c₁ x) (t := r - c₁) fun v hv => ?_, ← hψ'.map_add, sub_add_cancel]
      rw [uIcc_of_le (by linarith [hr.1])] at hv
      rw [← hψ'.map_add]
      exact heq _ fun hm => (hle _ ⟨by linarith [hv.1], by linarith [hv.2, hr.2]⟩).not_gt
        (hMh _ hm).1
    have h1 := hB.segment (ψ' c₁ x) 0 (c₂ - c₁) (by rw [hB.edge.isFlow.map_zero]; exact hc₁')
      (hold c₂ ⟨(hlt.trans hlt').le, le_rfl⟩ ▸ hc₂') (t - c₁)
      ⟨by linarith, by linarith⟩
    rw [← hold t ⟨hlt.le, hlt'.le⟩] at h1
    exact hneg.not_ge h1
  · -- a segment between the edges with both ends in the band is one of the old flow
    have hmiss : ∀ c ∈ Icc a b, ψ' c x ∉ M := by
      intro c hc hm
      obtain ⟨y, t, ht, hty, hy, htube⟩ := hreach _ hm
      have hsy : s₀ y ≠ 0 := fun h0 =>
        (hψ'.map_zero y ▸ (htube 0 left_mem_uIcc).2) ((hB.level_sign y hy).2.2 h0)
      rcases ht.lt_or_gt with hneg | hpos
      · refine hE'.reverse.notMem_of_tube (S := K) (z := x) (a := -b) (b := -a) (c := -c)
          (t := -t) hy (neg_ne_zero.2 hsy) (neg_pos.2 hneg) (fun r hr => ?_)
          ⟨neg_le_neg hc.2, neg_le_neg hc.1⟩ (by simpa using hty.symm)
          (fun r hr => (hin (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).2) (by simpa using hb)
        exact (htube (-r) (by
          rw [uIcc_of_ge hneg.le]; exact ⟨by linarith [hr.2], by linarith [hr.1]⟩)).1
      · exact hE'.notMem_of_tube (S := K) hy hsy hpos
          (fun r hr => (htube r (by rw [uIcc_of_le hpos.le]; exact hr)).1) hc hty.symm
          (fun r hr => (hin r hr).2) ha
    intro t ht
    have hold : ∀ r ∈ Icc a b, ψ' r x = ψ (r - a) (ψ' a x) := fun r hr => by
      rw [← flow_eq_of_field_eq hB.edge.contMDiff_field hψ' hB.edge.isFlow
        (y := ψ' a x) (t := r - a) fun v hv => ?_, ← hψ'.map_add, sub_add_cancel]
      rw [uIcc_of_le (by linarith [hr.1])] at hv
      rw [← hψ'.map_add]
      exact heq _ (hmiss _ ⟨by linarith [hv.1], by linarith [hv.2, hr.2]⟩)
    rw [hold t ht]
    have hab : a ≤ b := ht.1.trans ht.2
    refine hB.convex (ψ' a x) 0 (b - a) (fun r hr => ?_) (by rwa [hB.edge.isFlow.map_zero])
      (hold b ⟨hab, le_rfl⟩ ▸ hb) (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have := hin (r + a) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rwa [hold (r + a) ⟨by linarith [hr.1], by linarith [hr.2]⟩, add_sub_cancel_right] at this

end IsBandedFlow

end Canon.Sutured

end
