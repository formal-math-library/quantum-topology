/-
Orbits of an extended side flow at the cut.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Discs
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Extension

/-!
# Orbits at the cut

An orbit of an extended side flow that leaves the cut does not come back, as the height has the
sign of the cut on its edge and increases.  So inside the cut the discs at the zeros of the cut
and the orbits between them are those of the flow of the cut.

## Main results

* `Canon.Sutured.SideFlow.IsSlabExtension.pos_Ioo`
* `Canon.Sutured.SideFlow.IsSlabExtension.connection_child`
* `Canon.Sutured.SideFlow.IsSlabExtension.eq_or_mem_of_mem_regular`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A function that is not negative at `a` and negative at `t > a` has a zero between with
derivative at most zero. -/
theorem exists_zero_deriv_nonpos {f f' : ℝ → ℝ} (hd : ∀ u, HasDerivAt f (f' u) u) {a t : ℝ}
    (hat : a < t) (ha : 0 ≤ f a) (ht : f t < 0) :
    ∃ u ∈ Ico a t, f u = 0 ∧ f' u ≤ 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun u => (hd u).continuousAt
  set S := Icc a t ∩ f ⁻¹' Ici 0
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_Ici.preimage hc)
  obtain ⟨u, ⟨hu, hu0⟩, hmax⟩ := hS.exists_isGreatest ⟨a, left_mem_Icc.2 hat.le, ha⟩
  have hut : u < t := hu.2.lt_of_ne fun e => absurd hu0 (by rw [e]; exact ht.not_ge)
  have hneg : ∀ᶠ v in 𝓝[>] u, f v < 0 := by
    filter_upwards [Ioo_mem_nhdsGT hut] with v hv
    exact not_le.1 fun hv0 => hv.1.not_ge (hmax ⟨⟨hu.1.trans hv.1.le, hv.2.le⟩, hv0⟩)
  have h0 : f u = 0 := le_antisymm
    (le_of_tendsto (hc.continuousWithinAt (s := Ioi u)) (hneg.mono fun v hv => hv.le)) hu0
  refine ⟨u, ⟨hu.1, hut⟩, h0, le_of_tendsto (hd u).tendsto_slope_zero_right ?_⟩
  have hmap : Tendsto (fun r => u + r) (𝓝[>] (0 : ℝ)) (𝓝[>] u) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa using ((continuous_const_add u).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))),
      eventually_nhdsWithin_of_forall fun r hr => lt_add_of_pos_right u hr⟩
  filter_upwards [hmap.eventually hneg, self_mem_nhdsWithin] with r hr hr0
  rw [h0, sub_zero]
  exact smul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (le_of_lt hr0)) hr.le

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {o : Manifold.Orientation (𝓡 3) N}
  {h s h₀ s₀ : N → ℝ}

namespace SideFlow

/-- The zeros of index two are fixed by the flow. -/
theorem flow_high (F : SideFlow o h s) {φ : ℝ → N → N} (hφ : IsFlowOf φ F.field) (j : Fin F.size)
    (t : ℝ) : φ t (F.high j) = F.high j := by
  obtain ⟨χ, hc⟩ := (F.high_zero j).2.1.exists_chart
  exact hc.flow_center hφ F.contMDiff_field t

namespace IsSlabExtension

variable {F : SideFlow o h s} {F₀ : SideFlow o h₀ s₀} {S : Set N} {m : ℕ}
  {lo hi : SlabIndex F₀.size m ≃ Fin F.size} (hE : IsSlabExtension F F₀ S lo hi) {φ : ℝ → N → N}

section NoReturn

variable (hh₀ : Chartwise.IsCompactSide h₀) (hs₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s₀)
  (hφ : IsFlowOf φ F.field)
include hE hh₀ hs₀ hφ

/-- **No return to the cut**: between two points in the cut an orbit segment in the side is in
the open cut. -/
theorem pos_Ioo {x : N} {a b : ℝ} (hin : ∀ t ∈ Icc a b, 0 ≤ h (φ t x)) (ha : 0 ≤ h₀ (φ a x))
    (hb : 0 ≤ h₀ (φ b x)) {t : ℝ} (ht : t ∈ Ioo a b) : 0 < h₀ (φ t x) := by
  obtain ⟨c, hc, hrate⟩ := F₀.rate_edge
  set f := fun u => h₀ (φ u x)
  have hd : ∀ u, HasDerivAt f (rateAlong F.field h₀ (φ u x)) u := fun u =>
    hφ.hasDerivAt_comp (hh₀.contMDiff.mdifferentiable (by simp)) x u
  have hrate' : ∀ y, h₀ y = 0 → 0 < c y ∧ rateAlong F.field h₀ y = -(c y * s₀ y) := fun y hy =>
    ⟨(hrate y hy).1, by rw [rateAlong, hE.field_eq y hy.ge]; exact (hrate y hy).2⟩
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun u => (hd u).continuousAt
  by_contra hle
  obtain ⟨t', ht', hneg⟩ : ∃ t' ∈ Ioo a b, f t' < 0 := by
    rcases (not_lt.1 hle).lt_or_eq with hlt | h0
    · exact ⟨t, ht, hlt⟩
    by_contra! hnn
    set q := φ t x
    have hz : rateAlong F.field h₀ q = 0 :=
      (show IsLocalMin f t from eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun u hu =>
        h0.trans_le (hnn u hu)).hasDerivAt_eq_zero (hd t)
    have hsq : s₀ q = 0 := (mul_eq_zero.1 (neg_eq_zero.1
      ((hrate' q h0).2.symm.trans hz))).resolve_left (hrate' q h0).1.ne'
    have hpos : 0 < rateAlong F.field s₀ q := by
      rw [rateAlong, hE.field_eq q h0.ge]
      exact F₀.rate_sign q h0 hsq
    obtain ⟨u, ⟨hu, hu'⟩, hu0⟩ := ((eventually_neg_of_touch F.contMDiff_field hφ hh₀.contMDiff hs₀
      h0 hsq (hh₀.regular q h0) hc.continuousAt hrate' hpos).and
        (eventually_nhdsWithin_of_eventually_nhds ((continuous_const_add t).continuousAt
          |>.preimage_mem_nhds (Ioo_mem_nhds (by simpa using ht.1) (by simpa using ht.2)))
          )).and (self_mem_nhdsWithin) |>.exists
    rw [← hφ.map_add, add_comm u t] at hu
    exact (hnn _ hu').not_gt hu
  obtain ⟨u₁, hu₁, h₁, hd₁⟩ := exists_zero_deriv_nonpos hd ht'.1 ha hneg
  obtain ⟨v, hv, h₂, hd₂⟩ := exists_zero_deriv_nonpos (f := fun u => f (-u))
    (f' := fun u => -rateAlong F.field h₀ (φ (-u) x))
    (fun u => by simpa [comp_def] using (hd (-u)).comp u (hasDerivAt_neg' u))
    (neg_lt_neg ht'.2) (by simpa [f] using hb) (by simpa [f] using hneg)
  set u₂ := -v
  have h12 : u₁ < u₂ := hu₁.2.trans (by simp only [u₂]; linarith [hv.2])
  have hH₁ : 0 ≤ F.height (φ u₁ x) := by
    have hs1 : 0 ≤ s₀ (φ u₁ x) := by
      rw [(hrate' _ h₁).2] at hd₁
      exact (mul_nonneg_iff_of_pos_left (hrate' _ h₁).1).1 (by linarith)
    rcases hs1.lt_or_eq with hlt | heq
    · exact ((hE.height_edge _ h₁).1.2 hlt).le
    · exact ((hE.height_edge _ h₁).2.2 heq.symm).ge
  have hH₂ : F.height (φ u₂ x) ≤ 0 := by
    have hd₂' : 0 ≤ rateAlong F.field h₀ (φ u₂ x) := neg_nonpos.1 hd₂
    rw [(hrate' _ h₂).2] at hd₂'
    by_contra hpos
    have := (hE.height_edge _ h₂).1.1 (not_le.1 hpos)
    nlinarith [mul_pos (hrate' _ h₂).1 this]
  have hsub : Icc u₁ u₂ ⊆ Icc a b :=
    Icc_subset_Icc hu₁.1 (by simp only [u₂]; linarith [hv.1])
  have hmono := F.monotoneOn_height hφ (convex_Icc u₁ u₂) fun u hu => hin u (hsub hu)
  set u₃ := (u₁ + u₂) / 2
  have hconst : ∀ u ∈ Icc u₁ u₂, F.height (φ u x) = F.height (φ u₁ x) := fun u hu =>
    le_antisymm ((hmono hu (right_mem_Icc.2 h12.le) hu.2).trans (hH₂.trans hH₁))
      (hmono (left_mem_Icc.2 h12.le) hu hu.1)
  have hu₃ : u₃ ∈ Ioo u₁ u₂ := ⟨by simp only [u₃]; linarith, by simp only [u₃]; linarith⟩
  have hH := (hφ.hasDerivAt_comp (F.contMDiff_height.mdifferentiable (by simp)) x u₃).unique
    ((hasDerivAt_const u₃ (F.height (φ u₁ x))).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds hu₃.1 hu₃.2) fun u hu => hconst u (Ioo_subset_Icc_self hu)))
  have h3 : 0 ≤ h (φ u₃ x) := hin _ (hsub (Ioo_subset_Icc_self hu₃))
  have hX : F.field (φ u₃ x) = 0 := by
    by_contra hne
    exact (F.increases _ h3 hne).ne' hH
  have hfix : ∀ u, φ u (φ u₃ x) = φ u₃ x := by
    rcases F.zeros _ h3 hX with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [← hk]; exact F.flow_low hφ k
    · rw [← hk]; exact F.flow_high hφ k
  have heq : ∀ u, φ u x = φ u₃ x := fun u => by
    rw [← sub_add_cancel u u₃, hφ.map_add, hfix]
  simp only [f, heq t'] at hneg
  rw [heq a] at ha
  exact hneg.not_ge ha

/-- An orbit from a zero in the cut to a point of the open cut is in the open cut. -/
theorem pos_of_mem_unstableIn {x r : N} (hr : 0 < h₀ r) (hx : x ∈ unstableIn h F.field r)
    (hx₀ : 0 < h₀ x) {t : ℝ} (ht : t ≤ 0) : 0 < h₀ (φ t x) := by
  obtain ⟨hp, hl⟩ := (mem_unstableIn_iff F.contMDiff_field hφ).1 hx
  obtain ⟨a, hat, ha⟩ := ((eventually_lt_atBot t).and (hl.eventually
    (hh₀.contMDiff.continuous.continuousAt.eventually (eventually_gt_nhds hr)))).exists
  rcases ht.lt_or_eq with hlt | rfl
  · exact hE.pos_Ioo hh₀ hs₀ hφ (fun u hu => (hp u hu.2).le) ha.le
      (by rw [hφ.map_zero]; exact hx₀.le) ⟨hat, hlt⟩
  · rwa [hφ.map_zero]

/-- An orbit from a point of the open cut into a zero in the cut is in the open cut. -/
theorem pos_of_mem_stableIn {x r : N} (hr : 0 < h₀ r) (hx : x ∈ stableIn h F.field r)
    (hx₀ : 0 < h₀ x) {t : ℝ} (ht : 0 ≤ t) : 0 < h₀ (φ t x) := by
  obtain ⟨hp, hl⟩ := (mem_stableIn_iff F.contMDiff_field hφ).1 hx
  obtain ⟨b, htb, hb⟩ := ((eventually_gt_atTop t).and (hl.eventually
    (hh₀.contMDiff.continuous.continuousAt.eventually (eventually_gt_nhds hr)))).exists
  rcases ht.lt_or_eq with hlt | rfl
  · exact hE.pos_Ioo hh₀ hs₀ hφ (fun u hu => (hp u hu.1).le)
      (by rw [hφ.map_zero]; exact hx₀.le) hb.le ⟨hlt, htb⟩
  · rwa [hφ.map_zero]

/-- The set out of a zero of the cut, inside the open cut. -/
theorem mem_unstableIn_child {x r : N} (hr : 0 < h₀ r) :
    x ∈ unstableIn h₀ F₀.field r ↔ x ∈ unstableIn h F.field r ∧ 0 < h₀ x := by
  constructor
  · rintro ⟨γ, hγ, hp, hx, hl⟩
    refine ⟨⟨γ, fun t ht => (hγ t ht).congr_mfderiv ?_, fun t ht => hE.side _ (hp t ht).le, hx,
      hl⟩, hx ▸ hp 0 self_mem_Iic⟩
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (1 : ℝ →L[ℝ] ℝ).smulRight v)
      (hE.field_eq _ (hp t ht).le).symm
  · rintro ⟨hx, hx₀⟩
    obtain ⟨hp, hl⟩ := (mem_unstableIn_iff F.contMDiff_field hφ).1 hx
    have hp₀ := fun t (ht : t ≤ (0 : ℝ)) => hE.pos_of_mem_unstableIn hh₀ hs₀ hφ hr hx hx₀ ht
    refine ⟨fun t => φ t x, fun t ht => ?_, fun t ht => hp₀ t ht, hφ.map_zero x, hl⟩
    refine ((hφ.isIntegralCurve x).isMIntegralCurveOn (Iic 0) t ht).congr_mfderiv ?_
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (1 : ℝ →L[ℝ] ℝ).smulRight v)
      (hE.field_eq _ (hp₀ t ht).le)

/-- The set into a zero of the cut, inside the open cut. -/
theorem mem_stableIn_child {x r : N} (hr : 0 < h₀ r) :
    x ∈ stableIn h₀ F₀.field r ↔ x ∈ stableIn h F.field r ∧ 0 < h₀ x := by
  constructor
  · rintro ⟨γ, hγ, hp, hx, hl⟩
    refine ⟨⟨γ, fun t ht => (hγ t ht).congr_mfderiv ?_, fun t ht => hE.side _ (hp t ht).le, hx,
      hl⟩, hx ▸ hp 0 self_mem_Ici⟩
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (1 : ℝ →L[ℝ] ℝ).smulRight v)
      (hE.field_eq _ (hp t ht).le).symm
  · rintro ⟨hx, hx₀⟩
    obtain ⟨hp, hl⟩ := (mem_stableIn_iff F.contMDiff_field hφ).1 hx
    have hp₀ := fun t (ht : 0 ≤ t) => hE.pos_of_mem_stableIn hh₀ hs₀ hφ hr hx hx₀ ht
    refine ⟨fun t => φ t x, fun t ht => ?_, fun t ht => hp₀ t ht, hφ.map_zero x, hl⟩
    refine ((hφ.isIntegralCurve x).isMIntegralCurveOn (Ici 0) t ht).congr_mfderiv ?_
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (1 : ℝ →L[ℝ] ℝ).smulRight v)
      (hE.field_eq _ (hp₀ t ht).le)

/-- The orbits between zeros of the cut are those of its flow. -/
theorem connection_child (i j : Fin F₀.size) :
    F.connection (lo (.inl i)) (hi (.inl j)) = F₀.connection i j := by
  ext x
  simp only [connection, mem_inter_iff, hE.low_child, hE.high_child,
    hE.mem_unstableIn_child hh₀ hs₀ hφ (F₀.low_zero i).1,
    hE.mem_stableIn_child hh₀ hs₀ hφ (F₀.high_zero j).1]
  refine ⟨fun ⟨hu, hst⟩ => ?_, fun ⟨hu, hst⟩ => ⟨hu.1, hst.1⟩⟩
  obtain ⟨hp, hl⟩ := (mem_unstableIn_iff F.contMDiff_field hφ).1 hu
  obtain ⟨hp', hl'⟩ := (mem_stableIn_iff F.contMDiff_field hφ).1 hst
  obtain ⟨a, ha0, ha⟩ := ((eventually_lt_atBot (0 : ℝ)).and (hl.eventually
    (hh₀.contMDiff.continuous.continuousAt.eventually
      (eventually_gt_nhds (F₀.low_zero i).1)))).exists
  obtain ⟨b, hb0, hb⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hl'.eventually
    (hh₀.contMDiff.continuous.continuousAt.eventually
      (eventually_gt_nhds (F₀.high_zero j).1)))).exists
  have hx₀ := hE.pos_Ioo hh₀ hs₀ hφ (fun u _ => (le_total u 0).elim
    (fun hu => (hp u hu).le) fun hu => (hp' u hu).le) ha.le hb.le ⟨ha0, hb0⟩
  rw [hφ.map_zero] at hx₀
  exact ⟨⟨hu, hx₀⟩, hst, hx₀⟩

/-- A regular point of the extended flow in the cut is one of the cut. -/
theorem mem_regular_child {x : N} (hx : x ∈ F.regular) (hx₀ : 0 < h₀ x) : x ∈ F₀.regular := by
  refine ⟨hx₀, ?_⟩
  rintro (hm | hm) <;> obtain ⟨k, hk | hk⟩ := mem_iUnion.1 hm
  · exact hx.2 (Or.inl (mem_iUnion.2 ⟨lo (.inl k), Or.inl (by
      rw [hE.low_child]; exact ((hE.mem_unstableIn_child hh₀ hs₀ hφ (F₀.low_zero k).1).1 hk).1)⟩))
  · exact hx.2 (Or.inl (mem_iUnion.2 ⟨lo (.inl k), Or.inr (by
      rw [hE.low_child]; exact ((hE.mem_stableIn_child hh₀ hs₀ hφ (F₀.low_zero k).1).1 hk).1)⟩))
  · exact hx.2 (Or.inr (mem_iUnion.2 ⟨hi (.inl k), Or.inl (by
      rw [hE.high_child]
      exact ((hE.mem_unstableIn_child hh₀ hs₀ hφ (F₀.high_zero k).1).1 hk).1)⟩))
  · exact hx.2 (Or.inr (mem_iUnion.2 ⟨hi (.inl k), Or.inr (by
      rw [hE.high_child]
      exact ((hE.mem_stableIn_child hh₀ hs₀ hφ (F₀.high_zero k).1).1 hk).1)⟩))

/-- Besides the regular points of the extended flow, the regular points of the cut are on the
long discs of the outer zeros. -/
theorem eq_or_mem_of_mem_regular {x : N} (hx : x ∈ F₀.regular) :
    x ∈ F.regular ∨ (∃ z, x ∈ unstableIn h F.field (F.low (lo (outer z)))) ∨
      ∃ z, x ∈ stableIn h F.field (F.high (hi (outer z))) := by
  rw [or_iff_not_imp_left]
  intro hn
  obtain ⟨hx₀, hx'⟩ := hx
  have hn' : x ∈ (⋃ i, unstableIn h F.field (F.low i) ∪ stableIn h F.field (F.low i)) ∪
      ⋃ j, unstableIn h F.field (F.high j) ∪ stableIn h F.field (F.high j) :=
    not_not.1 fun hne => hn ⟨hE.side x (le_of_lt hx₀), hne⟩
  rcases hn' with hm | hm <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hm
  · obtain ⟨k, rfl⟩ := lo.surjective k
    rcases k with k | z | z <;> rcases hk with hk | hk
    · exact absurd (Or.inl (mem_iUnion.2 ⟨k, Or.inl ((hE.mem_unstableIn_child hh₀ hs₀ hφ
        (F₀.low_zero k).1).2 ⟨hE.low_child k ▸ hk, hx₀⟩)⟩)) hx'
    · exact absurd (Or.inl (mem_iUnion.2 ⟨k, Or.inr ((hE.mem_stableIn_child hh₀ hs₀ hφ
        (F₀.low_zero k).1).2 ⟨hE.low_child k ▸ hk, hx₀⟩)⟩)) hx'
    · exact absurd hk (hE.off_cut z x (le_of_lt hx₀)).1
    · exact absurd hk (hE.off_cut z x (le_of_lt hx₀)).2.2.1
    · exact Or.inl ⟨z, hk⟩
    · exact absurd hk (hE.off_cut z x (le_of_lt hx₀)).2.2.2.2.1
  · obtain ⟨k, rfl⟩ := hi.surjective k
    rcases k with k | z | z <;> rcases hk with hk | hk
    · exact absurd (Or.inr (mem_iUnion.2 ⟨k, Or.inl ((hE.mem_unstableIn_child hh₀ hs₀ hφ
        (F₀.high_zero k).1).2 ⟨hE.high_child k ▸ hk, hx₀⟩)⟩)) hx'
    · exact absurd (Or.inr (mem_iUnion.2 ⟨k, Or.inr ((hE.mem_stableIn_child hh₀ hs₀ hφ
        (F₀.high_zero k).1).2 ⟨hE.high_child k ▸ hk, hx₀⟩)⟩)) hx'
    · exact absurd hk (hE.off_cut z x (le_of_lt hx₀)).2.2.2.1
    · exact absurd hk (hE.off_cut z x (le_of_lt hx₀)).2.1
    · exact absurd hk (hE.off_cut z x (le_of_lt hx₀)).2.2.2.2.2
    · exact Or.inr ⟨z, hk⟩

end NoReturn

end IsSlabExtension

end SideFlow

end Canon.Sutured
