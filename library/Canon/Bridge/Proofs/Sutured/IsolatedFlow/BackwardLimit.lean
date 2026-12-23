/-
Backward limits of orbits that stay in the side.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.EdgeFlow

/-!
# Backward limits in a side

With a height that increases along the field in the side and finitely many zeros there, an orbit
that stays in the side backwards tends to one of the zeros, which is in the open side.

## Main results

* `Canon.Sutured.IsEdgeFlow.exists_tendsto_atBot`
* `Canon.Sutured.IsEdgeFlow.exists_mem_exitTrace`
* `Canon.Sutured.mem_unstableIn_of_flow`, `Canon.Sutured.mem_stableIn_of_flow`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A curve in a compact space all of whose cluster points at `-∞` are among finitely many points
tends to one of them. -/
theorem exists_tendsto_atBot_of_cluster {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] {c : ℝ → Y} (hc : Continuous c) {C : Set Y} (hC : C.Finite)
    (h : ∀ z, MapClusterPt z atBot c → z ∈ C) : ∃ p ∈ C, Tendsto c atBot (𝓝 p) := by
  obtain ⟨V, hV, hdisj⟩ := hC.t2_separation
  have hU : IsOpen (⋃ p ∈ C, V p) := isOpen_biUnion fun p _ => (hV p).2
  have hev : ∀ᶠ t in atBot, c t ∈ ⋃ p ∈ C, V p := by
    by_contra hne
    have : (map c atBot ⊓ 𝓟 (⋃ p ∈ C, V p)ᶜ).NeBot := by
      refine inf_principal_neBot_iff.2 fun U hU => ?_
      obtain ⟨t, ht, htU⟩ := ((not_eventually.1 hne).and_eventually (mem_map.1 hU)).exists
      exact ⟨_, htU, ht⟩
    obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace (map c atBot ⊓ 𝓟 (⋃ p ∈ C, V p)ᶜ)
    refine hU.isClosed_compl.closure_subset (mem_closure_iff_clusterPt.2
      (hz.mono inf_le_right)) (mem_biUnion (h z (hz.mono inf_le_left)) (hV z).1)
  obtain ⟨T, hT⟩ := eventually_atBot.1 hev
  obtain ⟨p, hp, hpT⟩ := mem_iUnion₂.1 (hT T le_rfl)
  have hin : ∀ t ≤ T, c t ∈ V p := by
    intro t ht
    have hsub : c '' Iic T ⊆ V p ∪ ⋃ q ∈ C \ {p}, V q := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨q, hq, huq⟩ := mem_iUnion₂.1 (hT u hu)
      by_cases hqp : q = p
      · exact Or.inl (hqp ▸ huq)
      · exact Or.inr (mem_biUnion ⟨hq, hqp⟩ huq)
    have hd : Disjoint (V p) (⋃ q ∈ C \ {p}, V q) := by
      simp only [disjoint_iUnion_right]
      exact fun q hq => hdisj hp hq.1 (fun e => hq.2 e.symm)
    exact (isPreconnected_Iic.image c hc.continuousOn).subset_left_of_subset_union (hV p).2
      (isOpen_biUnion fun q _ => (hV q).2) hd hsub
      ⟨_, mem_image_of_mem _ (mem_Iic.2 le_rfl), hpT⟩ (mem_image_of_mem _ (mem_Iic.2 ht))
  refine ⟨p, hp, tendsto_nhds_of_unique_mapClusterPt fun z hz => ?_⟩
  by_contra hzp
  obtain ⟨t, ht, ht'⟩ := ((mapClusterPt_iff_frequently.1 hz (V z) ((hV z).2.mem_nhds (hV z).1))
    |>.and_eventually (eventually_le_atBot T)).exists
  exact (hdisj (h z hz) hp hzp).notMem_of_mem_left ht (hin t ht')

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A point whose backward orbit is in the open side and tends to `p` is on the disc out of
`p`. -/
theorem mem_unstableIn_of_flow {h : N → ℝ}
    {X : N → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → N → N} (hφ : IsFlowOf φ X) {x p : N}
    (hpos : ∀ t ≤ 0, 0 < h (φ t x)) (hlim : Tendsto (fun t => φ t x) atBot (𝓝 p)) :
    x ∈ unstableIn h X p :=
  ⟨fun t => φ t x, (hφ.isIntegralCurve x).isMIntegralCurveOn _, fun t ht => hpos t ht,
    hφ.map_zero x, hlim⟩

/-- A point whose forward orbit is in the open side and tends to `p` is on the disc into `p`. -/
theorem mem_stableIn_of_flow {h : N → ℝ}
    {X : N → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → N → N} (hφ : IsFlowOf φ X) {x p : N}
    (hpos : ∀ t, 0 ≤ t → 0 < h (φ t x)) (hlim : Tendsto (fun t => φ t x) atTop (𝓝 p)) :
    x ∈ stableIn h X p :=
  ⟨fun t => φ t x, (hφ.isIntegralCurve x).isMIntegralCurveOn _, fun t ht => hpos t ht,
    hφ.map_zero x, hlim⟩

namespace IsEdgeFlow

variable [T2Space N] {h s f : N → ℝ} {X : N → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → N → N}

omit [T2Space N] in
/-- The zeros of the field in the side are in the open side. -/
theorem pos_of_field_eq_zero (hE : IsEdgeFlow h s X φ) {p : N} (hp : 0 ≤ h p) (hX : X p = 0) :
    0 < h p := by
  refine hp.lt_of_ne fun h0 => ?_
  obtain ⟨c, -, hr⟩ := hE.rate_edge
  have hz : ∀ u : N → ℝ, rateAlong X u p = 0 := fun u => by
    show (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u p) (X p) = 0
    rw [hX, map_zero]
  have hs : s p = 0 := by
    have := (hr p h0.symm).2
    rw [hz, eq_comm, neg_eq_zero, mul_eq_zero] at this
    exact this.resolve_left (hr p h0.symm).1.ne'
  exact (hE.rate_sign p h0.symm hs).ne' (hz s)

/-- The field does not vanish along an orbit through a point where it does not. -/
theorem field_flow_ne_zero (hE : IsEdgeFlow h s X φ) {x : N} (hx : X x ≠ 0) (t : ℝ) :
    X (φ t x) ≠ 0 := fun h0 => hx <| by
  have h1 := hE.isFlow.eq_self_of_field_eq_zero hE.contMDiff_field h0 (-t)
  rw [← hE.isFlow.map_add, neg_add_cancel, hE.isFlow.map_zero] at h1
  exact h1 ▸ h0

/-- The height increases along a piece of a non-constant orbit in the side. -/
theorem height_lt (hE : IsEdgeFlow h s X φ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hinc : ∀ y, 0 ≤ h y → X y ≠ 0 → 0 < rateAlong X f y) {x : N} (hx : X x ≠ 0) {a b : ℝ}
    (hab : a < b) (hin : ∀ t ∈ Icc a b, 0 ≤ h (φ t x)) : f (φ a x) < f (φ b x) := by
  have hd : ∀ t, HasDerivAt (fun u => f (φ u x)) (rateAlong X f (φ t x)) t :=
    fun t => hE.isFlow.hasDerivAt_comp (hf.mdifferentiable (by simp)) x t
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t ht => ?_) (left_mem_Icc.2 hab.le)
    (right_mem_Icc.2 hab.le) hab
  rw [(hd t).deriv]
  exact hinc _ (hin t (interior_subset ht)) (hE.field_flow_ne_zero hx t)

/-- An orbit that stays in the side backwards tends backwards to a zero in the open side. -/
theorem exists_tendsto_atBot [CompactSpace N] (hE : IsEdgeFlow h s X φ)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hinc : ∀ y, 0 ≤ h y → X y ≠ 0 → 0 < rateAlong X f y)
    (hfin : {y | 0 ≤ h y ∧ X y = 0}.Finite) {x : N} (hin : ∀ t ≤ 0, 0 ≤ h (φ t x)) :
    ∃ p, 0 < h p ∧ X p = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 p) := by
  by_cases hx : X x = 0
  · refine ⟨x, hE.pos_of_field_eq_zero (by simpa [hE.isFlow.map_zero] using hin 0 le_rfl) hx, hx,
      ?_⟩
    simp only [hE.isFlow.eq_self_of_field_eq_zero hE.contMDiff_field hx]
    exact tendsto_const_nhds
  suffices hcl : ∀ z, MapClusterPt z atBot (fun t => φ t x) → 0 ≤ h z ∧ X z = 0 by
    obtain ⟨p, hp, hlim⟩ := exists_tendsto_atBot_of_cluster (hE.continuous_orbit x) hfin hcl
    exact ⟨p, hE.pos_of_field_eq_zero hp.1 hp.2, hp.2, hlim⟩
  set g : ℝ → ℝ := fun t => f (φ (min t 0) x) with hg
  have hmono : Monotone g := fun a b hab => by
    rcases (min_le_min_right (0 : ℝ) hab).lt_or_eq with h' | h'
    · exact (hE.height_lt hf hinc hx h' fun t ht => hin t (ht.2.trans (min_le_right _ _))).le
    · simp [hg, h']
  have hbdd : BddBelow (range g) := by
    refine (isCompact_range hf.continuous).bddBelow.mono ?_
    rintro - ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  have hL : Tendsto (fun t => f (φ t x)) atBot (𝓝 (⨅ t, g t)) :=
    (tendsto_atBot_ciInf hmono hbdd).congr'
      ((eventually_le_atBot 0).mono fun t ht => by simp [hg, ht])
  intro z hz
  have hzu : ∀ u, MapClusterPt (φ u z) atBot (fun t => φ (u + t) x) := fun u => by
    simp only [hE.isFlow.map_add]
    exact hz.continuousAt_comp (f := φ u) (hE.continuous_time u).continuousAt
  have hside : ∀ u, 0 ≤ h (φ u z) := fun u => by
    have hcl' : IsClosed {y | 0 ≤ h y} :=
      isClosed_le continuous_const hE.side.contMDiff.continuous
    refine hcl'.closure_subset (mem_closure_iff_clusterPt.2 (ClusterPt.mono (hzu u) (le_principal_iff.2 ?_)))
    refine mem_map.2 ?_
    filter_upwards [eventually_le_atBot (-u)] with t ht
    exact hin _ (by linarith)
  have hval : ∀ u, f (φ u z) = ⨅ t, g t := fun u =>
    eq_of_nhds_neBot (ClusterPt.mono ((hzu u).continuousAt_comp hf.continuous.continuousAt)
      (hL.comp (tendsto_atBot_add_const_left _ u tendsto_id)))
  refine ⟨by simpa [hE.isFlow.map_zero] using hside 0, ?_⟩
  by_contra hzX
  exact (hE.height_lt hf hinc hzX zero_lt_one fun t _ => hside t).ne
    ((hval 0).trans (hval 1).symm)

/-- Every point of the edge whose backward orbit stays in the side is on the exit trace of a zero
in the open side. -/
theorem exists_mem_exitTrace [CompactSpace N] (hE : IsEdgeFlow h s X φ)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hinc : ∀ y, 0 ≤ h y → X y ≠ 0 → 0 < rateAlong X f y)
    (hfin : {y | 0 ≤ h y ∧ X y = 0}.Finite) {x : N} (hx : x ∈ backwardInside h φ) :
    ∃ p, 0 < h p ∧ X p = 0 ∧ x ∈ exitTrace h φ p := by
  obtain ⟨p, hp, hXp, hlim⟩ := hE.exists_tendsto_atBot hf hinc hfin hx.2
  exact ⟨p, hp, hXp, hx.1, (hE.pos_of_mem hx).2, hlim⟩

end IsEdgeFlow

end Canon.Sutured

end
