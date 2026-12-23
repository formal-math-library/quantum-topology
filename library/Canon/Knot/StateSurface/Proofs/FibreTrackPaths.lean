/-
Paths of tracks in a flat chart of a surface.
-/
import Canon.Knot.StateSurface.Proofs.FibreTracks
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Paths of tracks

A strip gives a path of tracks.  In a chart with convex target in which the surface is the zero set
of the last coordinate, a half of the chart starts into one side along the whole trace of the
surface, and two tracks in that half are joined by a straight strip.

## Main results

* `SkeinStructure.StateSurface.joinedIn_track_of_strip`
* `SkeinStructure.StateSurface.eventually_half_mem`
* `SkeinStructure.StateSurface.joinedIn_track_of_chart`
* `SkeinStructure.StateSurface.exists_chartTrack`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace SkeinStructure.StateSurface

variable {M : Type*} [TopologicalSpace M] {F K U V : Set M} {A : Set M}

/-- A strip off the surface whose rows start into the side is a path of tracks. -/
theorem joinedIn_track_of_strip (Γ : C(I × I, M)) (h0 : ∀ s, Γ (s, 0) ∈ F \ K)
    (hoff : ∀ s t, t ≠ 0 → Γ (s, t) ∉ F) (hU : ∀ s, ∀ᶠ t in 𝓝[≠] (0 : I), Γ (s, t) ∈ U)
    (hA : ∀ s, Γ (s, 1) ∈ A) {β β' : Track F K U} (hβ : ∀ t, Γ (0, t) = β.1 t)
    (hβ' : ∀ t, Γ (1, t) = β'.1 t) : JoinedIn {b : Track F K U | b.1 1 ∈ A} β β' :=
  ⟨{ toFun := fun s => ⟨Γ.curry s, h0 s, hoff s, hU s⟩
     continuous_toFun := Γ.curry.continuous.subtype_mk _
     source' := Subtype.ext (ContinuousMap.ext hβ)
     target' := Subtype.ext (ContinuousMap.ext hβ') }, hA⟩

section Chart

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (e : OpenPartialHomeomorph M (W × ℝ)) {ε : ℝ}

/-- The half of a chart on the side of the sign `ε`. -/
def chartHalf (ε : ℝ) : Set M := {q | q ∈ e.source ∧ 0 < ε * (e q).2}

variable {e}

omit [NormedSpace ℝ W] in
/-- The half of a chart is open. -/
theorem isOpen_chartHalf : IsOpen (chartHalf e ε) :=
  e.isOpen_inter_preimage (isOpen_lt continuous_const (continuous_const.mul continuous_snd))

/-- A half of a chart with convex target is connected. -/
theorem isPreconnected_chartHalf (hconv : Convex ℝ e.target) (ε : ℝ) :
    IsPreconnected (chartHalf e ε) := by
  have h : chartHalf e ε = e.symm '' (e.target ∩ {w | 0 < ε * w.2}) := by
    ext q
    constructor
    · exact fun ⟨hq, h⟩ => ⟨e q, ⟨e.map_source hq, h⟩, e.left_inv hq⟩
    · rintro ⟨w, ⟨hw, h⟩, rfl⟩
      exact ⟨e.map_target hw, by rwa [e.right_inv hw]⟩
  rw [h]
  exact (hconv.inter
    (convex_halfSpace_gt (ε • LinearMap.snd ℝ W ℝ).isLinear 0)).isPreconnected.image _
      (e.continuousOn_symm.mono inter_subset_left)

omit [NormedSpace ℝ W] in
/-- A point of the surface in a chart is adherent to each half. -/
theorem mem_closure_chartHalf (hε : ε ≠ 0) {p : M} (hp : p ∈ e.source) (hp0 : (e p).2 = 0) :
    p ∈ closure (chartHalf e ε) := by
  rw [mem_closure_iff_nhds]
  intro O hO
  have hc : Tendsto (fun r : ℝ => ((e p).1, ε * r)) (𝓝[>] 0) (𝓝 (e p)) := by
    have h : Continuous fun r : ℝ => ((e p).1, ε * r) := by fun_prop
    have := h.tendsto 0
    rw [show ((e p).1, ε * (0 : ℝ)) = e p from Prod.ext rfl (by simp [hp0])] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ((e p).1, ε * r) ∈ e.target ∧
      e.symm ((e p).1, ε * r) ∈ O :=
    hc.eventually ((e.open_target.eventually_mem (e.map_source hp)).and
      ((e.continuousAt_symm (e.map_source hp)).preimage_mem_nhds (by rwa [e.left_inv hp])))
  obtain ⟨r, ⟨hrt, hrO⟩, hr⟩ :=
    (hev.and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  refine ⟨_, hrO, e.map_target hrt, ?_⟩
  rw [e.right_inv hrt, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 hε) hr

/-- Near a point with two sides a half of a chart runs in a connected set off the surface. -/
theorem exists_preconnected_half (hflat : ∀ q ∈ e.source, q ∈ F ↔ (e q).2 = 0) {p : M}
    (hp : p ∈ e.source) {N : Set M} (hN : N ∈ 𝓝 p) (hNsub : N \ F ⊆ U ∪ V) :
    ∃ O H, IsOpen O ∧ p ∈ O ∧ IsPreconnected H ∧ H ⊆ U ∪ V ∧ O ∩ chartHalf e ε ⊆ H := by
  have hw := e.map_source hp
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (e.open_target.mem_nhds hw)
    ((e.continuousAt_symm hw).preimage_mem_nhds (by rwa [e.left_inv hp])))
  refine ⟨_, e.symm '' (Metric.ball (e p) r ∩ {w | 0 < ε * w.2}),
    e.isOpen_inter_preimage Metric.isOpen_ball, ⟨hp, Metric.mem_ball_self hr⟩,
    (((convex_ball _ r).inter (convex_halfSpace_gt
      (ε • LinearMap.snd ℝ W ℝ).isLinear 0)).isPreconnected).image _
        (e.continuousOn_symm.mono fun x hx => (hball hx.1).1), ?_,
    fun q hq => ⟨e q, ⟨hq.1.2, hq.2.2⟩, e.left_inv hq.1.1⟩⟩
  rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
  refine hNsub ⟨(hball hx).2, fun hF => ?_⟩
  have := (hflat _ (e.map_target (hball hx).1)).1 hF
  rw [e.right_inv (hball hx).1] at this
  exact absurd hx0 (by simp [this])

/-- A half of a chart with convex target starts into the same side along the surface. -/
theorem eventually_half_mem (hconv : Convex ℝ e.target)
    (hflat : ∀ q ∈ e.source, q ∈ F ↔ (e q).2 = 0)
    (hK : ∀ q ∈ e.source, q ∉ K) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hN : ∀ x ∈ F \ K, ∃ N ∈ 𝓝 x, N \ F ⊆ U ∪ V) (hε : ε ≠ 0) {p q : M}
    (hp : p ∈ e.source) (hpF : p ∈ F) (h : ∀ᶠ r in 𝓝 p, r ∈ chartHalf e ε → r ∈ U)
    (hq : q ∈ e.source) (hqF : q ∈ F) : ∀ᶠ r in 𝓝 q, r ∈ chartHalf e ε → r ∈ U := by
  let S : Set (W × ℝ) := e.target ∩ {w | w.2 = 0}
  have hSc : IsPreconnected S := (hconv.inter fun x (hx : x.2 = 0) y (hy : y.2 = 0) a b _ _ _ => by
    show (a • x + b • y).2 = 0
    simp [hx, hy]).isPreconnected
  let G : Set M → Set (W × ℝ) := fun O => {w | ∀ᶠ r in 𝓝 (e.symm w), r ∈ chartHalf e ε → r ∈ O}
  -- near each point of the surface the half is in one of the two sides
  have hloc : ∀ w ∈ S, ∀ᶠ w' in 𝓝[S] w, (w' ∈ G U ↔ w ∈ G U) := by
    rintro w ⟨hw, hw0⟩
    have hwF : e.symm w ∈ F :=
      (hflat _ (e.map_target hw)).2 (by rw [e.right_inv hw]; exact hw0)
    obtain ⟨N, hN, hNsub⟩ := hN _ ⟨hwF, hK _ (e.map_target hw)⟩
    obtain ⟨O, H, hOo, hwO, hHc, hHsub, hOH⟩ :=
      exists_preconnected_half hflat (e.map_target hw) hN hNsub (ε := ε)
    have hnear : ∀ w' ∈ e.symm ⁻¹' O ∩ S,
        (w' ∈ G U ↔ H ⊆ U) := by
      rintro w' ⟨hw', hw't, hw'0⟩
      have hO : ∀ᶠ x in 𝓝 (e.symm w'), x ∈ chartHalf e ε → x ∈ H := by
        filter_upwards [hOo.mem_nhds hw'] with x hx hxh using hOH ⟨hx, hxh⟩
      constructor
      · intro hG
        have hcl : e.symm w' ∈ closure (chartHalf e ε) := mem_closure_chartHalf hε
          (e.map_target hw't) (by rw [e.right_inv hw't]; exact hw'0)
        obtain ⟨x, ⟨hxU, hxH⟩, hxh⟩ := mem_closure_iff_nhds.1 hcl _ (hG.and hO)
        refine hHc.subset_left_of_subset_union hU hV hUV hHsub ⟨x, hxH hxh, hxU hxh⟩
      · intro hHU
        exact hO.mono fun x hx hxh => hHU (hx hxh)
    filter_upwards [nhdsWithin_le_nhds ((e.continuousAt_symm hw).preimage_mem_nhds
      (hOo.mem_nhds hwO)), self_mem_nhdsWithin] with w' hw' hw'S
    rw [hnear w' ⟨hw', hw'S⟩, hnear w ⟨hwO, hw, hw0⟩]
  have hconst := hSc.induction₂ (fun a b => a ∈ G U ↔ b ∈ G U) (fun x hx => (hloc x hx).mono
    fun _ => Iff.symm) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm)
    (⟨e.map_source hp, (hflat p hp).1 hpF⟩ : e p ∈ S)
    (⟨e.map_source hq, (hflat q hq).1 hqF⟩ : e q ∈ S)
  have := hconst.1 (show e p ∈ G U by simpa [G, e.left_inv hp] using h)
  simpa [G, e.left_inv hq] using this

/-- Two tracks in one half of a chart with convex target are joined through that half. -/
theorem joinedIn_track_of_chart (hconv : Convex ℝ e.target)
    (hflat : ∀ q ∈ e.source, q ∈ F ↔ (e q).2 = 0) (hK : ∀ q ∈ e.source, q ∉ K)
    (hεU : ∀ q ∈ e.source, q ∈ F → ∀ᶠ r in 𝓝 q, r ∈ chartHalf e ε → r ∈ U)
    (β β' : Track F K U) (hβ : β.1 0 ∈ e.source) (hβ' : β'.1 0 ∈ e.source)
    (hh : ∀ t, t ≠ 0 → β.1 t ∈ chartHalf e ε) (hh' : ∀ t, t ≠ 0 → β'.1 t ∈ chartHalf e ε) :
    JoinedIn {b : Track F K U | b.1 1 ∈ chartHalf e ε} β β' := by
  have hsrc : ∀ {b : Track F K U}, b.1 0 ∈ e.source → (∀ t, t ≠ 0 → b.1 t ∈ chartHalf e ε) →
      ∀ t, b.1 t ∈ e.source := fun h0 h t => by
    by_cases ht : t = 0
    · exact ht ▸ h0
    · exact (h t ht).1
  let w : I × I → W × ℝ := fun x =>
    (1 - (x.1 : ℝ)) • e (β.1 x.2) + (x.1 : ℝ) • e (β'.1 x.2)
  have hw : ∀ x, w x ∈ e.target := fun x =>
    hconv (e.map_source (hsrc hβ hh _)) (e.map_source (hsrc hβ' hh' _))
      (sub_nonneg.2 x.1.2.2) x.1.2.1 (by ring)
  have hwc : Continuous w := by
    have h1 : Continuous fun x : I × I => e (β.1 x.2) :=
      e.continuousOn.comp_continuous (by fun_prop) fun x => hsrc hβ hh _
    have h2 : Continuous fun x : I × I => e (β'.1 x.2) :=
      e.continuousOn.comp_continuous (by fun_prop) fun x => hsrc hβ' hh' _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul h1).add
      ((continuous_subtype_val.comp continuous_fst).smul h2)
  let Γ : C(I × I, M) := ⟨fun x => e.symm (w x), e.continuousOn_symm.comp_continuous hwc hw⟩
  have hw2 : ∀ s t, t ≠ 0 → 0 < ε * (w (s, t)).2 := fun s t ht => by
    have h := (convex_Ioi (0 : ℝ)) (hh t ht).2 (hh' t ht).2 (sub_nonneg.2 s.2.2) s.2.1
      (sub_add_cancel 1 (s : ℝ))
    simp only [w, smul_eq_mul, Prod.smul_snd, Prod.snd_add, mem_Ioi] at h ⊢
    linarith
  have hΓh : ∀ s t, t ≠ 0 → Γ (s, t) ∈ chartHalf e ε := fun s t ht =>
    ⟨e.map_target (hw _), by simpa [Γ, e.right_inv (hw _)] using hw2 s t ht⟩
  have hΓ0 : ∀ s, Γ (s, 0) ∈ F := fun s => (hflat _ (e.map_target (hw _))).2 (by
    have h1 := (hflat _ hβ).1 β.2.1.1
    have h2 := (hflat _ hβ').1 β'.2.1.1
    show (e (e.symm (w (s, 0)))).2 = 0
    rw [e.right_inv (hw _)]
    simp [w, h1, h2])
  refine joinedIn_track_of_strip Γ (fun s => ⟨hΓ0 s, hK _ (e.map_target (hw _))⟩)
    (fun s t ht hF => absurd (hΓh s t ht).2
      (by simp [(hflat _ (hΓh s t ht).1).1 hF]))
    (fun s => ?_) (fun s => hΓh s 1 one_ne_zero) (fun t => ?_) fun t => ?_
  · have hc : Continuous fun t => Γ (s, t) := by fun_prop
    filter_upwards [nhdsWithin_le_nhds ((hc.tendsto 0).eventually
      (hεU _ (e.map_target (hw _)) (hΓ0 s))), self_mem_nhdsWithin] with t ht htne
    exact ht (hΓh s t htne)
  · simp [Γ, w, e.left_inv (hsrc hβ hh t)]
  · simp [Γ, w, e.left_inv (hsrc hβ' hh' t)]

omit [NormedSpace ℝ W] in
/-- At a point of the surface in a chart there is a track into each half inside a given
neighbourhood. -/
theorem exists_chartTrack (hflat : ∀ q ∈ e.source, q ∈ F ↔ (e q).2 = 0) (hε : ε ≠ 0) {p : M}
    (hp : p ∈ e.source) (hpF : p ∈ F) (hpK : p ∉ K)
    (hpU : ∀ᶠ r in 𝓝 p, r ∈ chartHalf e ε → r ∈ U) {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ β : Track F K U, β.1 0 = p ∧ (∀ t, β.1 t ∈ O) ∧ ∀ t, t ≠ 0 → β.1 t ∈ chartHalf e ε := by
  have hp0 : (e p).2 = 0 := (hflat p hp).1 hpF
  have hc : Continuous fun r : ℝ => ((e p).1, ε * r) := by fun_prop
  have h00 : ((e p).1, ε * (0 : ℝ)) = e p := by rw [mul_zero, ← hp0]
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ((e p).1, ε * r) ∈ e.target ∧ e.symm ((e p).1, ε * r) ∈ O :=
    (h00 ▸ hc.tendsto 0).eventually ((e.open_target.eventually_mem (e.map_source hp)).and
      ((e.continuousAt_symm (e.map_source hp)).preimage_mem_nhds (by rwa [e.left_inv hp])))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem : ∀ t : I, ((e p).1, ε * (δ / 2 * t)) ∈ e.target ∧
      e.symm ((e p).1, ε * (δ / 2 * t)) ∈ O := fun t => hball (by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (half_pos hδ), abs_of_nonneg t.2.1]
    nlinarith [t.2.2])
  let β : C(I, M) := ⟨fun t => e.symm ((e p).1, ε * (δ / 2 * t)),
    e.continuousOn_symm.comp_continuous (by fun_prop) fun t => (hmem t).1⟩
  have hβ0 : β 0 = p := by
    show e.symm ((e p).1, ε * (δ / 2 * ((0 : I) : ℝ))) = p
    rw [Icc.coe_zero, mul_zero, h00, e.left_inv hp]
  have hh : ∀ t, t ≠ 0 → β t ∈ chartHalf e ε := fun t ht => ⟨e.map_target (hmem t).1, by
    have ht0 : (0 : ℝ) < t := t.2.1.lt_of_ne fun h => ht (Subtype.ext h.symm)
    show 0 < ε * (e (e.symm ((e p).1, ε * (δ / 2 * t)))).2
    rw [e.right_inv (hmem t).1]
    show 0 < ε * (ε * (δ / 2 * t))
    rw [← mul_assoc ε]
    exact mul_pos (mul_self_pos.2 hε) (mul_pos (half_pos hδ) ht0)⟩
  refine ⟨⟨β, ⟨hβ0.symm ▸ hpF, hβ0.symm ▸ hpK⟩, fun t ht hF => ?_, ?_⟩, hβ0, fun t => (hmem t).2,
    hh⟩
  · exact absurd (hh t ht).2 (by simp [(hflat _ (hh t ht).1).1 hF])
  · filter_upwards [nhdsWithin_le_nhds ((β.continuous.tendsto 0).eventually (hβ0.symm ▸ hpU)),
      self_mem_nhdsWithin] with t ht htne
    exact ht (hh t htne)

end Chart

end SkeinStructure.StateSurface
