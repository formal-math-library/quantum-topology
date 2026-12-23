import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Inner
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Outer
import Canon.Lemmas.PlanarAlgebra.BoxTangles
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.AllTangles

/-!
# Normal position of tangles in the standard box

An isotopy that fixes the boundary of the standard box makes the strings of a tangle vertical near
its upper and its lower edge. For suitable charts of the inner boxes, the strings run on the rays
from the centres near these boxes.

## Main results

* `Checks.BoxTangle.exists_isNormal`.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open scoped ContDiff InnerProductSpace

noncomputable section

namespace Checks.BoxTangle

namespace IsBoxIsotopy

variable {k : ℕ} {Φ : ℝ → ℂ ≃ₜ ℂ}

/-- An isotopy that fixes the boundary of the box preserves the open box. -/
theorem mem_interior_iff (hΦ : IsBoxIsotopy k Φ) (t : ℝ) {z : ℂ} :
    Φ t z ∈ interior (standardBox k) ↔ z ∈ interior (standardBox k) := by
  by_cases hz : z ∈ frontier (standardBox k)
  · rw [hΦ.boundary t z hz]
  have hc : Continuous fun s => Φ s z :=
    hΦ.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hS : IsClopen ((fun s => Φ s z) ⁻¹' interior (standardBox k)) := by
    refine ⟨?_, isOpen_interior.preimage hc⟩
    convert (isClosed_standardBox k).preimage hc using 1
    refine (preimage_mono interior_subset).antisymm fun s h => by_contra fun h' => hz ?_
    have hs : Φ s z ∈ frontier (standardBox k) := (isClosed_standardBox k).frontier_eq ▸ ⟨h, h'⟩
    rwa [← (Φ s).injective (hΦ.boundary s _ hs)]
  have h0 : (0 : ℝ) ∈ (fun s => Φ s z) ⁻¹' interior (standardBox k) ↔
      z ∈ interior (standardBox k) := by rw [mem_preimage, hΦ.zero]
  exact ⟨fun h => h0.1 ((hS.eq_univ ⟨t, h⟩).ge (mem_univ 0)),
    fun h => (hS.eq_univ ⟨0, h0.2 h⟩).ge (mem_univ t)⟩

/-- An isotopy that fixes the boundary of the box preserves the box. -/
theorem mem_standardBox_iff (hΦ : IsBoxIsotopy k Φ) (t : ℝ) {z : ℂ} :
    Φ t z ∈ standardBox k ↔ z ∈ standardBox k := by
  have hB := isClosed_standardBox k
  rw [← hB.closure_eq, closure_eq_interior_union_frontier, mem_union, mem_union,
    hΦ.mem_interior_iff]
  refine or_congr_right ⟨fun h => ?_, fun h => (hΦ.boundary t z h).symm ▸ h⟩
  rwa [← (Φ t).injective (hΦ.boundary t _ h)]

end IsBoxIsotopy

section Network

variable {N : PlanarNetwork} {k : ℕ} (hN : N.IsPlanarTangle k (N.carrier ∩ standardBox k))

include hN

/-- The strings of a tangle meet the boundary of the box in the marked points. -/
theorem mem_carrier_of_mem_frontier {z : ℂ} (hz : z ∈ frontier (standardBox k)) :
    z ∈ N.carrier ↔ z ∈ range (standardBoxMark k) := by
  rw [← hN.2.1]
  exact ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩

/-- The boxes of a network do not meet the boundary of the box. -/
theorem disjoint_frontier : Disjoint (boxUnion N.size N.chart) (frontier (standardBox k)) :=
  disjoint_left.2 fun _ hz hf => disjoint_left.1 N.interior
    (hN.2.2.1 ((mem_carrier_of_mem_frontier hN hf).1 (.inr hz))) hz

/-- The boxes of a tangle lie in the open box. -/
theorem box_subset_interior {i : Fin N.b}
    (hi : (N.chart i '' standardBox (N.size i) ∩ standardBox k).Nonempty) :
    N.chart i '' standardBox (N.size i) ⊆ interior (standardBox k) := by
  have hd := (disjoint_frontier hN).mono_left
    (subset_iUnion (fun i => N.chart i '' standardBox (N.size i)) i)
  have hi' : ∀ z ∈ N.chart i '' standardBox (N.size i), z ∈ standardBox k →
      z ∈ interior (standardBox k) := fun z hz hb => by_contra fun h =>
    disjoint_left.1 hd hz ((isClosed_standardBox k).frontier_eq ▸ ⟨hb, h⟩)
  have hc : IsPreconnected (standardBox (N.size i)) :=
    (((convex_Icc (0 : ℝ) (N.size i + 1)).is_linear_preimage Complex.reLm.isLinear).inter
      ((convex_Icc (0 : ℝ) 1).is_linear_preimage Complex.imLm.isLinear)).isPreconnected
  obtain ⟨w, hw, hwk⟩ := hi
  refine (hc.image _ (N.chart i).continuous.continuousOn).subset_left_of_subset_union
    isOpen_interior (isClosed_standardBox k).isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) (fun z hz => ?_) ⟨w, hw, hi' w hw hwk⟩
  by_cases h : z ∈ standardBox k
  exacts [.inl (hi' z hz h), .inr h]

end Network

/-- Finitely many disjoint compact subsets of an open set have disjoint neighbourhoods in it. -/
theorem exists_disjoint_neighbourhoods {ι : Type*} [Finite ι] {K : ι → Set ℂ} {V : Set ℂ}
    (hK : ∀ i, IsCompact (K i)) (hd : Pairwise fun i j => Disjoint (K i) (K j)) (hV : IsOpen V)
    (hKV : ∀ i, K i ⊆ V) : ∃ U : ι → Set ℂ, (∀ i, IsOpen (U i)) ∧ (∀ i, K i ⊆ U i) ∧
      (∀ i, U i ⊆ V) ∧ Pairwise fun i j => Disjoint (U i) (U j) := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, thickening δ (K i) ⊆ V := eventually_all.2 fun i => by
    obtain ⟨δ, hδ, h⟩ := (hK i).exists_thickening_subset_open hV (hKV i)
    filter_upwards [Ioc_mem_nhdsGT hδ] with r hr using (thickening_mono hr.2 _).trans h
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j →
      Disjoint (thickening δ (K i)) (thickening δ (K j)) := eventually_all.2 fun i =>
    eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hij => by
      obtain ⟨δ, hδ, h⟩ := (hd hij).exists_thickenings (hK i) (hK j).isClosed
      filter_upwards [Ioc_mem_nhdsGT hδ] with r hr using
        h.mono (thickening_mono hr.2 _) (thickening_mono hr.2 _)
  obtain ⟨δ, ⟨h3, h4⟩, hδ⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  exact ⟨fun i => thickening δ (K i), fun _ => isOpen_thickening,
    fun _ => self_subset_thickening hδ _, h3, fun i j => h4 i j⟩

/-- An end point of an arc is not an inner point of a straight piece of the curves. -/
theorem not_eventually_mem_support (C : CurveSystem) (x : Fin C.m × Bool) {d : ℂ} (hd : d ≠ 0) :
    ¬∀ᶠ s : ℝ in 𝓝 0, C.endpoint x + s • d ∈ C.support := fun h => by
  obtain ⟨f, hf, hf0, ⟨c, hc, hfd⟩, hfm⟩ := exists_arc C x
  set p := C.endpoint x
  set e := deriv f 0
  have he : e ≠ 0 := hfd ▸ smul_ne_zero hc (C.regular _ _)
  -- near the end point the arc lies on one side of a line
  have h1 : ∀ᶠ w in 𝓝[C.support] p, w ≠ p → 0 < ⟪e, w - p⟫_ℝ := by
    have h2 : HasDerivAt (fun t => ⟪e, f t - p⟫_ℝ) ⟪e, e⟫_ℝ 0 := by
      simpa only [inner_zero_left, add_zero] using (hasDerivAt_const (0 : ℝ) e).inner ℝ
        ((hf.differentiable (by simp) 0).hasDerivAt.sub_const p)
    have h3 := eventually_nhdsWithin_sign_eq_of_deriv_pos (by
      rw [h2.deriv]
      exact real_inner_self_pos.2 he) (by rw [hf0, sub_self, inner_zero_right])
    rw [← hfm, eventually_map]
    filter_upwards [h3.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht h0 hne
    have h4 : 0 < t := lt_of_le_of_ne h0 fun h => hne (by rw [← h, hf0])
    rwa [sub_zero, sign_pos h4, sign_eq_one_iff] at ht
  have h2 : Tendsto (fun s : ℝ => p + s • d) (𝓝 0) (𝓝[C.support] p) :=
    tendsto_nhdsWithin_iff.2 ⟨Continuous.tendsto' (by fun_prop) _ _ (by simp), h⟩
  have h3 : ∀ᶠ s : ℝ in 𝓝 0, s ≠ 0 → 0 < s * ⟪e, d⟫_ℝ := (h2.eventually h1).mono fun s hs h0 => by
    have h4 := hs (by simpa using ⟨h0, hd⟩)
    rwa [add_sub_cancel_left, inner_smul_right] at h4
  obtain ⟨s, hs, hs0⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨t, ht, ht0⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
  exact ((pos_iff_pos_of_mul_pos (hs (ne_of_gt hs0))).1 hs0).not_gt
    (neg_of_mul_pos_right (ht (ne_of_lt ht0)) (le_of_lt ht0))

variable {L : ℕ → Type*} {k : ℕ}

/-- **Every tangle is brought into normal position** by an isotopy that fixes the boundary of the
box, with suitable charts of its boxes. If the first `m` strings are vertical lines, they keep their
places, and the charts keep away from them. -/
theorem exists_isNormal_lines (T : LabelledBoxTangle L k) {m : ℕ}
    (hm : ∀ n < m, ∀ y ∈ Icc (0 : ℝ) 1, (⟨(n : ℝ) + 1, y⟩ : ℂ) ∈ T.strings) {J : ℕ → ℂ ≃ₜ ℂ}
    {s : ℕ → ℝ} (hJ : ∀ m, IsTurn m (s m) (J m)) :
    ∃ (Φ : ℝ → ℂ ≃ₜ ℂ) (c : T.Boxes → ℂ ≃ₜ ℂ), IsBoxIsotopy k Φ ∧
      IsNormal k J (Φ 1 '' T.strings) (fun i : T.Boxes => T.size i.1) c ∧
      (∀ i, c i '' standardBox (T.size i.1) = Φ 1 '' T.box i ∧
        ∀ j, c i (standardBoxMark _ j) = Φ 1 (T.mark i j)) ∧
      ∀ n < m, ∀ y ∈ Icc (0 : ℝ) 1, (⟨(n : ℝ) + 1, y⟩ : ℂ) ∈ Φ 1 '' T.strings ∧
        ∀ i z, ‖J (T.size i.1) z‖ ≤ 3 → c i z ≠ ⟨(n : ℝ) + 1, y⟩ := by
  have hN := T.isPlanarTangle
  obtain ⟨Φ, hΦ, hΦm, δ, hδ, hv⟩ := exists_isBoxIsotopy_vertical hN fun n hn y hy =>
    .inl (hm n hn y hy).1
  have hΦ1 := isOrientedDiffeo_iff.1 (hΦ.diffeo 1)
  have hB := isClosed_standardBox k
  have hchart : ∀ i, IsCompact (T.chart i '' standardBox (T.size i)) := fun i =>
    (isCompact_Icc.reProdIm isCompact_Icc).image (T.chart i).continuous
  have hchartB : ∀ {i z}, z ∈ T.chart i '' standardBox (T.size i) → z ∈ standardBox k →
      T.chart i '' standardBox (T.size i) ⊆ interior (standardBox k) := fun hz hzB =>
    box_subset_interior hN ⟨_, hz, hzB⟩
  have hboxB : ∀ i : T.Boxes, T.box i ⊆ interior (standardBox k) := fun i z hz =>
    hchartB hz (i.2 hz) hz
  have hstr : IsClosed T.strings := (isCompact_support T.curves).isClosed.inter hB
  -- charts of the boxes
  have : Finite T.Boxes := inferInstanceAs (Finite {i : Fin T.b // _})
  have hboxV : ∀ i : T.Boxes, T.box i ⊆ {z | ∃ n < m, z.re = (n : ℝ) + 1}ᶜ := by
    rintro i z hz ⟨n, hn, hzn⟩
    have h1 : ∀ y ∈ Icc (0 : ℝ) 1, (⟨z.re, y⟩ : ℂ) ∈ T.curves.support := fun y hy =>
      (hzn ▸ hm n hn y hy).1
    have h2 := (mem_interior_standardBox.1 (hboxB i hz)).2
    obtain ⟨x, rfl⟩ : z ∈ range T.curves.endpoint := by
      by_contra h
      exact disjoint_left.1 T.interior ⟨h1 z.im (Ioo_subset_Icc_self h2), h⟩
        (mem_iUnion.2 ⟨i.1, hz⟩)
    refine not_eventually_mem_support T.curves x Complex.I_ne_zero ?_
    have h3 : Tendsto (fun s : ℝ => (T.curves.endpoint x).im + s) (𝓝 0)
        (𝓝 (T.curves.endpoint x).im) := Continuous.tendsto' (by fun_prop) _ _ (add_zero _)
    filter_upwards [h3.eventually_mem (Ioo_mem_nhds h2.1 h2.2)] with s hs
    convert h1 _ (Ioo_subset_Icc_self hs) using 1
    apply Complex.ext <;> simp
  obtain ⟨U, hU, hTU, hUV, hUd⟩ := exists_disjoint_neighbourhoods (K := T.box)
    (fun i => hchart i.1) (fun i j hij => T.disjoint (Subtype.coe_ne_coe.2 hij))
    (isOpen_interior.inter (isClosed_vertical m).isOpen_compl) fun i =>
      subset_inter (hboxB i) (hboxV i)
  have hUB : ∀ i, U i ⊆ interior (standardBox k) := fun i => (hUV i).trans inter_subset_left
  choose c₀ hc₀ hcb hcm hcU hcs using fun i : T.Boxes =>
    inner T.toPlanarNetwork i.1 (hU i) (hTU i) (3 / s (T.size i.1))
  have hball : ∀ (i : T.Boxes) (z : ℂ), ‖J (T.size i.1) z‖ ≤ 3 →
      z ∈ closedBall (centre (T.size i.1)) (3 / s (T.size i.1)) := fun i z hz => by
    rw [mem_closedBall, dist_eq_norm, le_div_iff₀ (hJ _).pos, mul_comm, ← (hJ _).norm_eq]
    exact hz
  have hU' : ∀ (i : T.Boxes) (z : ℂ), ‖J (T.size i.1) z‖ ≤ 3 → c₀ i z ∈ U i := fun i z hz =>
    hcU i (mem_image_of_mem _ (hball i z hz))
  -- the boxes keep away from the upper and the lower edge
  obtain ⟨ε, hε, hεB⟩ : ∃ ε > 0, ∀ z ∈ boxUnion T.size T.chart, Φ 1 z ∈ standardBox k →
      ε ≤ (Φ 1 z).im ∧ ε ≤ 1 - (Φ 1 z).im := by
    have hc : Continuous (Φ 1) := (Φ 1).continuous
    obtain ⟨ε, hε, h⟩ := ((isCompact_iUnion hchart).inter_right (hB.preimage hc)).exists_forall_le'
      (f := fun z => min (Φ 1 z).im (1 - (Φ 1 z).im)) (a := 0) (by fun_prop) fun z hz => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hz.1
        have h := mem_interior_standardBox.1 ((hΦ.mem_interior_iff 1).2
          (hchartB hi ((hΦ.mem_standardBox_iff 1).1 hz.2) hi))
        exact lt_min h.2.1 (sub_pos.2 h.2.2)
    exact ⟨ε, hε, fun z hz hzB => le_min_iff.1 (h z ⟨hz, hzB⟩)⟩
  refine ⟨Φ, fun i => (c₀ i).trans (Φ 1), hΦ, ⟨?_, ?_, ?_, fun i => isOrientedDiffeo_iff.2
    ((isOrientedDiffeo_iff.1 (hc₀ i)).trans hΦ1), fun i z hz => (hΦ.mem_interior_iff 1).2
      (hUB i (hU' i z hz)), fun i j hij => ?_, fun i z hz => ?_, ?_⟩, fun i => ⟨?_, fun j => ?_⟩,
    fun n hn y hy => ?_⟩
  · exact ((Φ 1).isClosed_image.2 hstr).inter hB
  · rintro _ ⟨⟨w, hw, rfl⟩, hwB⟩
    by_contra h
    have hf : Φ 1 w ∈ frontier (standardBox k) := by
      refine (mem_frontier_standardBox' rfl).2 ⟨hwB, ?_⟩
      by_contra! h'
      exact h ⟨hwB.1.1.lt_of_ne' h'.1, hwB.1.2.lt_of_ne h'.2.1⟩
    have hw' : Φ 1 w = w := (Φ 1).injective (hΦ.boundary 1 _ hf)
    obtain ⟨j, hj⟩ := (mem_carrier_of_mem_frontier hN hf).1 (.inl (hw'.symm ▸ hw.1))
    have hj' := abs_lt.1 (abs_re_mark j)
    rw [hj, Complex.sub_re, centre] at hj'
    exact h ⟨by linarith, by linarith⟩
  · refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun z hz hzδ => ?_⟩
    rw [← hv z hz (hzδ.imp (fun h => h.trans (min_le_left _ _))
      (sub_le_sub_left (min_le_left _ _) _).trans)]
    refine ⟨fun ⟨w, hw, hwz⟩ => ⟨w, .inl hw.1, hwz⟩, ?_⟩
    rintro ⟨w, hw | hw, rfl⟩
    · exact ⟨w, ⟨hw, (hΦ.mem_standardBox_iff 1).1 hz⟩, rfl⟩
    · have := hεB w hw hz
      have := min_le_right δ (ε / 2)
      exfalso
      obtain h | h := hzδ <;> linarith
  · refine ((disjoint_image_iff (Φ 1).injective).2 (hUd hij)).mono ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, hU' i z hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, hU' j z hz, rfl⟩
  · change Φ 1 (c₀ i z) ∈ Φ 1 '' T.strings ↔ _
    rw [(Φ 1).injective.mem_set_image, ← hcs i z (hball i z hz)]
    exact and_iff_left (interior_subset (hUB i (hU' i z hz)))
  · rintro _ ⟨⟨w, hw, rfl⟩, hwB⟩ hwc
    rw [hΦ.mem_interior_iff] at hwB
    refine IsCurveAt.image ?_ (hΦ.diffeo 1)
    obtain ⟨c, u, hc, hu, hcu, hm⟩ := isCurveAt_support T.curves hw.1 fun hwe => by
      obtain ⟨i, j, hj⟩ := T.ends.mapsTo.image_subset ⟨_, mem_univ _, hwe.choose_spec⟩
      have hw' : w ∈ T.chart i '' standardBox (T.size i) := ⟨_, standardBoxMark_mem _ j, hj⟩
      have hi : T.chart i '' standardBox (T.size i) ⊆ standardBox k :=
        (hchartB hw' hw.2).trans interior_subset
      rw [← hcb ⟨i, hi⟩] at hw'
      obtain ⟨z, hz, rfl⟩ := hw'
      exact hwc ⟨i, hi⟩ ⟨z, hz, rfl⟩
    exact ⟨c, u, hc, hu, hcu, hm.trans (nhdsWithin_inter_of_mem'
      (nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.1 hwB))).symm⟩
  · change (Φ 1 ∘ c₀ i) '' _ = _
    rw [image_comp, hcb]
    rfl
  · exact congrArg (Φ 1) (hcm i j)
  · have h1 : Φ 1 ⟨(n : ℝ) + 1, y⟩ = ⟨(n : ℝ) + 1, y⟩ := by
      have h2 : (n : ℝ) + 1 ≤ m := by exact_mod_cast hn
      exact hΦm 1 _ (by simp only; linarith)
    exact ⟨⟨_, hm n hn y hy, h1⟩, fun i z hz h2 =>
      (hUV i (hU' i z hz)).2 ⟨n, hn, congrArg Complex.re ((Φ 1).injective (h2.trans h1.symm))⟩⟩

/-- Every tangle is brought into normal position. -/
theorem exists_isNormal (T : LabelledBoxTangle L k) {J : ℕ → ℂ ≃ₜ ℂ} {s : ℕ → ℝ}
    (hJ : ∀ m, IsTurn m (s m) (J m)) : ∃ (Φ : ℝ → ℂ ≃ₜ ℂ) (c : T.Boxes → ℂ ≃ₜ ℂ),
      IsBoxIsotopy k Φ ∧ IsNormal k J (Φ 1 '' T.strings) (fun i : T.Boxes => T.size i.1) c ∧
      ∀ i, c i '' standardBox (T.size i.1) = Φ 1 '' T.box i ∧
        ∀ j, c i (standardBoxMark _ j) = Φ 1 (T.mark i j) :=
  let ⟨Φ, c, h1, h2, h3, _⟩ := exists_isNormal_lines T (m := 0) nofun hJ
  ⟨Φ, c, h1, h2, h3⟩

end Checks.BoxTangle
