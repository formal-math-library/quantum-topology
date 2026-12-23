/-
Homeomorphisms of decorated spheres and the directions of walls.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.WallComponents
import Canon.Lemmas.Jordan.Arc

/-!
# Directions of walls

A map of the realisation of a decorated sphere to itself that carries walls to walls keeps the
direction of a connected part of a wall at all its points or at none.  So the directions near the
punctures decide.

## Main definition and results

* `ComplementaryLemmas.RTDefect.KeepsDirection f x`: the map `f` keeps the direction of the wall at `x`.
* `ComplementaryLemmas.RTDefect.keepsDirection_iff`: directions along a wall.
* `ComplementaryLemmas.RTDefect.eventually_keepsDirection`: directions near a puncture.
-/

open Set Filter Topology DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open FurtherNotions.RTDefect

noncomputable section

namespace ComplementaryLemmas.RTDefect

variable {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {f : S.Space → S.Space}

variable (f) in
/-- The map `f` keeps the direction of the wall at `x`. -/
def KeepsDirection (x : S.Space) : Prop :=
  ∀ᶠ y in 𝓝 x, (IsAhead S (f x) (f y) ↔ IsAhead S x y) ∧ (IsAhead S (f y) (f x) ↔ IsAhead S y x)

/-- The points ahead on an edge in a wall at `p`. -/
theorem isAhead_iff_or {p u : ℕ} (hw : IsWallEdge S p u) {x y : S.Space}
    (hxy : S.support x.1 ∪ S.support y.1 = {p, u}) : IsAhead S x y ↔
      IsInward S p u ∧ y.1 u < x.1 u ∨ ¬ IsInward S p u ∧ x.1 u < y.1 u := by
  by_cases hi : IsInward S p u
  · have hf : {p, u} ∈ S.faces := mem_faces.2 (by rw [hw.2.choose_spec]; rfl)
    have h₁ {z : S.Space} (hz : S.support z.1 ⊆ {p, u}) : z.1 p = 1 - z.1 u := by
      rw [eq_sub_iff_add_eq, ← Finset.sum_pair hw.1]
      exact sum_eq_one S z (subset_vertexFinset hf) hz
    rw [isAhead_iff ⟨hw.1.symm, Finset.pair_comm p u ▸ hw.2⟩ hi (hxy.trans (Finset.pair_comm p u)),
      h₁ (hxy ▸ Finset.subset_union_left), h₁ (hxy ▸ Finset.subset_union_right)]
    simp [hi]
  · rw [isAhead_iff hw ((isInward_iff_not hw.1.symm).2 hi) hxy]
    simp [hi]

variable (hF : S.Frontier) (hf : Continuous f) (hi : Function.Injective f)
  (hfR : ∀ x, (∀ c, S.labelAt (f x) ≠ some ⟨3, c⟩) ↔ ∀ c, S.labelAt x ≠ some ⟨3, c⟩)

include hF hfR

/-- In regions there are no directions. -/
theorem isAhead_iff_of_region {x y : S.Space}
    (h : ¬((∀ c, S.labelAt x ≠ some ⟨3, c⟩) ∧ ∀ c, S.labelAt y ≠ some ⟨3, c⟩)) :
    IsAhead S (f x) (f y) ↔ IsAhead S x y :=
  iff_of_false (fun h' => h ⟨(hfR x).1 (h'.labelAt_ne hF).1, (hfR y).1 (h'.labelAt_ne hF).2⟩)
    fun h' => h (h'.labelAt_ne hF)

include hf hi

/-- Along an arc of points of walls a map that carries it to such an arc keeps all directions or
none. -/
theorem eventually_keepsDirection_iff {t t' : Finset ℕ} {w : L 2} {α α' : ℝ → S.Space}
    (hα : IsWallArc S t α) (hα' : IsWallArc S t' α') (ht : S.label t = some ⟨2, w⟩) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (-1 : ℝ) 1) (h₀ : t' ⊆ S.support (f (α s₀)).1) :
    ∀ᶠ s in 𝓝 s₀, KeepsDirection f (α s) ↔ KeepsDirection f (α s₀) := by
  have hN {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) := labelAt_ne (hα.labelAt_eq hF ht hs) (by decide)
  -- the parameter of the image
  set h : ℝ → ℝ := fun s => Function.invFunOn α' (Icc (-1) 1) (f (α s))
  obtain ⟨a, b, hs, hJ⟩ := mem_nhds_iff_exists_Ioo_subset.1 (Filter.Eventually.and
    (Ioo_mem_nhds hs₀.1 hs₀.2) ((hf.comp hα.continuous).continuousAt.eventually
      ((isOpen_star t').mem_nhds h₀)))
  set J := Ioo a b
  have hmem {s : ℝ} (hs : s ∈ J) : h s ∈ Ioo (-1 : ℝ) 1 ∧ α' (h s) = f (α s) := by
    obtain ⟨r, hr, e⟩ := hα'.image_eq.superset ⟨(hJ hs).2, (hfR _).2 (hN (hJ hs).1)⟩
    have e' : h s = r := (congrArg _ (e : α' r = f (α s)).symm).trans
      (hα'.injOn.leftInvOn_invFunOn (Ioo_subset_Icc_self hr))
    rw [e']
    exact ⟨hr, e⟩
  have hc : ContinuousOn h J :=
    (Jordan.continuousOn_invFunOn isCompact_Icc hα'.continuous.continuousOn hα'.injOn).comp
      (hf.comp hα.continuous).continuousOn fun s hs =>
        ⟨h s, Ioo_subset_Icc_self (hmem hs).1, (hmem hs).2⟩
  have hinj : InjOn h J := fun s hs s' hs' e =>
    hα.injOn (Ioo_subset_Icc_self (hJ hs).1) (Ioo_subset_Icc_self (hJ hs').1)
      (hi (by rw [← (hmem hs).2, e, (hmem hs').2]))
  have hmono := hc.strictMonoOn_of_injOn_Ioo (hs.1.trans hs.2) hinj
  have key {s : ℝ} (hs : s ∈ J) : KeepsDirection f (α s) ↔ StrictMonoOn h J := by
    have hJs : J ∈ 𝓝 s := Ioo_mem_nhds hs.1 hs.2
    have hev : ∀ᶠ s' in 𝓝 s, s' ∈ J ∧ ((IsAhead S (α s) (α s') ↔ s < s') ∧
        (IsAhead S (α s') (α s) ↔ s' < s)) ∧ (IsAhead S (f (α s)) (f (α s')) ↔ h s < h s') ∧
          (IsAhead S (f (α s')) (f (α s)) ↔ h s' < h s) := by
      filter_upwards [hJs, hα.isAhead_iff s (hJ hs).1,
        (hc.continuousAt hJs).eventually (hα'.isAhead_iff (h s) (hmem hs).1)] with s' h₁ h₂ h₃
      rw [(hmem hs).2, (hmem h₁).2] at h₃
      exact ⟨h₁, h₂, h₃⟩
    refine ⟨fun hk => hmono.resolve_right fun hanti => ?_, fun hm => ?_⟩
    · have h₁ := hev.and (hα.continuous.continuousAt.eventually hk)
      obtain ⟨s', ⟨h₁, h₂⟩, h₃⟩ :=
        ((h₁.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ s' in 𝓝[>] s, _).exists
      exact (h₁.2.2.1.1 (h₂.1.2 (h₁.2.1.1.2 h₃))).not_gt (hanti hs h₁.1 h₃)
    · filter_upwards [hα.eventually_exists (hJ hs).1 hev] with y hy
      by_cases hyN : ∀ c, S.labelAt y ≠ some ⟨3, c⟩
      · obtain ⟨s', -, ⟨h₁, h₂, h₃⟩, rfl⟩ := hy hyN
        rw [h₂.1, h₂.2, h₃.1, h₃.2, hm.lt_iff_lt hs h₁, hm.lt_iff_lt h₁ hs]
        exact ⟨.rfl, .rfl⟩
      · exact ⟨isAhead_iff_of_region hF hfR fun h => hyN h.2,
          isAhead_iff_of_region hF hfR fun h => hyN h.1⟩
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s h
  exact (key h).trans (key hs).symm

/-- A map that carries walls to walls keeps all directions of a connected part of a wall or none. -/
theorem keepsDirection_iff (hα : ∀ t w, S.label t = some ⟨2, w⟩ → ∃ α, IsWallArc S t α)
    {C : Set S.Space} (hC : IsPreconnected C) (hCW : C ⊆ wallPoints S)
    (hfC : MapsTo f C (wallPoints S)) {x y : S.Space} (hx : x ∈ C) (hy : y ∈ C) :
    KeepsDirection f x ↔ KeepsDirection f y := by
  refine hC.induction₂' (fun x y => KeepsDirection f x ↔ KeepsDirection f y) (fun x hx => ?_)
    (fun _ _ _ _ _ _ => Iff.trans) hx hy
  obtain ⟨w, hw⟩ := hCW hx
  obtain ⟨w', hw'⟩ := hfC hx
  obtain ⟨α, hα₁⟩ := hα _ w hw
  obtain ⟨α', hα₂⟩ := hα _ w' hw'
  obtain ⟨s₀, hs₀, rfl⟩ := hα₁.image_eq.superset ⟨subset_rfl, labelAt_ne hw (by decide)⟩
  filter_upwards [nhdsWithin_le_nhds (hα₁.eventually_exists hs₀
    (eventually_keepsDirection_iff hF hf hi hfR hα₁ hα₂ hw hs₀ subset_rfl)),
    self_mem_nhdsWithin] with y h hy
  obtain ⟨v, hv⟩ := hCW hy
  obtain ⟨s, -, hs, rfl⟩ := h (labelAt_ne hv (by decide))
  exact ⟨hs.symm, hs⟩

/-- A map that carries an edge in a wall at `p` near `p` to such an edge at `p'` with the same
direction keeps the directions there. -/
theorem eventually_keepsDirection_edge {p u p' u' : ℕ} (hw : IsWallEdge S p u)
    (hw' : IsWallEdge S p' u') (hd : IsInward S p' u' ↔ IsInward S p u) {x₀ : S.Space}
    (hx₀ : S.support x₀.1 = {p}) (hfx₀ : S.support (f x₀).1 = {p'})
    (h : ∀ᶠ y in 𝓝 x₀, S.support y.1 = {p, u} → S.support (f y).1 = {p', u'}) :
    ∀ᶠ y in 𝓝 x₀, S.support y.1 = {p, u} → KeepsDirection f y := by
  have hf₁ : {p, u} ∈ S.faces := mem_faces.2 (by rw [hw.2.choose_spec]; rfl)
  have hf₂ : {p', u'} ∈ S.faces := mem_faces.2 (by rw [hw'.2.choose_spec]; rfl)
  obtain rfl := eq_of_support_eq_singleton (support_edgePoint_zero hf₁) hx₀
  obtain ⟨a, b, h₀, hJ⟩ := mem_nhds_iff_exists_Ioo_subset.1 (Filter.Eventually.and
    (Iio_mem_nhds zero_lt_one) ((continuous_edgePoint hf₁).continuousAt.eventually h))
  -- the parameter of the image
  let g (r : ℝ) : ℝ := (f (edgePoint hf₁ r)).1 u'
  have hs {r : ℝ} (hr : r ∈ Ioo 0 b) : S.support (f (edgePoint hf₁ r)).1 = {p', u'} := by
    obtain ⟨h₁, h₂⟩ := hJ ⟨h₀.1.trans hr.1, hr.2⟩
    exact h₂ (support_edgePoint hf₁ hw.1 ⟨hr.1, h₁⟩)
  have hs' {r : ℝ} (hr : r ∈ Ico 0 b) : edgePoint hf₂ (g r) = f (edgePoint hf₁ r) := by
    refine (eq_edgePoint hf₂ hw'.1 ?_).2
    rcases hr.1.eq_or_lt with rfl | h₁
    · simp [hfx₀]
    · exact (hs ⟨h₁, hr.2⟩).le
  have hg : StrictMonoOn g (Ico 0 b) := fun r hr r' hr' hrr' => by
    have hsub : Icc 0 r' ⊆ Ico 0 b := Icc_subset_Ico_right hr'.2
    have h1 := (hJ ⟨h₀.1.trans_le hr'.1, hr'.2⟩).1.le
    refine ContinuousOn.strictMonoOn_of_injOn_Icc hr'.1 ?_ ((continuous_apply u').comp
      (continuous_subtype_val.comp (hf.comp (continuous_edgePoint hf₁)))).continuousOn
      (fun s hs s' hs₁ e => injOn_edgePoint hf₁ hw.1 ⟨hs.1, hs.2.trans h1⟩ ⟨hs₁.1, hs₁.2.trans h1⟩
        (hi ?_)) ⟨hr.1, hrr'.le⟩ (right_mem_Icc.2 hr'.1) hrr'
    · have h₁ : g 0 = 0 := eq_zero_of_support_subset _ hfx₀.le (by simpa using hw'.1.symm)
      exact h₁.trans_le ((f (edgePoint hf₁ r')).2.1 u')
    · rw [← hs' (hsub hs), ← hs' (hsub hs₁)]
      exact congrArg _ e
  -- near the points of the edge
  have hnear (x : S.Space) (hx : x.1 u < b) : ∀ᶠ y in 𝓝 x, y.1 u < b :=
    ((continuous_apply u).comp continuous_subtype_val).continuousAt.eventually (Iio_mem_nhds hx)
  have hex {y : S.Space} (hy : y.1 u < b) (hys : S.support y.1 = {p, u}) :
      y.1 u ∈ Ioo 0 b ∧ edgePoint hf₁ (y.1 u) = y :=
    ⟨⟨(y.2.1 u).lt_of_ne' ((ne_zero_iff_mem_support y u).2 (by simp [hys])), hy⟩,
      (eq_edgePoint hf₁ hw.1 hys.le).2⟩
  filter_upwards [hnear (edgePoint hf₁ 0) (by
    rw [eq_zero_of_support_subset _ hx₀.le (by simpa using hw.1.symm)]; exact h₀.2)] with y hy hys
  filter_upwards [hnear y hy, (isOpen_star {p, u}).mem_nhds hys.ge] with z hz hzs
  by_cases hzN : ∀ c, S.labelAt z ≠ some ⟨3, c⟩
  · have hzs := (Finset.eq_of_subset_of_card_le hzs (by
      rw [Finset.card_pair hw.1]; exact card_le_two z.2.2.2.1 hzN)).symm
    obtain ⟨hy₁, hy₂⟩ := hex hy hys
    obtain ⟨hz₁, hz₂⟩ := hex hz hzs
    have hfy := hs hy₁
    have hfz := hs hz₁
    have h₁ := hg.lt_iff_lt (Ioo_subset_Ico_self hy₁) (Ioo_subset_Ico_self hz₁)
    have h₂ := hg.lt_iff_lt (Ioo_subset_Ico_self hz₁) (Ioo_subset_Ico_self hy₁)
    simp only [g, hy₂, hz₂] at hfy hfz h₁ h₂
    rw [isAhead_iff_or hw (x := y) (y := z) (by rw [hys, hzs, Finset.union_idempotent]),
      isAhead_iff_or hw (x := z) (y := y) (by rw [hys, hzs, Finset.union_idempotent]),
      isAhead_iff_or hw' (x := f y) (y := f z) (by rw [hfy, hfz, Finset.union_idempotent]),
      isAhead_iff_or hw' (x := f z) (y := f y) (by rw [hfy, hfz, Finset.union_idempotent]), hd, h₁,
      h₂]
    exact ⟨.rfl, .rfl⟩
  · exact ⟨isAhead_iff_of_region hF hfR fun h => hzN h.2,
      isAhead_iff_of_region hF hfR fun h => hzN h.1⟩

/-- A map that carries all edges in walls at `p` near `p` to such edges at `p'` with the same
directions keeps the directions near `p`. -/
theorem eventually_keepsDirection {p p' : ℕ} {x₀ : S.Space} (hx₀ : S.support x₀.1 = {p})
    (hfx₀ : S.support (f x₀).1 = {p'}) (h : ∀ u, IsWallEdge S p u → ∃ u', IsWallEdge S p' u' ∧
      (IsInward S p' u' ↔ IsInward S p u) ∧
        ∀ᶠ y in 𝓝 x₀, S.support y.1 = {p, u} → S.support (f y).1 = {p', u'}) :
    ∀ᶠ y in 𝓝 x₀, KeepsDirection f y := by
  have hfin : {u | IsWallEdge S p u}.Finite := S.vertexFinset.finite_toSet.subset fun u hu =>
    subset_vertexFinset (mem_faces.2 (by rw [hu.2.choose_spec]; rfl) : {p, u} ∈ S.faces) (by simp)
  have hp := (isOpen_star {p}).mem_nhds (hx₀.ge : {p} ⊆ S.support x₀.1)
  have key : KeepsDirection f x₀ := by
    choose! u' hw' hd hu' using h
    filter_upwards [hp, (eventually_all_finite hfin).2 hu'] with y hy hyu
    by_cases hyN : ∀ c, S.labelAt y ≠ some ⟨3, c⟩
    · by_cases hyp : S.support y.1 = {p}
      · rw [eq_of_support_eq_singleton hyp hx₀]
        exact ⟨iff_of_false (not_isAhead_self _) (not_isAhead_self _),
          iff_of_false (not_isAhead_self _) (not_isAhead_self _)⟩
      obtain ⟨u, hu, hs⟩ := exists_isWallEdge (Finset.singleton_subset_iff.1 hy) hyN hyp
      have hfs := hyu u hu hs
      have key {p u : ℕ} (hpu : IsWallEdge S p u) {x y : S.Space} (hx : S.support x.1 = {p})
          (hy : S.support y.1 = {p, u}) : (IsAhead S x y ↔ ¬ IsInward S p u) ∧
            (IsAhead S y x ↔ IsInward S p u) := by
        have h₁ : x.1 u = 0 := eq_zero_of_support_subset x hx.le (by simpa using hpu.1.symm)
        have h₂ : 0 < y.1 u := (y.2.1 u).lt_of_ne' ((ne_zero_iff_mem_support y u).2 (by simp [hy]))
        rw [isAhead_iff_or hpu (x := x) (y := y) (by rw [hx, hy]; simp),
          isAhead_iff_or hpu (x := y) (y := x) (by rw [hx, hy, Finset.union_comm]; simp), h₁]
        simp [h₂, h₂.le.not_gt]
      rw [(key hu hx₀ hs).1, (key hu hx₀ hs).2, (key (hw' u hu) hfx₀ hfs).1,
        (key (hw' u hu) hfx₀ hfs).2, hd u hu]
      exact ⟨.rfl, .rfl⟩
    · exact ⟨isAhead_iff_of_region hF hfR fun h => hyN h.2,
        isAhead_iff_of_region hF hfR fun h => hyN h.1⟩
  filter_upwards [hp, (eventually_all_finite hfin).2 fun u hu => by
    obtain ⟨u', hw', hd, hu'⟩ := h u hu
    exact eventually_keepsDirection_edge hF hf hi hfR hu hw' hd hx₀ hfx₀ hu'] with y hy hyu
  by_cases hyN : ∀ c, S.labelAt y ≠ some ⟨3, c⟩
  · by_cases hyp : S.support y.1 = {p}
    · rwa [eq_of_support_eq_singleton hyp hx₀]
    · obtain ⟨u, hu, hs⟩ := exists_isWallEdge (Finset.singleton_subset_iff.1 hy) hyN hyp
      exact hyu u hu hs
  · exact .of_forall fun _ => ⟨isAhead_iff_of_region hF hfR fun h => hyN h.1,
      isAhead_iff_of_region hF hfR fun h => hyN h.2⟩

end ComplementaryLemmas.RTDefect
