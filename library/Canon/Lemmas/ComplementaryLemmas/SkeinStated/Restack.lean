/-
Changing the heights of a stated tangle over a marked surface.
-/
import Canon.Skein.Stated.Basic

/-!
# Changing the heights of a stated tangle

A restacking of a thickened surface `F × [-1, 1]` is a homeomorphism that moves the points only
vertically and keeps their order over each point of `F`. It carries a stated tangle to a stated
tangle as long as the end bands over one edge keep different heights. If it keeps the order of the
ends over each edge, the two tangles are isotopic: move the heights along straight lines.

## Main results

* `ComplementaryLemmas.Restack.isotopic_of_restacking`: restackings that keep the order of the ends over
  each edge do not change the isotopy class.
-/

open Set unitInterval ArcMarkedSurface
open scoped Manifold Fact.Manifold

noncomputable section

namespace ComplementaryLemmas.Restack

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A homeomorphism of a thickened surface that changes only the heights, and keeps the order of
the heights over each point. -/
structure IsRestacking (φ : F × Icc (-1 : ℝ) 1 ≃ₜ F × Icc (-1 : ℝ) 1) : Prop where
  fst : ∀ x, (φ x).1 = x.1
  lt : ∀ x y, x.1 = y.1 → (x.2 : ℝ) < y.2 → ((φ x).2 : ℝ) < (φ y).2

namespace IsRestacking

variable {φ : F × Icc (-1 : ℝ) 1 ≃ₜ F × Icc (-1 : ℝ) 1} (h : IsRestacking φ)

include h

/-- The inverse of a restacking is one. -/
theorem symm : IsRestacking φ.symm where
  fst x := by rw [← h.fst (φ.symm x), φ.apply_symm_apply]
  lt x y hxy hlt := by
    have h1 : (φ.symm x).1 = (φ.symm y).1 := by
      rw [← h.fst (φ.symm x), ← h.fst (φ.symm y), φ.apply_symm_apply, φ.apply_symm_apply, hxy]
    by_contra hn
    rcases (not_lt.1 hn).lt_or_eq with hgt | heq
    · have := h.lt _ _ h1.symm hgt
      rw [φ.apply_symm_apply, φ.apply_symm_apply] at this
      exact this.not_gt hlt
    · have := φ.symm.injective (Prod.ext h1 (Subtype.ext heq.symm))
      exact hlt.ne (by rw [this])

/-- The bottom of the thickened surface is fixed. -/
theorem apply_neg_one (p : F) : φ (p, ⟨-1, by norm_num⟩) = (p, ⟨-1, by norm_num⟩) := by
  have h1 : (φ.symm (p, ⟨-1, by norm_num⟩)).1 = p := h.symm.fst _
  have h2 : φ.symm (p, ⟨-1, by norm_num⟩) = (p, ⟨-1, by norm_num⟩) := by
    refine Prod.ext h1 (Subtype.ext ?_)
    by_contra hn
    have := h.lt (p, ⟨-1, by norm_num⟩) (φ.symm (p, ⟨-1, by norm_num⟩)) h1.symm
      (lt_of_le_of_ne (φ.symm _).2.2.1 (Ne.symm hn))
    rw [φ.apply_symm_apply] at this
    exact this.not_ge (φ _).2.2.1
  rw [← h2, φ.apply_symm_apply, h2]

/-- The top of the thickened surface is fixed. -/
theorem apply_one (p : F) : φ (p, ⟨1, by norm_num⟩) = (p, ⟨1, by norm_num⟩) := by
  have h1 : (φ.symm (p, ⟨1, by norm_num⟩)).1 = p := h.symm.fst _
  have h2 : φ.symm (p, ⟨1, by norm_num⟩) = (p, ⟨1, by norm_num⟩) := by
    refine Prod.ext h1 (Subtype.ext ?_)
    by_contra hn
    have := h.lt (φ.symm (p, ⟨1, by norm_num⟩)) (p, ⟨1, by norm_num⟩) h1
      (lt_of_le_of_ne (φ.symm _).2.2.2 hn)
    rw [φ.apply_symm_apply] at this
    exact this.not_ge (φ _).2.2.2
  rw [← h2, φ.apply_symm_apply, h2]

/-- Points strictly between bottom and top stay there. -/
theorem abs_lt_one {x : F × Icc (-1 : ℝ) 1} (hx : |(x.2 : ℝ)| < 1) : |((φ x).2 : ℝ)| < 1 := by
  rw [abs_lt] at hx ⊢
  have h0 := h.lt (x.1, ⟨-1, by norm_num⟩) x rfl hx.1
  have h1 := h.lt x (x.1, ⟨1, by norm_num⟩) rfl hx.2
  exact ⟨(φ _).2.2.1.trans_lt h0, h1.trans_le (φ _).2.2.2⟩

end IsRestacking

/-- The interior of a thickened surface. -/
theorem mem_interior_thickening {x : F × Icc (-1 : ℝ) 1} :
    x ∈ (𝓝.prod (𝓡∂ 1)).interior (F × Icc (-1 : ℝ) 1) ↔
      x.1 ∈ 𝓝.interior F ∧ |(x.2 : ℝ)| < 1 := by
  rw [ModelWithCorners.interior_prod, Set.mem_prod, abs_lt]
  refine and_congr_right fun _ => ?_
  rw [← ModelWithCorners.compl_boundary, boundary_Icc, mem_compl_iff, mem_insert_iff,
    mem_singleton_iff, not_or]
  exact and_congr bot_lt_iff_ne_bot.symm lt_top_iff_ne_top.symm

variable {S : ArcMarkedSurface 𝓝 F} {φ : F × Icc (-1 : ℝ) 1 ≃ₜ F × Icc (-1 : ℝ) 1}

/-- A restacking keeps the interior. -/
theorem IsRestacking.mem_interior (h : IsRestacking φ) {x : F × Icc (-1 : ℝ) 1}
    (hx : x ∈ (𝓝.prod (𝓡∂ 1)).interior (F × Icc (-1 : ℝ) 1)) :
    φ x ∈ (𝓝.prod (𝓡∂ 1)).interior (F × Icc (-1 : ℝ) 1) := by
  rw [mem_interior_thickening] at hx ⊢
  exact ⟨(h.fst x).symm ▸ hx.1, h.abs_lt_one hx.2⟩

/-- The middle of the unit interval. -/
abbrev half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The end bands of a tangle over one edge have different heights after `φ`. -/
def HeightsNe (L : S.Tangle) (φ : F × Icc (-1 : ℝ) 1 ≃ₜ F × Icc (-1 : ℝ) 1) : Prop :=
  ∀ a (e : Bool) a' (e' : Bool) b, (a, e) ≠ (a', e') →
    (L.arc a (half, cond e 1 0, half)).1 ∈ range (S.edge b) →
    (L.arc a' (half, cond e' 1 0, half)).1 ∈ range (S.edge b) →
    ∀ s s', (φ (L.arc a (FramedLink.band s, cond e 1 0, half))).2 ≠
      (φ (L.arc a' (FramedLink.band s', cond e' 1 0, half))).2

/-- The image of a tangle under a restacking. -/
def restack (L : S.Tangle) (h : IsRestacking φ) (hne : HeightsNe L φ) : S.Tangle where
  link :=
    { ι := L.link.ι
      toFun := fun k => (ContinuousMap.mk φ φ.continuous).comp (L.link.toFun k)
      injective := fun _ _ hp => L.link.injective (φ.injective hp) }
  κ := L.κ
  arc a := (ContinuousMap.mk φ φ.continuous).comp (L.arc a)
  injective _ _ hp := L.injective (φ.injective hp)
  disjoint k x a y hxy := L.disjoint k x a y (φ.injective hxy)
  link_mem k x := h.mem_interior (L.link_mem k x)
  arc_mem a y h0 h1 := h.mem_interior (L.arc_mem a y h0 h1)
  end_mem a e s := by
    obtain ⟨⟨b, hb⟩, h1⟩ := L.end_mem a e s
    exact ⟨⟨b, by rw [← h.fst] at hb; exact hb⟩, h.abs_lt_one h1⟩
  end_vertical a e s := (h.fst _).trans ((L.end_vertical a e s).trans (h.fst _).symm)
  end_up a e s t hst := h.lt _ _ ((L.end_vertical a e s).trans (L.end_vertical a e t).symm)
    (L.end_up a e hst)
  heights_ne a e a' e' b hae hb hb' := hne a e a' e' b hae (by rw [← h.fst]; exact hb)
    (by rw [← h.fst]; exact hb')

/-- The ribbon of the image is the image of the ribbon. -/
theorem ribbon_restack (L : S.Tangle) (h : IsRestacking φ) (hne : HeightsNe L φ) :
    (restack L h hne).ribbon = φ '' L.ribbon := by
  ext x
  constructor
  · rintro (⟨k, θ, s, rfl⟩ | ⟨a, s, t, rfl⟩)
    · exact ⟨_, Or.inl ⟨k, θ, s, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨a, s, t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨k, θ, s, rfl⟩ | ⟨a, s, t, rfl⟩, rfl⟩
    · exact Or.inl ⟨k, θ, s, rfl⟩
    · exact Or.inr ⟨a, s, t, rfl⟩

/-- The part of a ribbon over an edge consists of end bands. -/
theorem exists_end_of_mem_ribbon (L : S.Tangle) {x : F × Icc (-1 : ℝ) 1} (hx : x ∈ L.ribbon)
    {b : S.Edge} (hb : x.1 ∈ range (S.edge b)) :
    ∃ a e s, L.arc a (FramedLink.band s, cond e 1 0, half) = x := by
  have hF : x.1 ∉ 𝓝.interior F := by
    obtain ⟨t, ht⟩ := hb
    have := S.edge_mem b t
    rw [ht, ← ModelWithCorners.compl_interior] at this
    exact this
  rcases hx with ⟨k, θ, s, rfl⟩ | ⟨a, s, t, rfl⟩
  · exact absurd (mem_interior_thickening.1 (L.link_mem k _)).1 hF
  · by_cases h0 : t = 0
    · exact ⟨a, false, s, by rw [h0]; rfl⟩
    by_cases h1 : t = 1
    · exact ⟨a, true, s, by rw [h1]; rfl⟩
    exact absurd (mem_interior_thickening.1 (L.arc_mem a (FramedLink.band s, t, half)
      (unitInterval.pos_iff_ne_zero.2 h0) (unitInterval.lt_one_iff_ne_one.2 h1))).1 hF

/-- If the image of the ribbon is the ribbon of a tangle, the end bands over one edge keep
different heights. -/
theorem heightsNe_of_ribbon_eq {L L' : S.Tangle} (h : IsRestacking φ)
    (hr : L'.ribbon = φ '' L.ribbon) : HeightsNe L φ := by
  intro a e a' e' b hae hb hb' s s' heq
  have hx := L.end_vertical a e (FramedLink.band s)
  have hy := L.end_vertical a' e' (FramedLink.band s')
  set x := L.arc a (FramedLink.band s, cond e 1 0, half) with hxd
  set y := L.arc a' (FramedLink.band s', cond e' 1 0, half) with hyd
  have mem : ∀ z ∈ L.ribbon, z.1 ∈ range (S.edge b) →
      ∃ α ε t, L'.arc α (FramedLink.band t, cond ε 1 0, half) = φ z := fun z hz hzb =>
    exists_end_of_mem_ribbon L' (hr ▸ mem_image_of_mem φ hz) (by rwa [h.fst])
  by_cases hxy : x.1 = y.1
  · have h1 : x = y := φ.injective (Prod.ext (by rw [h.fst, h.fst, hxy]) heq)
    have h2 := L.injective (a₁ := (a, _)) (a₂ := (a', _)) h1
    simp only [Prod.mk.injEq] at h2
    refine hae (Prod.ext h2.1 ?_)
    have h3 := h2.2.2.1
    revert h3
    cases e <;> cases e' <;> simp
  · obtain ⟨α, ε, t, hα⟩ := mem x (Or.inr ⟨a, s, _, rfl⟩) (hx ▸ hb)
    obtain ⟨α', ε', t', hα'⟩ := mem y (Or.inr ⟨a', s', _, rfl⟩) (hy ▸ hb')
    have h1 := (L'.end_vertical α ε (FramedLink.band t)).symm
    have h2 := (L'.end_vertical α' ε' (FramedLink.band t')).symm
    rw [hα, h.fst] at h1
    rw [hα', h.fst] at h2
    refine L'.heights_ne α ε α' ε' b (fun hp => hxy ?_) ?_ ?_ t t' ((congrArg Prod.snd hα).trans
      (heq.trans (congrArg Prod.snd hα').symm))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact h1.symm.trans h2
    · rw [h1, hx]
      exact hb
    · rw [h2, hy]
      exact hb'

/-- The middle of the band is the middle of the interval. -/
theorem band_half : FramedLink.band half = half := Subtype.ext (by norm_num [FramedLink.band])

/-- End bands over one edge whose middles are in order are in order altogether. -/
theorem HeightsNe.lt {L : S.Tangle} (hne : HeightsNe L φ) {a : L.κ} {e : Bool} {a' : L.κ}
    {e' : Bool} {b : S.Edge} (hae : (a, e) ≠ (a', e'))
    (hb : (L.arc a (half, cond e 1 0, half)).1 ∈ range (S.edge b))
    (hb' : (L.arc a' (half, cond e' 1 0, half)).1 ∈ range (S.edge b))
    (hlt : ((φ (L.arc a (half, cond e 1 0, half))).2 : ℝ) <
      (φ (L.arc a' (half, cond e' 1 0, half))).2) (s s' : I) :
    ((φ (L.arc a (FramedLink.band s, cond e 1 0, half))).2 : ℝ) <
      (φ (L.arc a' (FramedLink.band s', cond e' 1 0, half))).2 := by
  have hband : Continuous FramedLink.band := by
    unfold FramedLink.band
    fun_prop
  by_contra hn
  obtain ⟨⟨t, t'⟩, ht⟩ := mem_range_of_exists_le_of_exists_ge (c := (0 : ℝ))
    (f := fun q : I × I => ((φ (L.arc a' (FramedLink.band q.2, cond e' 1 0, half))).2 : ℝ) -
      (φ (L.arc a (FramedLink.band q.1, cond e 1 0, half))).2) (by fun_prop)
    ⟨(s, s'), by simpa using hn⟩ ⟨(half, half), by simpa [band_half] using hlt.le⟩
  exact hne a e a' e' b hae hb hb' t t' (Subtype.ext (by linarith [sub_eq_zero.1 ht]))

/-- The heights on the way from the identity to `φ` along straight lines. -/
def line (φ : F × Icc (-1 : ℝ) 1 ≃ₜ F × Icc (-1 : ℝ) 1) (t : I) (x : F × Icc (-1 : ℝ) 1) :
    F × Icc (-1 : ℝ) 1 :=
  (x.1, ⟨(1 - (t : ℝ)) * x.2 + t * (φ x).2, convex_Icc (-1 : ℝ) 1 x.2.2 (φ x).2.2
    (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)⟩)

/-- The stages of the straight line depend continuously on everything. -/
theorem continuous_line (φ : F × Icc (-1 : ℝ) 1 ≃ₜ F × Icc (-1 : ℝ) 1) :
    Continuous fun q : I × (F × Icc (-1 : ℝ) 1) => line φ q.1 q.2 := by
  unfold line
  fun_prop

/-- The order of two heights that `φ` keeps is kept at every stage. -/
theorem line_lt (φ : F × Icc (-1 : ℝ) 1 ≃ₜ F × Icc (-1 : ℝ) 1) (t : I)
    {x y : F × Icc (-1 : ℝ) 1} (h0 : (x.2 : ℝ) < y.2) (h1 : ((φ x).2 : ℝ) < (φ y).2) :
    ((line φ t x).2 : ℝ) < (line φ t y).2 := by
  change (1 - (t : ℝ)) * x.2 + t * (φ x).2 < (1 - (t : ℝ)) * y.2 + t * (φ y).2
  rcases t.2.1.eq_or_lt with h | h
  · rw [← h]
    linarith
  · nlinarith [mul_pos h (sub_pos.2 h1), mul_nonneg (sub_nonneg.2 t.2.2) (sub_pos.2 h0).le]

/-- Every stage of the straight line is a restacking. -/
theorem IsRestacking.exists_line [CompactSpace F] [T2Space F] (h : IsRestacking φ) (t : I) :
    ∃ e : F × Icc (-1 : ℝ) 1 ≃ₜ F × Icc (-1 : ℝ) 1, ⇑e = line φ t ∧ IsRestacking e := by
  have hlt : ∀ x y, x.1 = y.1 → (x.2 : ℝ) < y.2 → ((line φ t x).2 : ℝ) < (line φ t y).2 :=
    fun x y hxy hlt => line_lt φ t hlt (h.lt x y hxy hlt)
  have hcont : Continuous (line φ t) :=
    (continuous_line φ).comp (Continuous.prodMk_right t)
  have hinj : Function.Injective (line φ t) := by
    intro x y hxy
    have h1 : x.1 = y.1 := (Prod.ext_iff.1 hxy).1
    refine Prod.ext h1 (Subtype.ext ?_)
    rcases lt_trichotomy (x.2 : ℝ) y.2 with h2 | h2 | h2
    · exact absurd (hlt x y h1 h2) (by rw [hxy]; exact lt_irrefl _)
    · exact h2
    · exact absurd (hlt y x h1.symm h2) (by rw [hxy]; exact lt_irrefl _)
  have hsurj : Function.Surjective (line φ t) := by
    rintro ⟨p, u⟩
    have hc : Continuous fun v : Icc (-1 : ℝ) 1 => ((line φ t (p, v)).2 : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp (hcont.comp (Continuous.prodMk_right p)))
    obtain ⟨v, hv⟩ := mem_range_of_exists_le_of_exists_ge (c := (u : ℝ)) hc
      ⟨⟨-1, by norm_num⟩, by simp only [line, h.apply_neg_one]; linarith [u.2.1]⟩
      ⟨⟨1, by norm_num⟩, by simp only [line, h.apply_one]; linarith [u.2.2]⟩
    exact ⟨(p, v), Prod.ext rfl (Subtype.ext hv)⟩
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩), rfl,
    ⟨fun _ => rfl, hlt⟩⟩

/-- **Restackings that keep the order of the ends do not change the isotopy class.** Let `φ` be a
restacking of the thickened surface that carries the ribbon, the core and the states of `L` to those
of `L'` and keeps the order of any two ends of `L` over one edge. Then `L` and `L'` are isotopic. -/
theorem isotopic_of_restacking {L L' : S.StatedTangle} (h : IsRestacking φ)
    (hr : L'.ribbon = φ '' L.ribbon) (hc : range L'.core = φ '' range L.core)
    (hs : ∀ y v, L'.HasState y v ↔ ∃ x, L.HasState x v ∧ φ x = y)
    (ho : ∀ b, ∀ x ∈ L.ends, ∀ y ∈ L.ends, x.1 ∈ range (S.edge b) → y.1 ∈ range (S.edge b) →
      (x.2 : ℝ) < y.2 → ((φ x).2 : ℝ) < (φ y).2) : L.Isotopic L' := by
  have : CompactSpace F := S.compactSpace
  have : T2Space F := S.t2Space
  have hne : HeightsNe L.toTangle φ := heightsNe_of_ribbon_eq h hr
  have hne₀ : HeightsNe L.toTangle (Homeomorph.refl _) := fun a e a' e' b hae hb hb' s s' =>
    L.heights_ne a e a' e' b hae hb hb' s s'
  refine ⟨⟨φ, φ.continuous⟩, ⟨⟨{
    toFun := fun q => line φ q.1 q.2
    continuous_toFun := continuous_line φ
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_
    prop' := fun t => ?_ }⟩, hr.symm, hc.symm⟩, fun x v => ?_⟩
  · exact Prod.ext rfl (Subtype.ext (by simp [line]))
  · exact Prod.ext (h.fst x).symm (Subtype.ext (by simp [line]))
  · obtain ⟨e, he, hes⟩ := h.exists_line t
    refine ⟨⟨e, he⟩, fun b x hx => hx, fun x hx y hy ⟨b, hxb, hyb⟩ hlt =>
      line_lt φ t hlt (ho b x hx y hy hxb hyb hlt), ?_⟩
    have key : ∀ a (i : Bool) a' (i' : Bool) b, (a, i) ≠ (a', i') →
        (L.arc a (half, cond i 1 0, half)).1 ∈ range (S.edge b) →
        (L.arc a' (half, cond i' 1 0, half)).1 ∈ range (S.edge b) →
        ((L.arc a (half, cond i 1 0, half)).2 : ℝ) < (L.arc a' (half, cond i' 1 0, half)).2 →
        ∀ s s', (e (L.arc a (FramedLink.band s, cond i 1 0, half))).2 ≠
          (e (L.arc a' (FramedLink.band s', cond i' 1 0, half))).2 := by
      intro a i a' i' b hai hb hb' hlt s s' heq
      rw [he] at heq
      exact (line_lt φ t (hne₀.lt hai hb hb' hlt s s') (hne.lt hai hb hb'
        (ho b _ ⟨a, i, rfl⟩ _ ⟨a', i', rfl⟩ hb hb' hlt) s s')).ne (congrArg Subtype.val heq)
    have hne' : HeightsNe L.toTangle e := by
      intro a i a' i' b hai hb hb' s s'
      have hmid : (L.arc a (half, cond i 1 0, half)).2 ≠
          (L.arc a' (half, cond i' 1 0, half)).2 := by
        have := L.heights_ne a i a' i' b hai hb hb' half half
        rwa [band_half] at this
      rcases lt_or_gt_of_ne hmid with hlt | hlt
      · exact key a i a' i' b hai hb hb' hlt s s'
      · exact (key a' i' a i b hai.symm hb' hb hlt s' s).symm
    exact ⟨restack L.toTangle hes hne', by rw [ribbon_restack, he]; rfl⟩
  · rw [hs]
    constructor
    · exact fun hx => ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hxy⟩
      rwa [← φ.injective hxy]

end ComplementaryLemmas.Restack
