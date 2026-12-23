/-
Collapses of the plane along horizontals and verticals, piecewise linear on each.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Collapses of the plane along lines

A collapse of a set `L` onto a set `L'` is a continuous map of the plane which has its support in
the square `[-10, 10]²`, under which `L` is the preimage of `L'` and which is bijective beside
them, so that the complements are homeomorphic.  The basic ones move an interval on each
horizontal, or on each vertical, affinely onto another one, which may be a point.

## Main definitions

* `DefectTQFT.FRS.IsCollapse k L L'`: the collapses.
* `DefectTQFT.FRS.slide lo hi m w n s`: the piecewise linear map of the line.

## Main results

* `DefectTQFT.FRS.IsCollapse.comp`, `DefectTQFT.FRS.IsCollapse.swap`: composites and transposes.
* `DefectTQFT.FRS.isCollapse_slide`: the collapse by slides of the horizontals.
-/

open Set Function

noncomputable section

namespace DefectTQFT.FRS

/-- The square which holds the supports of the collapses. -/
def collapseSquare : Set (ℝ × ℝ) :=
  Icc (-10) 10 ×ˢ Icc (-10) 10

/-- The map `k` collapses the set `L` onto `L'` inside the square. -/
structure IsCollapse (k : ℝ × ℝ → ℝ × ℝ) (L L' : Set (ℝ × ℝ)) : Prop where
  continuous : Continuous k
  fixed : ∀ q ∉ collapseSquare, k q = q
  mapsTo : MapsTo k collapseSquare collapseSquare
  surjective : Surjective k
  preimage : ∀ q, k q ∈ L' ↔ q ∈ L
  injOn : InjOn k Lᶜ

/-- Collapses compose. -/
theorem IsCollapse.comp {k k' : ℝ × ℝ → ℝ × ℝ} {L L' L'' : Set (ℝ × ℝ)}
    (h' : IsCollapse k' L' L'') (h : IsCollapse k L L') : IsCollapse (k' ∘ k) L L'' where
  continuous := h'.continuous.comp h.continuous
  fixed q hq := by rw [comp_apply, h.fixed q hq, h'.fixed q hq]
  mapsTo := h'.mapsTo.comp h.mapsTo
  surjective := h'.surjective.comp h.surjective
  preimage q := (h'.preimage (k q)).trans (h.preimage q)
  injOn := h'.injOn.comp h.injOn fun q hq h2 => hq ((h.preimage q).1 h2)

/-- The transpose of a collapse. -/
theorem IsCollapse.swap {k : ℝ × ℝ → ℝ × ℝ} {L L' : Set (ℝ × ℝ)}
    (h : IsCollapse k L L') :
    IsCollapse (Prod.swap ∘ k ∘ Prod.swap) (Prod.swap ⁻¹' L) (Prod.swap ⁻¹' L') where
  continuous := continuous_swap.comp (h.continuous.comp continuous_swap)
  fixed q hq := by
    rw [comp_apply, comp_apply, h.fixed q.swap fun hc => hq ⟨hc.2, hc.1⟩, Prod.swap_swap]
  mapsTo q hq := by
    obtain ⟨h1, h2⟩ := h.mapsTo (x := q.swap) ⟨hq.2, hq.1⟩
    exact ⟨h2, h1⟩
  surjective := Prod.swap_surjective.comp (h.surjective.comp Prod.swap_surjective)
  preimage q := by simpa using h.preimage q.swap
  injOn q hq q' hq' e := Prod.swap_injective (h.injOn hq hq' (Prod.swap_injective e))

/-- The map of the line which is the identity outside `[lo, hi]` and maps `[m, m + w]` to
`[n, n + s * w]` and the two intervals beside it linearly. -/
def slide (lo hi m w n s x : ℝ) : ℝ :=
  min x lo + max (x - hi) 0 + (n - lo) / (m - lo) * (max lo (min x m) - lo) +
    s * (max m (min x (m + w)) - m) +
    (hi - n - s * w) / (hi - m - w) * (max (m + w) (min x hi) - (m + w))

/-- The conditions on the intervals of a slide. -/
structure IsSlide (lo hi m w n s : ℝ) : Prop where
  lo_lt : lo < m
  lo_lt' : lo < n
  width : 0 ≤ w
  slope : 0 ≤ s
  lt_hi : m + w < hi
  lt_hi' : n + s * w < hi

namespace IsSlide

variable {lo hi m w n s : ℝ} (h : IsSlide lo hi m w n s) {x y : ℝ}

include h

/-- A slide is monotone. -/
theorem monotone : Monotone (slide lo hi m w n s) := fun x y hxy => by
  have h1 : 0 ≤ (n - lo) / (m - lo) :=
    div_nonneg (by linarith [h.lo_lt']) (by linarith [h.lo_lt])
  have h2 : 0 ≤ (hi - n - s * w) / (hi - m - w) :=
    div_nonneg (by linarith [h.lt_hi']) (by linarith [h.lt_hi])
  have h3 := h.slope
  unfold slide
  gcongr

/-- Below its support a slide is the identity. -/
theorem apply_of_le (hx : x ≤ lo) : slide lo hi m w n s x = x := by
  obtain ⟨h1, -, h3, -, h5, -⟩ := h
  have e2 : min x m = x := min_eq_left (by linarith)
  have e4 : min x (m + w) = x := min_eq_left (by linarith)
  have e6 : min x hi = x := min_eq_left (by linarith)
  rw [slide, min_eq_left hx, max_eq_right (by linarith : x - hi ≤ 0), e2, max_eq_left hx, e4,
    max_eq_left (by linarith : x ≤ m), e6, max_eq_left (by linarith : x ≤ m + w)]
  ring

/-- The values left of the interval. -/
theorem apply_left (hx : lo ≤ x) (hxm : x ≤ m) :
    slide lo hi m w n s x = lo + (n - lo) / (m - lo) * (x - lo) := by
  obtain ⟨-, -, h3, -, h5, -⟩ := h
  rw [slide, min_eq_right hx, max_eq_right (by linarith : x - hi ≤ 0), min_eq_left hxm,
    max_eq_right hx, min_eq_left (by linarith : x ≤ m + w), max_eq_left hxm,
    min_eq_left (by linarith : x ≤ hi), max_eq_left (by linarith : x ≤ m + w)]
  ring

/-- The values on the interval. -/
theorem apply_mid (hx : m ≤ x) (hxw : x ≤ m + w) :
    slide lo hi m w n s x = n + s * (x - m) := by
  obtain ⟨h1, -, h3, -, h5, -⟩ := h
  have hne : m - lo ≠ 0 := by linarith
  rw [slide, min_eq_right (by linarith : lo ≤ x), max_eq_right (by linarith : x - hi ≤ 0),
    min_eq_right hx, max_eq_right h1.le, min_eq_left hxw, max_eq_right hx,
    min_eq_left (by linarith : x ≤ hi), max_eq_left hxw, div_mul_cancel₀ _ hne]
  ring

/-- The values right of the interval. -/
theorem apply_right (hxm : m + w ≤ x) (hx : x ≤ hi) :
    slide lo hi m w n s x =
      n + s * w + (hi - n - s * w) / (hi - m - w) * (x - (m + w)) := by
  obtain ⟨h1, -, h3, -, h5, -⟩ := h
  have hne : m - lo ≠ 0 := by linarith
  rw [slide, min_eq_right (by linarith : lo ≤ x), max_eq_right (by linarith : x - hi ≤ 0),
    min_eq_right (by linarith : m ≤ x), max_eq_right h1.le, min_eq_right hxm,
    max_eq_right (by linarith : m ≤ m + w), min_eq_left hx, max_eq_right hxm,
    div_mul_cancel₀ _ hne]
  ring

/-- Above its support a slide is the identity. -/
theorem apply_of_ge (hx : hi ≤ x) : slide lo hi m w n s x = x := by
  obtain ⟨h1, -, h3, -, h5, -⟩ := h
  have hne : m - lo ≠ 0 := by linarith
  have hne' : hi - m - w ≠ 0 := by linarith
  rw [slide, min_eq_right (by linarith : lo ≤ x), max_eq_left (by linarith : 0 ≤ x - hi),
    min_eq_right (by linarith : m ≤ x), max_eq_right h1.le,
    min_eq_right (by linarith : m + w ≤ x), max_eq_right (by linarith : m ≤ m + w),
    min_eq_right hx, max_eq_right h5.le, div_mul_cancel₀ _ hne,
    show hi - (m + w) = hi - m - w by ring, div_mul_cancel₀ _ hne']
  ring

/-- The start of the interval goes to the start of the image. -/
theorem apply_start : slide lo hi m w n s m = n := by
  rw [h.apply_mid le_rfl (by linarith [h.width])]
  ring

/-- The end of the interval goes to the end of the image. -/
theorem apply_end : slide lo hi m w n s (m + w) = n + s * w := by
  rw [h.apply_mid (by linarith [h.width]) le_rfl]
  ring

/-- The slide is strictly increasing up to the interval. -/
theorem strictMonoOn_left : StrictMonoOn (slide lo hi m w n s) (Iic m) := by
  intro x hx y hy hxy
  have hc : 0 < (n - lo) / (m - lo) := div_pos (by linarith [h.lo_lt']) (by linarith [h.lo_lt])
  rcases le_total y lo with hy' | hy'
  · rwa [h.apply_of_le hy', h.apply_of_le (hxy.le.trans hy')]
  rw [h.apply_left hy' hy]
  rcases le_total lo x with hx' | hx'
  · rw [h.apply_left hx' hx]
    gcongr
  · rw [h.apply_of_le hx']
    rcases hy'.lt_or_eq with h' | h'
    · linarith [mul_pos hc (show 0 < y - lo by linarith)]
    · subst h'
      simpa using hxy

/-- The slide is strictly increasing from the interval on. -/
theorem strictMonoOn_right : StrictMonoOn (slide lo hi m w n s) (Ici (m + w)) := by
  intro x hx y hy hxy
  have hne : hi - m - w ≠ 0 := by linarith [h.lt_hi]
  have hc : 0 < (hi - n - s * w) / (hi - m - w) :=
    div_pos (by linarith [h.lt_hi']) (by linarith [h.lt_hi])
  rcases le_total hi x with hx' | hx'
  · rwa [h.apply_of_ge hx', h.apply_of_ge (hx'.trans hxy.le)]
  rw [h.apply_right hx hx']
  rcases le_total y hi with hy' | hy'
  · rw [h.apply_right hy hy']
    gcongr
  · rw [h.apply_of_ge hy']
    have e : (hi - n - s * w) / (hi - m - w) * (hi - (m + w)) = hi - n - s * w := by
      rw [show hi - (m + w) = hi - m - w by ring, div_mul_cancel₀ _ hne]
    have h1 : (hi - n - s * w) / (hi - m - w) * (x - (m + w)) ≤
        (hi - n - s * w) / (hi - m - w) * (hi - (m + w)) := by gcongr
    rcases hy'.lt_or_eq with h' | h'
    · linarith
    · subst h'
      linarith [mul_lt_mul_of_pos_left (show x - (m + w) < hi - (m + w) by linarith) hc]

/-- Left of the interval the values are left of its image. -/
theorem apply_lt (hx : x < m) : slide lo hi m w n s x < n :=
  (h.strictMonoOn_left hx.le (le_refl m) hx).trans_eq h.apply_start

/-- Right of the interval the values are right of its image. -/
theorem lt_apply (hx : m + w < x) : n + s * w < slide lo hi m w n s x :=
  h.apply_end.symm.trans_lt (h.strictMonoOn_right (le_refl (m + w)) hx.le hx)

/-- Two points with one value are in the interval, which then is collapsed. -/
theorem mem_of_eq (e : slide lo hi m w n s x = slide lo hi m w n s y) (hxy : x < y) :
    s = 0 ∧ x ∈ Icc m (m + w) ∧ y ∈ Icc m (m + w) := by
  rcases lt_or_ge x m with hx | hx
  · rcases le_or_gt y m with hy | hy
    · exact absurd e (h.strictMonoOn_left hx.le hy hxy).ne
    · exact absurd e ((h.apply_lt hx).trans_le
        (h.apply_start.symm.trans_le (h.monotone hy.le))).ne
  rcases lt_or_ge (m + w) y with hy | hy
  · rcases le_or_gt (m + w) x with hx' | hx'
    · exact absurd e (h.strictMonoOn_right hx' hy.le hxy).ne
    · exact absurd e (((h.monotone hx'.le).trans_eq h.apply_end).trans_lt (h.lt_apply hy)).ne
  rw [h.apply_mid hx (hxy.le.trans hy), h.apply_mid (hx.trans hxy.le) hy] at e
  refine ⟨le_antisymm (not_lt.1 fun hs => ?_) h.slope, ⟨hx, hxy.le.trans hy⟩, hx.trans hxy.le, hy⟩
  linarith [mul_lt_mul_of_pos_left (show x - m < y - m by linarith) hs]

/-- With a positive slope, or on a point, a slide is strictly increasing. -/
theorem strictMono (hs : 0 < s ∨ w = 0) : StrictMono (slide lo hi m w n s) := fun a b hab => by
  refine (h.monotone hab.le).lt_of_ne fun e => ?_
  obtain ⟨h0, ha, hb⟩ := h.mem_of_eq e hab
  rcases hs with hs | hs
  · exact hs.ne' h0
  · linarith [ha.1, hb.2]

/-- A point off the interval which goes to a value is the only one, so is any point when the
interval is not collapsed. -/
theorem apply_eq_iff {c d : ℝ} (hc : slide lo hi m w n s c = d)
    (hout : c ∉ Icc m (m + w) ∨ 0 < s ∨ w = 0) : slide lo hi m w n s x = d ↔ x = c := by
  refine ⟨fun e => ?_, fun e => e ▸ hc⟩
  rcases hout with hout | hout
  · rcases lt_trichotomy x c with hlt | rfl | hlt
    · exact absurd (h.mem_of_eq (e.trans hc.symm) hlt).2.2 hout
    · rfl
    · exact absurd (h.mem_of_eq (hc.trans e.symm) hlt).2.1 hout
  · exact (h.strictMono hout).injective (e.trans hc.symm)

end IsSlide

/-- Nothing moves under a slide of an interval onto itself. -/
theorem slide_self {lo hi m w x : ℝ} (h : IsSlide lo hi m w m 1) :
    slide lo hi m w m 1 x = x := by
  have hne : m - lo ≠ 0 := by linarith [h.lo_lt]
  have hne' : hi - m - w ≠ 0 := by linarith [h.lt_hi]
  rcases le_total x lo with hx | hx
  · exact h.apply_of_le hx
  rcases le_total x m with hx1 | hx1
  · rw [h.apply_left hx hx1, div_self hne]
    ring
  rcases le_total x (m + w) with hx2 | hx2
  · rw [h.apply_mid hx1 hx2]
    ring
  rcases le_total x hi with hx3 | hx3
  · rw [h.apply_right hx2 hx3, show hi - m - 1 * w = hi - m - w by ring, div_self hne']
    ring
  · exact h.apply_of_ge hx3

/-- Left of the interval nothing moves if its start stays. -/
theorem IsSlide.apply_eq_self {lo hi m w s x : ℝ} (h : IsSlide lo hi m w m s) (hx : x ≤ m) :
    slide lo hi m w m s x = x := by
  rcases le_total x lo with h1 | h1
  · exact h.apply_of_le h1
  · rw [h.apply_left h1 hx, div_self (by linarith [h.lo_lt] : m - lo ≠ 0)]
    ring

variable {lo hi m w n s : ℝ → ℝ}

/-- The slides of the horizontals. -/
def slideMap (lo hi m w n s : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (slide (lo q.2) (hi q.2) (m q.2) (w q.2) (n q.2) (s q.2) q.1, q.2)

/-- **Slides of the horizontals are collapses.** -/
theorem isCollapse_slide (hlo : Continuous lo) (hhi : Continuous hi) (hm : Continuous m)
    (hw : Continuous w) (hn : Continuous n) (hs : Continuous s)
    (hfit : ∀ y, IsSlide (lo y) (hi y) (m y) (w y) (n y) (s y))
    (hbox : ∀ y, (y ∈ Icc (-10) 10 ∧ -10 ≤ lo y ∧ hi y ≤ 10) ∨ (n y = m y ∧ s y = 1))
    {L L' : Set (ℝ × ℝ)} (hpre : ∀ x y, slideMap lo hi m w n s (x, y) ∈ L' ↔ (x, y) ∈ L)
    (hzero : ∀ y, s y = 0 → ∀ x ∈ Icc (m y) (m y + w y), (x, y) ∈ L) :
    IsCollapse (slideMap lo hi m w n s) L L' := by
  have hid : ∀ x y, (x ∉ Ioo (-10 : ℝ) 10 ∨ y ∉ Icc (-10 : ℝ) 10) →
      slide (lo y) (hi y) (m y) (w y) (n y) (s y) x = x := fun x y hq => by
    rcases hbox y with ⟨hy, hl, hh⟩ | ⟨h1, h2⟩
    · have hx := hq.resolve_right (fun hy' => hy' hy)
      rcases not_and_or.1 hx with hx | hx
      · exact (hfit y).apply_of_le (by linarith [not_lt.1 hx])
      · exact (hfit y).apply_of_ge (by linarith [not_lt.1 hx])
    · have := hfit y
      rw [h1, h2] at this ⊢
      exact slide_self this
  have hne : ∀ q : ℝ × ℝ, m q.2 - lo q.2 ≠ 0 := fun q => by linarith [(hfit q.2).lo_lt]
  have hne' : ∀ q : ℝ × ℝ, hi q.2 - m q.2 - w q.2 ≠ 0 := fun q => by
    linarith [(hfit q.2).lt_hi]
  have hc : Continuous (slideMap lo hi m w n s) := by
    unfold slideMap slide
    fun_prop (disch := assumption)
  refine ⟨hc, fun q hq => ?_, fun q hq => ⟨?_, hq.2⟩, fun q => ?_, fun q => hpre q.1 q.2, ?_⟩
  · refine Prod.ext (hid q.1 q.2 ?_) rfl
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact hq ⟨Ioo_subset_Icc_self h.1, h.2⟩
  · have hb : ∀ x ∉ Ioo (-10 : ℝ) 10, (slideMap lo hi m w n s (x, q.2)).1 = x := fun x hx =>
      hid x q.2 (.inl hx)
    have h1 := hb (-10) (fun h => lt_irrefl _ h.1)
    have h2 := hb 10 (fun h => lt_irrefl _ h.2)
    exact ⟨h1 ▸ (hfit q.2).monotone hq.1.1, h2 ▸ (hfit q.2).monotone hq.1.2⟩
  · obtain ⟨x, hx⟩ : q.1 ∈ range fun x => (slideMap lo hi m w n s (x, q.2)).1 := by
      have hf : Continuous fun x => (slideMap lo hi m w n s (x, q.2)).1 :=
        (continuous_fst.comp hc).comp (continuous_id.prodMk continuous_const)
      refine mem_range_of_exists_le_of_exists_ge hf
        ⟨min q.1 (-10), ?_⟩ ⟨max q.1 10, ?_⟩
      · show slide _ _ _ _ _ _ _ ≤ _
        rw [hid _ _ (.inl fun h => by linarith [h.1, min_le_right q.1 (-10 : ℝ)])]
        exact min_le_left _ _
      · show _ ≤ slide _ _ _ _ _ _ _
        rw [hid _ _ (.inl fun h => by linarith [h.2, le_max_right q.1 (10 : ℝ)])]
        exact le_max_left _ _
    exact ⟨(x, q.2), Prod.ext hx rfl⟩
  · rintro ⟨x, y⟩ hq ⟨x', y'⟩ hq' e
    obtain ⟨e1, rfl⟩ := Prod.ext_iff.1 e
    rcases lt_trichotomy x x' with h | rfl | h
    · obtain ⟨h0, hx, -⟩ := (hfit y).mem_of_eq e1 h
      exact absurd (hzero y h0 x hx) hq
    · rfl
    · obtain ⟨h0, hx, -⟩ := (hfit y).mem_of_eq e1.symm h
      exact absurd (hzero y h0 x' hx) hq'

end DefectTQFT.FRS

end
