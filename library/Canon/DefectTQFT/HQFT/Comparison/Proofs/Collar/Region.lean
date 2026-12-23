/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Sides

/-!
# The region of a segment on the page

On the page the straight place is continuous.  In it the region of a segment is the interior of the
unit of its size and its closed triangles make the unit, and the move of the unit onto the
rectangle of the coupon stays on the page.  The level of the move gives the depth of the squeeze.

## Main definitions

* `FieldTheoryResults.PinchCollar.Segment.level`: the level of a point of the page.
* `FieldTheoryResults.PinchCollar.Segment.depth`: the depth of the squeeze about one segment.
* `FieldTheoryResults.PinchCollar.Segment.movedPoint`: the moved point of the page.

## Main results

* `FieldTheoryResults.PinchCollar.Segment.mem_segmentOpen_iff`: the region by the size.
* `FieldTheoryResults.PinchCollar.Segment.gauge_le_one_iff_exists`: the unit by the triangles.
* `FieldTheoryResults.PinchCollar.Segment.depth_eq_zero_iff`: the squeeze is the region.
* `FieldTheoryResults.PinchCollar.Segment.rect_coord_lt_one_iff`: the rectangle in both places.
-/

open Set Filter Topology
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model (IsSize rectSize hexSize mid halfWide peak straighten
  flatten)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages

noncomputable section

namespace FieldTheoryResults.PinchCollar

variable {n : ℕ}

/-- **The flattening is continuous on the disc of the page.** -/
theorem continuousOn_flatten (n : ℕ) :
    ContinuousOn (flatten n) {z | ‖z + 9‖ ≤ (n : ℝ) + 9} := by
  have hclosed : IsClosed (Model.hexagon n) := isClosed_le
    ((Model.continuous_hexSize n).comp (continuous_id.sub continuous_const)) continuous_const
  have hcpt : IsCompact (Model.hexagon n) := by
    refine (Metric.isCompact_iff_isClosed_bounded.2 ⟨hclosed, ?_⟩)
    refine (((isCompact_Icc (a := mid n - halfWide n) (b := mid n + halfWide n)).reProdIm
      (isCompact_Icc (a := -peak n) (b := peak n)))).isBounded.subset fun z hz => ?_
    obtain ⟨hx, hy⟩ := max_le_iff.1 (show hexSize n (z - mid n) ≤ 1 from hz)
    have hw := Model.halfWide_pos n
    have hP := Model.one_lt_peak n
    rw [div_le_one hw] at hx
    have hy' : |(z - mid n).im| / peak n ≤ 1 := le_trans (le_add_of_nonneg_right (mul_nonneg
      (abs_nonneg _) (div_nonneg (sub_nonneg.2 ((div_le_one (by linarith)).2 hP.le)) hw.le))) hy
    rw [div_le_one (by linarith)] at hy'
    simp only [Complex.sub_re, Complex.ofReal_re] at hx
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at hy'
    obtain ⟨a, b⟩ := abs_le.1 hx
    exact ⟨⟨by linarith, by linarith⟩, abs_le.1 hy'⟩
  refine continuousOn_iff_isClosed.2 fun C hC => ⟨straighten n '' (C ∩ Model.hexagon n),
    ((hcpt.inter_left hC).image (Model.continuous_straighten n)).isClosed, Set.ext fun z => ?_⟩
  constructor
  · rintro ⟨hz, hd⟩
    refine ⟨⟨_, ⟨hz, (Model.norm_straighten_add_nine_le_iff n _).1.1 ?_⟩,
      Model.straighten_flatten n z⟩, hd⟩
    rwa [Model.straighten_flatten]
  · rintro ⟨⟨u, ⟨hu, -⟩, rfl⟩, hd⟩
    exact ⟨show flatten n _ ∈ C by rwa [Model.flatten_straighten], hd⟩

namespace Segment

variable (s : Segment n)

/-- The straight place is continuous on the page. -/
theorem continuous_coord : Continuous s.coord :=
  ((continuousOn_flatten n).comp_continuous continuous_subtype_val fun x => x.2.1).sub
    continuous_const

/-- A straight place determines the point. -/
theorem straighten_coord (x : page n) : straighten n ((s.centre : ℂ) + s.coord x) = (x : ℂ) := by
  rw [coord, add_sub_cancel, Model.straighten_flatten]

/-- The straight place is injective. -/
theorem coord_injective : Function.Injective s.coord := fun x y e =>
  Subtype.ext (by rw [← s.straighten_coord x, e, s.straighten_coord y])

/-- Near a slot the straight place is the place. -/
theorem coord_of_near {k : Fin n} {x : page n} (hx : ‖(x : ℂ) - k.val‖ ≤ 1 / 10) :
    s.coord x = (x : ℂ) - s.centre := by
  have e : straighten n (x : ℂ) = x :=
    Model.straighten_of_near (c := slots n) isCentres_slots (k := k) hx
  rw [coord]
  conv_lhs => rw [← e, Model.flatten_straighten]

/-- The discs about the slots of the segment are in the unit, strictly. -/
theorem gauge_lt_one_of_slot {k : Fin n} (h₀ : s.first ≤ (k : ℕ)) (h₁ : (k : ℕ) < s.first + s.size)
    {z : ℂ} (hz : ‖z - (k : ℕ)‖ ≤ 1 / 10) : s.gauge (z - s.centre) < 1 := by
  rcases eq_or_ne (z - s.centre : ℂ) 0 with h | h
  · rw [h, s.isSize_gauge.map_zero]
    exact one_pos
  · exact (s.gauge_lt_rect h).trans_le ((s.rect_le_core h₀ h₁ hz).trans s.core_mem.2.le)

/-- The edge of the unit is away from the discs about all slots. -/
theorem lt_norm_sub_of_gauge_eq_one {x : page n} (hx : s.gauge (s.coord x) = 1) (k : Fin n) :
    1 / 10 < ‖(x : ℂ) - k.val‖ := by
  refine lt_of_not_ge fun hle => ?_
  rw [s.coord_of_near hle] at hx
  by_cases h : s.first ≤ (k : ℕ) ∧ (k : ℕ) < s.first + s.size
  · exact (s.gauge_lt_one_of_slot h.1 h.2 hle).ne hx
  · exact (s.one_lt_gauge_of_slot k.isLt (by omega) hle).ne' hx

/-- Points on the rays near a point of the edge of the unit are near it. -/
theorem eventually_mem_of_gauge_eq_one {O : Set (page n)} (hO : IsOpen O) {x : page n} (hx : x ∈ O)
    (hg : s.gauge (s.coord x) = 1) : ∀ᶠ τ in 𝓝 (1 : ℝ),
      (∀ k : Fin n, 1 / 20 < ‖straighten n ((s.centre : ℂ) + τ • s.coord x) - k.val‖) ∧
      ∀ hy : straighten n ((s.centre : ℂ) + τ • s.coord x) ∈ page n, (⟨_, hy⟩ : page n) ∈ O := by
  set f : ℝ → ℂ := fun τ => straighten n ((s.centre : ℂ) + τ • s.coord x)
  have hf : Tendsto f (𝓝 1) (𝓝 (x : ℂ)) := by
    have hc : Continuous f := (Model.continuous_straighten n).comp (by fun_prop)
    have h := hc.tendsto 1
    rwa [show f 1 = (x : ℂ) by simp [f, s.straighten_coord x]] at h
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hO
  refine (eventually_all.2 fun k => ?_).and ((hf.eventually (hU.mem_nhds hx)).mono fun τ h _ => h)
  exact hf.eventually ((isOpen_lt continuous_const (by fun_prop :
    Continuous fun z : ℂ => ‖z - k.val‖)).mem_nhds
      (show (1 / 20 : ℝ) < _ by linarith [s.lt_norm_sub_of_gauge_eq_one hg k]))

variable (w : List (Fin (n - 1) × Bool))

/-- **The region of a segment is where its size is below one.** -/
theorem mem_segmentOpen_iff (x : page n) :
    x ∈ segmentOpen w s.first s.size ↔ s.gauge (s.coord x) < 1 := by
  refine ⟨fun hx => ?_, fun hx => by_contra fun h => ?_⟩
  · obtain ⟨i, q, e⟩ := exists_turned_tri_eq w x
    have hi : i ∈ segmentTriangles n s.first s.size := by
      by_contra hi
      exact (notMem_segmentOpen_iff w).2 ⟨i, hi, q, e⟩ hx
    refine ((e ▸ (s.gauge_coord_tri w i q).1 hi :)).lt_of_ne fun hg => ?_
    have hin : x ∈ innerPage n := by
      by_contra hb
      obtain ⟨k, hk, hkx⟩ := exists_circle_of_mem_segmentOpen w hx hb
      have := s.lt_norm_sub_of_gauge_eq_one hg k
      linarith
    have hdisc : ∀ᶠ τ in 𝓝 (1 : ℝ),
        ‖straighten n ((s.centre : ℂ) + τ • s.coord x) + 9‖ < (n : ℝ) + 9 := by
      have hc : Continuous fun τ : ℝ => ‖straighten n ((s.centre : ℂ) + τ • s.coord x) + 9‖ :=
        (((Model.continuous_straighten n).comp (by fun_prop)).add continuous_const).norm
      refine hc.tendsto 1 |>.eventually (isOpen_Iio.mem_nhds ?_)
      rw [one_smul, s.straighten_coord, mem_Iio]
      exact hin.1
    obtain ⟨τ, hτ, ⟨hholes, hmem⟩, hd⟩ := (((frequently_gt_nhds (1 : ℝ)).and_eventually
      ((s.eventually_mem_of_gauge_eq_one (isOpen_segmentOpen w) hx hg).and hdisc))).exists
    have hy : straighten n ((s.centre : ℂ) + τ • s.coord x) ∈ page n :=
      ⟨hd.le, fun k => (hholes k).le⟩
    have hO := hmem hy
    obtain ⟨j, q', e'⟩ := exists_turned_tri_eq w (⟨_, hy⟩ : page n)
    have hj : j ∈ segmentTriangles n s.first s.size := by
      by_contra hj
      exact (notMem_segmentOpen_iff w).2 ⟨j, hj, q', e'⟩ hO
    have := (s.gauge_coord_tri w j q').1 hj
    rw [e', show s.coord ⟨_, hy⟩ = τ • s.coord x by
      rw [coord, Model.flatten_straighten, add_sub_cancel_left],
      s.isSize_gauge.smul τ (by linarith), hg, mul_one] at this
    linarith
  · obtain ⟨i, hi, q, rfl⟩ := (notMem_segmentOpen_iff w).1 h
    linarith [(s.gauge_coord_tri w i q).2 hi]

/-- **The closed triangles of a segment make the unit of its size.** -/
theorem gauge_le_one_iff_exists (x : page n) : s.gauge (s.coord x) ≤ 1 ↔
    ∃ i ∈ segmentTriangles n s.first s.size, ∃ q, (turnedLayering w).tri 0 i q = x := by
  refine ⟨fun hx => by_contra fun h => ?_, fun ⟨i, hi, q, e⟩ =>
    e ▸ (s.gauge_coord_tri w i q).1 hi⟩
  push Not at h
  obtain ⟨i, q, e⟩ := exists_turned_tri_eq w x
  have hge : 1 ≤ s.gauge (s.coord x) :=
    e ▸ (s.gauge_coord_tri w i q).2 fun hi => h i hi q e
  have hg := le_antisymm hx hge
  set C : Set (page n) :=
    ⋃ i ∈ segmentTriangles n s.first s.size, range ((turnedLayering w).tri 0 i)
  have hC : IsClosed C := (segmentTriangles n s.first s.size).finite_toSet.isClosed_biUnion
    fun i _ => (isCompact_range ((turnedLayering w).tri 0 i).continuous).isClosed
  have hxC : x ∈ Cᶜ := by
    simp only [C, mem_compl_iff, mem_iUnion, mem_range, not_exists]
    exact h
  obtain ⟨τ, hτ, hτ0, hholes, hmem⟩ := ((frequently_lt_nhds (1 : ℝ)).and_eventually
    (((lt_mem_nhds one_pos).and
      (s.eventually_mem_of_gauge_eq_one hC.isOpen_compl hxC hg)))).exists
  have hy : straighten n ((s.centre : ℂ) + τ • s.coord x) ∈ page n :=
    ⟨(Model.norm_straighten_add_nine_lt n
      (s.hexSize_smul_lt_one hx hτ0.le hτ)).le, fun k => (hholes k).le⟩
  obtain ⟨j, q', e'⟩ := exists_turned_tri_eq w (⟨_, hy⟩ : page n)
  have hcy : s.coord (⟨_, hy⟩ : page n) = τ • s.coord x := by
    rw [coord, Model.flatten_straighten, add_sub_cancel_left]
  by_cases hj : j ∈ segmentTriangles n s.first s.size
  · exact hmem hy (mem_iUnion₂.2 ⟨j, hj, q', e'⟩)
  · have := (s.gauge_coord_tri w j q').2 hj
    rw [e', hcy, s.isSize_gauge.smul τ hτ0.le, hg] at this
    linarith

/-- The level of a point of the page between the core and the edge of the segment. -/
def level (x : page n) : ℝ :=
  radialLevel s.core s.rect s.gauge (s.coord x)

/-- The level is continuous. -/
theorem continuous_level : Continuous s.level :=
  (continuous_radialLevel s.isSize_rect s.isSize_gauge (fun _ => s.gauge_lt_rect) s.core_mem.1
    s.core_mem.2).comp s.continuous_coord

/-- The level is below one exactly in the region, at most one exactly on its closed triangles. -/
theorem level_lt_one_iff (x : page n) :
    (s.level x < 1 ↔ x ∈ segmentOpen w s.first s.size) ∧
      (s.level x ≤ 1 ↔ s.gauge (s.coord x) ≤ 1) ∧ 0 ≤ s.level x :=
  ⟨(radialLevel_lt_one_iff s.isSize_rect s.isSize_gauge (fun _ => s.gauge_lt_rect) s.core_mem.1
      s.core_mem.2 _).trans (s.mem_segmentOpen_iff w x).symm,
    (radialLevel_le_one_iff s.isSize_rect s.isSize_gauge (fun _ => s.gauge_lt_rect) s.core_mem.1
      s.core_mem.2 _).1,
    radialLevel_nonneg s.isSize_rect s.isSize_gauge (fun _ => s.gauge_lt_rect) s.core_mem.1
      s.core_mem.2 _⟩

/-- The depth of the squeeze about the segment. -/
def depth : C(page n, ℝ) :=
  ⟨fun x => 1 / 4 * max 0 (1 - s.level x),
    continuous_const.mul (continuous_const.max (continuous_const.sub s.continuous_level))⟩

/-- The depth is at most a quarter. -/
theorem depth_mem (x : page n) : 0 ≤ s.depth x ∧ s.depth x ≤ 1 / 4 := by
  have := (s.level_lt_one_iff [] x).2.2
  constructor
  · exact mul_nonneg (by norm_num) (le_max_left _ _)
  · exact mul_le_of_le_one_right (by norm_num) (max_le zero_le_one (by linarith))

/-- **The depth vanishes exactly off the region.** -/
theorem depth_eq_zero_iff (x : page n) :
    s.depth x = 0 ↔ x ∉ segmentOpen w s.first s.size := by
  rw [← (s.level_lt_one_iff w x).1, not_lt]
  show 1 / 4 * max 0 (1 - s.level x) = 0 ↔ _
  rw [mul_eq_zero, or_iff_right (by norm_num : (1 / 4 : ℝ) ≠ 0), max_eq_left_iff, sub_nonpos]

/-- The move does not take a point into the core. -/
theorem rect_radialPush_le_iff {v : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    s.rect (radialPush s.core s.rect s.gauge t v) ≤ s.core ↔ s.rect v ≤ s.core := by
  obtain ⟨h₀, h₁⟩ := s.core_mem
  refine ⟨fun h => not_lt.1 fun hv => ?_, fun h => by rwa [radialPush_of_le h₀ h]⟩
  have hv0 : v ≠ 0 := fun e => by rw [e, s.isSize_rect.map_zero] at hv; linarith
  have e := size_radialPush_sub s.isSize_rect s.isSize_gauge (fun _ => s.gauge_lt_rect) h₀ h₁
    hv.le ht
  have hl : 0 < radialLevel s.core s.rect s.gauge v :=
    (radialLevel_nonneg s.isSize_rect s.isSize_gauge (fun _ => s.gauge_lt_rect) h₀ h₁ v).lt_of_ne'
      fun e => hv.not_ge
        ((radialLevel_eq_zero_iff s.isSize_rect s.isSize_gauge (fun _ => s.gauge_lt_rect)
          h₀ h₁).1 e)
  have hC : 1 < s.rect v / s.gauge v :=
    (one_lt_div (s.isSize_gauge.pos v hv0)).2 (s.gauge_lt_rect hv0)
  nlinarith [mul_pos hl (show 0 < (s.rect v / s.gauge v - s.core) -
    t * (s.rect v / s.gauge v - 1) by nlinarith [ht.2])]

/-- **The move of the closed segment stays on the page.** -/
theorem straighten_push_mem_page {x : page n} (hx : s.gauge (s.coord x) ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    straighten n ((s.centre : ℂ) + radialPush s.core s.rect s.gauge t (s.coord x)) ∈ page n := by
  obtain ⟨h₀, h₁⟩ := s.core_mem
  obtain ⟨hp, hle⟩ := radialFactor_mem s.isSize_rect s.isSize_gauge (fun _ => s.gauge_lt_rect)
    h₀ h₁ (s.coord x) ht
  refine ⟨?_, fun k => not_lt.1 fun hk => ?_⟩
  · rcases hle.lt_or_eq with h | h
    · exact (Model.norm_straighten_add_nine_lt n (s.hexSize_smul_lt_one hx hp.le h)).le
    · rw [radialPush, h, one_smul, s.straighten_coord]
      exact x.2.1
  · have hfix : straighten n (straighten n ((s.centre : ℂ) +
        radialPush s.core s.rect s.gauge t (s.coord x))) = straighten n ((s.centre : ℂ) +
          radialPush s.core s.rect s.gauge t (s.coord x)) :=
      Model.straighten_of_near (c := slots n) isCentres_slots (k := k) (by
        show ‖_ - ((k : ℕ) : ℂ)‖ ≤ _
        linarith)
    rw [Model.straighten_injective n hfix] at hk
    have hk' : ‖((s.centre : ℂ) + radialPush s.core s.rect s.gauge t (s.coord x)) - (k : ℕ)‖ ≤
        1 / 10 := by linarith
    by_cases hks : s.first ≤ (k : ℕ) ∧ (k : ℕ) < s.first + s.size
    · have hr := s.rect_le_core hks.1 hks.2 hk'
      rw [add_sub_cancel_left, s.rect_radialPush_le_iff ht] at hr
      rw [radialPush_of_le h₀ hr] at hk hfix
      have := x.2.2 k
      rw [← s.straighten_coord x, Model.straighten_injective n hfix] at this
      linarith
    · have := s.one_lt_gauge_of_slot k.isLt (by omega) hk'
      rw [add_sub_cancel_left] at this
      linarith [size_radialPush_le s.isSize_rect s.isSize_gauge (fun _ => s.gauge_lt_rect) h₀ h₁
        (s.coord x) ht]

/-- The moved point of the closed segment at a time. -/
def movedPoint (z : {x : page n // s.gauge (s.coord x) ≤ 1} × Icc (0 : ℝ) 1) : page n :=
  ⟨_, s.straighten_push_mem_page z.1.2 z.2.2⟩

/-- The moved point is continuous. -/
theorem continuous_movedPoint : Continuous s.movedPoint :=
  ((Model.continuous_straighten n).comp (continuous_const.add
    ((continuous_radialPush s.isSize_rect s.isSize_gauge (fun _ => s.gauge_lt_rect) s.core_mem.1
      s.core_mem.2).comp ((continuous_subtype_val.comp continuous_snd).prodMk
        (s.continuous_coord.comp (continuous_subtype_val.comp continuous_fst)))))).subtype_mk _

/-- The straight place of the moved point. -/
theorem coord_movedPoint (z : {x : page n // s.gauge (s.coord x) ≤ 1} × Icc (0 : ℝ) 1) :
    s.coord (s.movedPoint z) =
      radialPush s.core s.rect s.gauge (z.2 : ℝ) (s.coord (z.1 : page n)) := by
  show flatten n (straighten n _) - _ = _
  rw [Model.flatten_straighten, add_sub_cancel_left]

/-- **The rectangle is the same in the straight place and on the page.** -/
theorem rect_coord_lt_one_iff (x : page n) :
    s.rect (s.coord x) < 1 ↔ s.rect ((x : ℂ) - s.centre) < 1 := by
  have key : ∀ {v : ℂ}, s.rect v < 1 →
      straighten n ((s.centre : ℂ) + v) = (s.centre : ℂ) + v := fun {_} hv => by
    obtain ⟨hx, hy⟩ := max_lt_iff.1 hv
    have := s.one_le_size
    rw [div_lt_one (by linarith)] at hx
    rw [div_lt_one (by norm_num)] at hy
    exact Model.straighten_of_rect n (s.rectSize_le (by linarith) (by linarith))
  constructor <;> intro h
  · have e := key h
    rw [s.straighten_coord] at e
    rwa [e, add_sub_cancel_left]
  · have e := key h
    rw [add_sub_cancel] at e
    rwa [coord, ← e, Model.flatten_straighten]

end Segment

end FieldTheoryResults.PinchCollar

end
