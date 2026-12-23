import Canon.CobordismLow.DimensionOne.Proofs.Setting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

/-!
# The time along an arc of a bordism

Along a parametrised arc of an open bordism the time is a function on the line which stays in the
box, leaves every compact part of it at both ends, and strictly increases or decreases at each
point over one of the intervals.  This file proves how such a function meets the centres: beyond
the last centre it never returns, after any other crossing it meets a centre again, next to the
previous one or back at the same one.

## Main definitions

* `CobordismLow.DimensionOne.IncreasesAt`, `DecreasesAt`: strict change at a point.
* `CobordismLow.DimensionOne.IsTimeCurve`: the time along an arc.

## Main results

* `IsTimeCurve.lt_of_increasesAt_last`, `IsTimeCurve.exists_hit_after_increasesAt`.
* `IsTimeCurve.next_hit_of_increasesAt`: the next centre met.
* `IsTimeCurve.segment_subset_box_iff`: when a segment stays in the box of some of the intervals.
-/

open Set Filter Topology

namespace CobordismLow.DimensionOne

/-- The function strictly increases at the point. -/
def IncreasesAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, (y < x → f y < f x) ∧ (x < y → f x < f y)

/-- The function strictly decreases at the point. -/
def DecreasesAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, (y < x → f x < f y) ∧ (x < y → f y < f x)

variable {f : ℝ → ℝ} {x : ℝ}

/-- Where a function increases it has smaller values just before and larger just after. -/
theorem IncreasesAt.exists_gap (h : IncreasesAt f x) :
    ∃ ε > 0, (∀ y ∈ Ico (x - ε) x, f y < f x) ∧ ∀ y ∈ Ioc x (x + ε), f x < f y := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ε / 2, half_pos hε, fun y hy => (hb ?_).1 hy.2, fun y hy => (hb ?_).2 hy.1⟩ <;>
    rw [Real.dist_eq, abs_lt] <;> constructor <;> linarith [hy.1, hy.2]

/-- Where a function decreases it has larger values just before and smaller just after. -/
theorem DecreasesAt.exists_gap (h : DecreasesAt f x) :
    ∃ ε > 0, (∀ y ∈ Ico (x - ε) x, f x < f y) ∧ ∀ y ∈ Ioc x (x + ε), f y < f x := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ε / 2, half_pos hε, fun y hy => (hb ?_).1 hy.2, fun y hy => (hb ?_).2 hy.1⟩ <;>
    rw [Real.dist_eq, abs_lt] <;> constructor <;> linarith [hy.1, hy.2]

/-- A function cannot both increase and decrease at a point. -/
theorem IncreasesAt.not_decreasesAt (h : IncreasesAt f x) : ¬ DecreasesAt f x := fun h' => by
  obtain ⟨ε, hε, -, h₁⟩ := h.exists_gap
  obtain ⟨δ, hδ, -, h₂⟩ := h'.exists_gap
  have hm := lt_min hε hδ
  exact lt_asymm (h₁ (x + min ε δ) ⟨by linarith, by linarith [min_le_left ε δ]⟩)
    (h₂ (x + min ε δ) ⟨by linarith, by linarith [min_le_right ε δ]⟩)

/-- A function increases at a point iff the reversed one decreases at the opposite point. -/
theorem increasesAt_comp_neg_iff {f : ℝ → ℝ} {x : ℝ} :
    IncreasesAt (fun y => f (-y)) (-x) ↔ DecreasesAt f x := by
  have key : ∀ {p : ℝ → Prop}, (∀ᶠ y in 𝓝 (-x), p y) ↔ ∀ᶠ y in 𝓝 x, p (-y) := fun {p} => by
    have t : Tendsto (fun y : ℝ => -y) (𝓝 (-x)) (𝓝 x) := by
      simpa using (continuous_neg (G := ℝ)).tendsto (-x)
    refine ⟨fun h => (continuous_neg (G := ℝ)).continuousAt.eventually h, fun h => ?_⟩
    simpa using t.eventually h
  simp only [IncreasesAt, DecreasesAt, key, neg_neg, neg_lt_neg_iff]
  exact eventually_congr (Eventually.of_forall fun y => and_comm)

variable {k : ℕ}

/-- The time along an arc: it lies in the box of the intervals `[lo j, hi j]`, leaves every compact
part of the box at both ends, and changes strictly at each point over one of the intervals. -/
structure IsTimeCurve (lo hi : Fin (k + 1) → ℝ) (f : ℝ → ℝ) : Prop where
  lo_lt_hi : ∀ j, lo j < hi j
  monotone_lo : Monotone lo
  monotone_hi : Monotone hi
  continuous : Continuous f
  mem_box : ∀ x, f x ∈ Ioo (lo 0) (hi (Fin.last k))
  proper : ∀ α β, lo 0 < α → β < hi (Fin.last k) → Bornology.IsBounded (f ⁻¹' Icc α β)
  regular : ∀ x j, f x ∈ Icc (lo j) (hi j) → IncreasesAt f x ∨ DecreasesAt f x

namespace IsTimeCurve

variable {lo hi : Fin (k + 1) → ℝ} (h : IsTimeCurve lo hi f)

include h

/-- The reversed curve. -/
theorem comp_neg : IsTimeCurve lo hi fun y => f (-y) where
  lo_lt_hi := h.lo_lt_hi
  monotone_lo := h.monotone_lo
  monotone_hi := h.monotone_hi
  continuous := h.continuous.comp continuous_neg
  mem_box _ := h.mem_box _
  proper α β hα hβ := by
    obtain ⟨R, hR⟩ := (h.proper α β hα hβ).subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R)).subset fun y hy => ?_
    simpa using hR (show -y ∈ f ⁻¹' Icc α β from hy)
  regular y j hy := by
    rcases h.regular (-y) j hy with hy' | hy'
    · refine Or.inr ?_
      rw [← increasesAt_comp_neg_iff]
      simpa using hy'
    · exact Or.inl (neg_neg y ▸ increasesAt_comp_neg_iff.2 hy')

/-- There is no maximum of the time over an interval in the interior of a segment. -/
theorem not_isMax {a b y : ℝ} (hy : y ∈ Ioo a b) {j : Fin (k + 1)}
    (hj : f y ∈ Icc (lo j) (hi j)) (hmax : ∀ z ∈ Icc a b, f z ≤ f y) : False := by
  rcases h.regular y j hj with hi | hd
  · obtain ⟨ε, hε, -, hgt⟩ := hi.exists_gap
    have hm := lt_min hε (sub_pos.2 hy.2)
    exact (hgt (y + min ε (b - y)) ⟨by linarith, by linarith [min_le_left ε (b - y)]⟩).not_ge
      (hmax _ ⟨by linarith [hy.1], by linarith [min_le_right ε (b - y)]⟩)
  · obtain ⟨ε, hε, hlt, -⟩ := hd.exists_gap
    have hm := lt_min hε (sub_pos.2 hy.1)
    exact (hlt (y - min ε (y - a)) ⟨by linarith [min_le_left ε (y - a)], by linarith⟩).not_ge
      (hmax _ ⟨by linarith [min_le_right ε (y - a)], by linarith [hy.2]⟩)

/-- There is no minimum of the time over an interval in the interior of a segment. -/
theorem not_isMin {a b y : ℝ} (hy : y ∈ Ioo a b) {j : Fin (k + 1)}
    (hj : f y ∈ Icc (lo j) (hi j)) (hmin : ∀ z ∈ Icc a b, f y ≤ f z) : False := by
  rcases h.regular y j hj with hi | hd
  · obtain ⟨ε, hε, hlt, -⟩ := hi.exists_gap
    have hm := lt_min hε (sub_pos.2 hy.1)
    exact (hlt (y - min ε (y - a)) ⟨by linarith [min_le_left ε (y - a)], by linarith⟩).not_ge
      (hmin _ ⟨by linarith [min_le_right ε (y - a)], by linarith [hy.2]⟩)
  · obtain ⟨ε, hε, -, hgt⟩ := hd.exists_gap
    have hm := lt_min hε (sub_pos.2 hy.2)
    exact (hgt (y + min ε (b - y)) ⟨by linarith, by linarith [min_le_left ε (b - y)]⟩).not_ge
      (hmin _ ⟨by linarith [hy.1], by linarith [min_le_right ε (b - y)]⟩)

/-- After increasing through a level of the last interval the time stays above that level. -/
theorem lt_of_increasesAt_last {c : ℝ} (hc : c ∈ Icc (lo (Fin.last k)) (hi (Fin.last k)))
    (hx : f x = c) (hinc : IncreasesAt f x) {y : ℝ} (hy : x < y) : c < f y := by
  by_contra hle
  obtain ⟨ε, hε, -, hgt⟩ := hinc.exists_gap
  obtain ⟨z, hz, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hy.le) h.continuous.continuousOn
  have hm := lt_min hε (sub_pos.2 hy)
  have hw : c < f (x + min ε (y - x)) :=
    hx ▸ hgt _ ⟨by linarith, by linarith [min_le_left ε (y - x)]⟩
  have hcz : c < f z := hw.trans_le (hmax ⟨by linarith, by linarith [min_le_right ε (y - x)]⟩)
  have hzne : x < z ∧ z < y :=
    ⟨lt_of_le_of_ne hz.1 fun e => hcz.ne' (e ▸ hx), lt_of_le_of_ne hz.2 fun e =>
      hle (e ▸ hcz)⟩
  exact h.not_isMax hzne (j := Fin.last k) ⟨hc.1.trans hcz.le, (h.mem_box z).2.le⟩
    fun w hw => hmax hw

/-- After decreasing through a level of the first interval the time stays below that level. -/
theorem lt_of_decreasesAt_zero {c : ℝ} (hc : c ∈ Icc (lo 0) (hi 0)) (hx : f x = c)
    (hdec : DecreasesAt f x) {y : ℝ} (hy : x < y) : f y < c := by
  by_contra hge
  obtain ⟨ε, hε, -, hlt⟩ := hdec.exists_gap
  obtain ⟨z, hz, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hy.le) h.continuous.continuousOn
  have hm := lt_min hε (sub_pos.2 hy)
  have hw : f (x + min ε (y - x)) < c :=
    hx ▸ hlt _ ⟨by linarith, by linarith [min_le_left ε (y - x)]⟩
  have hcz : f z < c := (hmin ⟨by linarith, by linarith [min_le_right ε (y - x)]⟩).trans_lt hw
  have hzne : x < z ∧ z < y :=
    ⟨lt_of_le_of_ne hz.1 fun e => hcz.ne (e ▸ hx), lt_of_le_of_ne hz.2 fun e =>
      hge (e ▸ hcz)⟩
  exact h.not_isMin hzne (j := 0) ⟨(h.mem_box z).1.le, hcz.le.trans hc.2⟩ fun w hw => hmin hw

/-- The time eventually leaves every compact part of the box. -/
theorem exists_gt_notMem {α β : ℝ} (hα : lo 0 < α) (hβ : β < hi (Fin.last k)) (x : ℝ) :
    ∃ y, x < y ∧ (f y < α ∨ β < f y) := by
  obtain ⟨R, hR⟩ := (h.proper α β hα hβ).subset_closedBall 0
  refine ⟨max x R + 1, by linarith [le_max_left x R], ?_⟩
  by_contra hc
  simp only [not_or, not_lt] at hc
  have := hR (show max x R + 1 ∈ f ⁻¹' Icc α β from hc)
  rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_le] at this
  linarith [le_max_right x R, this.2]

/-- After increasing through a level the time meets that level again or any higher one. -/
theorem exists_hit_after_increasesAt {c d : ℝ} (hc : lo 0 < c) (hcd : c < d)
    (hd : d < hi (Fin.last k)) (hx : f x = c) (hinc : IncreasesAt f x) :
    ∃ y, x < y ∧ (f y = c ∨ f y = d) := by
  obtain ⟨ε, hε, -, hgt⟩ := hinc.exists_gap
  have hz : c < f (x + ε) := hx ▸ hgt _ ⟨by linarith, le_rfl⟩
  obtain ⟨y, hy, hy'⟩ := h.exists_gt_notMem hc hd (x + ε)
  rcases hy' with hy' | hy'
  · obtain ⟨z, hz', hzc⟩ := intermediate_value_Icc' hy.le h.continuous.continuousOn
      (show c ∈ Icc (f y) (f (x + ε)) from ⟨hy'.le, hz.le⟩)
    exact ⟨z, by linarith [hz'.1], Or.inl hzc⟩
  · obtain ⟨z, hz', hzd⟩ := intermediate_value_Icc (show x ≤ y by linarith)
      h.continuous.continuousOn (show d ∈ Icc (f x) (f y) from ⟨hx ▸ hcd.le, hy'.le⟩)
    exact ⟨z, lt_of_le_of_ne hz'.1 fun e => hcd.ne (hx ▸ e ▸ hzd), Or.inr hzd⟩

/-- After decreasing through a level the time meets that level again or any lower one. -/
theorem exists_hit_after_decreasesAt {c d : ℝ} (hd : lo 0 < d) (hdc : d < c)
    (hc : c < hi (Fin.last k)) (hx : f x = c) (hdec : DecreasesAt f x) :
    ∃ y, x < y ∧ (f y = c ∨ f y = d) := by
  obtain ⟨ε, hε, -, hlt⟩ := hdec.exists_gap
  have hz : f (x + ε) < c := hx ▸ hlt _ ⟨by linarith, le_rfl⟩
  obtain ⟨y, hy, hy'⟩ := h.exists_gt_notMem hd hc (x + ε)
  rcases hy' with hy' | hy'
  · obtain ⟨z, hz', hzd⟩ := intermediate_value_Icc' (show x ≤ y by linarith)
      h.continuous.continuousOn (show d ∈ Icc (f y) (f x) from ⟨hy'.le, hx ▸ hdc.le⟩)
    exact ⟨z, lt_of_le_of_ne hz'.1 fun e => hdc.ne (hx ▸ e ▸ hzd).symm, Or.inr hzd⟩
  · obtain ⟨z, hz', hzc⟩ := intermediate_value_Icc hy.le h.continuous.continuousOn
      (show c ∈ Icc (f (x + ε)) (f y) from ⟨hz.le, hy'.le⟩)
    exact ⟨z, by linarith [hz'.1], Or.inl hzc⟩

/-- Between an increase through a level and a point where it is not above that level the time
takes the level again. -/
theorem exists_eq_of_increasesAt {c y : ℝ} (hx : f x = c) (hinc : IncreasesAt f x) (hxy : x < y)
    (hy : f y ≤ c) : ∃ z ∈ Ioc x y, f z = c := by
  obtain ⟨ε, hε, -, hgt⟩ := hinc.exists_gap
  have hm := lt_min hε (sub_pos.2 hxy)
  have hu : c < f (x + min ε (y - x)) :=
    hx ▸ hgt _ ⟨by linarith, by linarith [min_le_left ε (y - x)]⟩
  obtain ⟨z, hz, hzc⟩ := intermediate_value_Icc'
    (show x + min ε (y - x) ≤ y by linarith [min_le_right ε (y - x)]) h.continuous.continuousOn
    ⟨hy, hu.le⟩
  exact ⟨z, ⟨by linarith [hz.1], hz.2⟩, hzc⟩

/-- Between an increase through a level and the next of finitely many levels met the time lies
strictly above the first; the next is either the first again, met downwards, or the least greater
level, met upwards if the time changes strictly there. -/
theorem next_hit_of_increasesAt {L : Set ℝ} {c r : ℝ} (hcL : c ∈ L) (hx : f x = c)
    (hinc : IncreasesAt f x) (hxr : x < r) (hrL : f r ∈ L) (hno : ∀ z ∈ Ioo x r, f z ∉ L)
    (hreg : IncreasesAt f r ∨ DecreasesAt f r) :
    (∀ z ∈ Ioo x r, c < f z) ∧ ((f r = c ∧ DecreasesAt f r) ∨
      (c < f r ∧ IncreasesAt f r ∧ ∀ d ∈ L, c < d → f r ≤ d)) := by
  have hpos : ∀ z ∈ Ioo x r, c < f z := fun z hz => by
    by_contra hle
    obtain ⟨w, hw, hwc⟩ := h.exists_eq_of_increasesAt hx hinc hz.1 (not_lt.1 hle)
    exact hno w ⟨hw.1, hw.2.trans_lt hz.2⟩ (hwc ▸ hcL)
  have hcr : c ≤ f r := by
    by_contra hlt
    obtain ⟨w, hw, hwc⟩ := h.exists_eq_of_increasesAt hx hinc hxr (le_of_not_ge hlt)
    rcases hw.2.lt_or_eq with hwr | rfl
    · exact hno w ⟨hw.1, hwr⟩ (hwc ▸ hcL)
    · exact hlt hwc.ge
  refine ⟨hpos, ?_⟩
  rcases hcr.eq_or_lt with he | hlt
  · refine Or.inl ⟨he.symm, hreg.resolve_left fun hr => ?_⟩
    obtain ⟨ε, hε, hl, -⟩ := hr.exists_gap
    have hm := lt_min hε (sub_pos.2 hxr)
    have hm' : min ε (r - x) / 2 < r - x := by linarith [min_le_right ε (r - x)]
    have := hl (r - min ε (r - x) / 2) ⟨by linarith [min_le_left ε (r - x)], by linarith⟩
    have := hpos (r - min ε (r - x) / 2) ⟨by linarith, by linarith⟩
    linarith
  · have hbelow : ∀ z ∈ Ioo x r, f z < f r := fun z hz => by
      by_contra hge
      obtain ⟨w, hw, hwc⟩ := intermediate_value_Icc hz.1.le h.continuous.continuousOn
        (show f r ∈ Icc (f x) (f z) from ⟨hx ▸ hcr, not_lt.1 hge⟩)
      have hxw : x < w := lt_of_le_of_ne hw.1 fun e => hlt.ne (hx ▸ e ▸ hwc)
      exact hno w ⟨hxw, hw.2.trans_lt hz.2⟩ (hwc ▸ hrL)
    refine Or.inr ⟨hlt, hreg.resolve_right fun hr => ?_, fun d hd hcd => ?_⟩
    · obtain ⟨ε, hε, hl, -⟩ := hr.exists_gap
      have hm := lt_min hε (sub_pos.2 hxr)
      have := hl (r - min ε (r - x) / 2) ⟨by linarith [min_le_left ε (r - x)], by linarith⟩
      have := hbelow (r - min ε (r - x) / 2) ⟨by linarith [min_le_right ε (r - x)], by linarith⟩
      linarith
    · by_contra hlt'
      obtain ⟨w, hw, hwd⟩ := intermediate_value_Ioo hxr.le h.continuous.continuousOn
        (show d ∈ Ioo (f x) (f r) from ⟨hx ▸ hcd, not_le.1 hlt'⟩)
      exact hno w hw (hwd ▸ hd)

/-- A segment from and to times between the centres `C₀` and `C₁` of two intervals stays inside
the box spanned by these intervals exactly when, before its end, it nowhere decreases through
`C₀` and nowhere increases through `C₁`. -/
theorem segment_subset_box_iff {i j : Fin (k + 1)} {C₀ C₁ y : ℝ}
    (hC₀ : C₀ ∈ Ioo (lo i) (hi i)) (hC₁ : C₁ ∈ Ioo (lo j) (hi j))
    (hfx : f x ∈ Icc C₀ C₁) (hfy : f y ∈ Icc C₀ C₁) :
    (∀ z ∈ Icc x y, f z ∈ Ioo (lo i) (hi j)) ↔
      ∀ z ∈ Ico x y, ¬ (f z = C₀ ∧ DecreasesAt f z) ∧ ¬ (f z = C₁ ∧ IncreasesAt f z) := by
  constructor
  · intro hbox z hz
    refine ⟨fun ⟨hzc, hdec⟩ => ?_, fun ⟨hzc, hinc⟩ => ?_⟩
    · obtain ⟨ε, hε, -, hlt⟩ := hdec.exists_gap
      obtain ⟨w, hw, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hz.2.le)
        h.continuous.continuousOn
      have hm := lt_min hε (sub_pos.2 hz.2)
      have hwlt : f w < C₀ := (hmin
        ⟨by linarith, by linarith [min_le_right ε (y - z)]⟩).trans_lt
          (hzc ▸ hlt (z + min ε (y - z)) ⟨by linarith, by linarith [min_le_left ε (y - z)]⟩)
      have hwne : z < w ∧ w < y :=
        ⟨lt_of_le_of_ne hw.1 fun e => hwlt.ne (e ▸ hzc),
          lt_of_le_of_ne hw.2 fun e => (e ▸ hwlt).not_ge hfy.1⟩
      exact h.not_isMin hwne (j := i)
        ⟨(hbox w ⟨hz.1.trans hw.1, hw.2⟩).1.le, hwlt.le.trans hC₀.2.le⟩ fun u hu => hmin hu
    · obtain ⟨ε, hε, -, hgt⟩ := hinc.exists_gap
      obtain ⟨w, hw, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hz.2.le)
        h.continuous.continuousOn
      have hm := lt_min hε (sub_pos.2 hz.2)
      have hwgt : C₁ < f w := (hzc ▸
        hgt (z + min ε (y - z)) ⟨by linarith, by linarith [min_le_left ε (y - z)]⟩).trans_le
          (hmax ⟨by linarith, by linarith [min_le_right ε (y - z)]⟩)
      have hwne : z < w ∧ w < y :=
        ⟨lt_of_le_of_ne hw.1 fun e => hwgt.ne' (e ▸ hzc),
          lt_of_le_of_ne hw.2 fun e => (e ▸ hwgt).not_ge hfy.2⟩
      exact h.not_isMax hwne (j := j)
        ⟨hC₁.1.le.trans hwgt.le, (hbox w ⟨hz.1.trans hw.1, hw.2⟩).2.le⟩ fun u hu => hmax hu
  · intro hno z hz
    -- the last visit of a level before the first point outside changes the time outwards
    have last : ∀ (C : ℝ), C ∈ Icc (min (f x) (f z)) (max (f x) (f z)) → C ≠ f z →
        ∃ w ∈ Ico x z, f w = C ∧ ∀ u ∈ Ioc w z, f u ≠ C := fun C hC' hne => by
      have hcl : IsCompact (Icc x z ∩ f ⁻¹' {C}) :=
        isCompact_Icc.inter_right (isClosed_singleton.preimage h.continuous)
      obtain ⟨w, hw, hwe⟩ := intermediate_value_uIcc h.continuous.continuousOn
        (show C ∈ uIcc (f x) (f z) from hC')
      rw [uIcc_of_le hz.1] at hw
      obtain ⟨v, ⟨hv, hvC⟩, hmax⟩ := hcl.exists_isGreatest ⟨w, hw, hwe⟩
      refine ⟨v, ⟨hv.1, lt_of_le_of_ne hv.2 fun e => hne (by rw [← e]; exact hvC.symm)⟩, hvC,
        fun u hu hfu => hu.1.not_ge (hmax ⟨⟨hv.1.trans hu.1.le, hu.2⟩, hfu⟩)⟩
    refine ⟨?_, ?_⟩
    · by_contra hle
      have hle' : f z ≤ lo i := not_lt.1 hle
      obtain ⟨w, hw, hwC, hlast⟩ := last C₀
        ⟨(min_le_right _ _).trans (hle'.trans hC₀.1.le), hfx.1.trans (le_max_left _ _)⟩
        (hle'.trans_lt hC₀.1).ne'
      refine (hno w ⟨hw.1, hw.2.trans_le hz.2⟩).1 ⟨hwC, ?_⟩
      refine (h.regular w i ⟨hwC ▸ hC₀.1.le, hwC ▸ hC₀.2.le⟩).resolve_left fun hinc => ?_
      obtain ⟨u, hu, huC⟩ := h.exists_eq_of_increasesAt hwC hinc hw.2
        (hle'.trans hC₀.1.le)
      exact hlast u hu huC
    · by_contra hge
      have hge' : hi j ≤ f z := not_lt.1 hge
      obtain ⟨w, hw, hwC, hlast⟩ := last C₁
        ⟨(min_le_left _ _).trans hfx.2, (hC₁.2.le.trans hge').trans (le_max_right _ _)⟩
        (hC₁.2.trans_le hge').ne
      refine (hno w ⟨hw.1, hw.2.trans_le hz.2⟩).2 ⟨hwC, ?_⟩
      refine (h.regular w j ⟨hwC ▸ hC₁.1.le, hwC ▸ hC₁.2.le⟩).resolve_right fun hdec => ?_
      obtain ⟨ε, hε, -, hlt⟩ := hdec.exists_gap
      have hm := lt_min hε (sub_pos.2 hw.2)
      have hu : f (w + min ε (z - w)) < C₁ :=
        hwC ▸ hlt _ ⟨by linarith, by linarith [min_le_left ε (z - w)]⟩
      obtain ⟨u, hu', huC⟩ := intermediate_value_Icc
        (show w + min ε (z - w) ≤ z by linarith [min_le_right ε (z - w)])
        h.continuous.continuousOn
        (show C₁ ∈ Icc (f (w + min ε (z - w))) (f z) from ⟨hu.le, hC₁.2.le.trans hge'⟩)
      exact hlast u ⟨by linarith [hu'.1], hu'.2⟩ huC

omit h in
/-- The negated function increases where the function decreases. -/
theorem increasesAt_neg_iff {g : ℝ → ℝ} {x : ℝ} :
    IncreasesAt (fun y => -g y) x ↔ DecreasesAt g x := by
  simp [IncreasesAt, DecreasesAt]

omit h in
/-- The negated function decreases where the function increases. -/
theorem decreasesAt_neg_iff {g : ℝ → ℝ} {x : ℝ} :
    DecreasesAt (fun y => -g y) x ↔ IncreasesAt g x := by
  simp [IncreasesAt, DecreasesAt]

/-- The negated curve, over the negated intervals in the opposite order. -/
theorem neg : IsTimeCurve (fun j => -hi j.rev) (fun j => -lo j.rev) fun y => -f y where
  lo_lt_hi j := neg_lt_neg (h.lo_lt_hi _)
  monotone_lo i j hij := neg_le_neg (h.monotone_hi (Fin.rev_le_rev.2 hij))
  monotone_hi i j hij := neg_le_neg (h.monotone_lo (Fin.rev_le_rev.2 hij))
  continuous := h.continuous.neg
  mem_box y := by
    simp only [Fin.rev_zero, Fin.rev_last]
    exact ⟨neg_lt_neg (h.mem_box y).2, neg_lt_neg (h.mem_box y).1⟩
  proper α β hα hβ := by
    simp only [Fin.rev_zero, Fin.rev_last] at hα hβ
    refine (h.proper (-β) (-α) (lt_neg.1 hβ) (neg_lt.1 hα)).subset fun y hy => ?_
    exact ⟨neg_le.1 hy.2, le_neg.1 hy.1⟩
  regular y j hy := by
    rw [increasesAt_neg_iff, decreasesAt_neg_iff]
    exact (h.regular y j.rev ⟨by simpa using hy.2, by simpa using hy.1⟩).symm

/-- Between a decrease through a level and the next of finitely many levels met the time lies
strictly below the first; the next is either the first again, met upwards, or the greatest lower
level, met downwards if the time changes strictly there. -/
theorem next_hit_of_decreasesAt {L : Set ℝ} {c r : ℝ} (hcL : c ∈ L) (hx : f x = c)
    (hdec : DecreasesAt f x) (hxr : x < r) (hrL : f r ∈ L) (hno : ∀ z ∈ Ioo x r, f z ∉ L)
    (hreg : IncreasesAt f r ∨ DecreasesAt f r) :
    (∀ z ∈ Ioo x r, f z < c) ∧ ((f r = c ∧ IncreasesAt f r) ∨
      (f r < c ∧ DecreasesAt f r ∧ ∀ d ∈ L, d < c → d ≤ f r)) := by
  obtain ⟨h₁, h₂⟩ := h.neg.next_hit_of_increasesAt (L := Neg.neg ⁻¹' L) (c := -c) (r := r)
    (by simpa using hcL) (congrArg Neg.neg hx) (increasesAt_neg_iff.2 hdec) hxr
    (by simpa using hrL) (fun z hz => by simpa using hno z hz)
    (by rw [increasesAt_neg_iff, decreasesAt_neg_iff]; exact hreg.symm)
  refine ⟨fun z hz => neg_lt_neg_iff.1 (h₁ z hz), ?_⟩
  rw [increasesAt_neg_iff, decreasesAt_neg_iff, neg_inj, neg_lt_neg_iff] at h₂
  exact h₂.imp_right fun ⟨h₃, h₄, h₅⟩ =>
    ⟨h₃, h₄, fun d hd hdc => neg_le_neg_iff.1 (h₅ (-d) (by simpa using hd) (neg_lt_neg hdc))⟩

end IsTimeCurve

end CobordismLow.DimensionOne
