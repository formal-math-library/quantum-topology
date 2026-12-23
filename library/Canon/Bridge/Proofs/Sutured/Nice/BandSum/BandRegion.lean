/-
The plane model of the region through the band of a slide.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Hole
import Mathlib.Analysis.Complex.Basic

/-!
# The plane model of the region through a band

In the domain of a site the band, the strip over the edge at its end and a half bridge below form
an open plane set whose complement is connected.  A continuous injective map of the plane pushes
it into the half bridge and fixes what lies below.

## Main definitions and results

* `Sutured.Nice.bandRegion`, `Sutured.Nice.bandPush`.
* `Sutured.Nice.bandPush_mem`, `Sutured.Nice.bandPush_eq_self`.
-/

noncomputable section

open Set Filter Function Topology
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Slide

namespace Sutured.Nice

variable {w a b : ℝ}

/-- The band, the strip over the interval from `a` to `b` and a half bridge below. -/
def bandRegion (w a b : ℝ) : Set (ℝ × ℝ) :=
  (Ioo a b ×ˢ Ioo 0 3 ∪ Ioo (-w) w ×ˢ Ioo (-(1 / 2)) 3) \ closedHole w

/-- The interval about zero ends off the bridges, within one period. -/
structure IsBandWindow (w a b : ℝ) : Prop where
  width_pos : 0 < w
  width_le : w ≤ 1 / 8
  left_le : a ≤ -w
  le_right : w ≤ b
  le_left : -1 + w ≤ a
  right_le : b ≤ 1 - w
  right_le_add : b ≤ a + 1

variable (h : IsBandWindow w a b)
include h

theorem IsBandWindow.fst_mem {q : ℝ × ℝ} (hq : q ∈ bandRegion w a b) : q.1 ∈ Ioo a b := by
  rcases hq.1 with ⟨hx, -⟩ | ⟨⟨h1, h2⟩, -⟩
  exacts [hx, ⟨h.left_le.trans_lt h1, h2.trans_le h.le_right⟩]

omit h in
theorem snd_mem_bandRegion {q : ℝ × ℝ} (hq : q ∈ bandRegion w a b) :
    q.2 ∈ Ioo (-(1 / 2) : ℝ) 3 := by
  rcases hq.1 with ⟨-, h1, h2⟩ | ⟨-, hy⟩
  exacts [⟨by linarith, h2⟩, hy]

/-- In the window the only integer near the band is zero. -/
theorem IsBandWindow.le_abs_sub {x : ℝ} (hx : x ∈ Ioo a b) {n : ℤ} (hn : n ≠ 0) :
    w ≤ |x - n| := by
  rcases lt_or_gt_of_ne hn with hn | hn
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    exact le_trans (by linarith [hx.1, h.le_left]) (le_abs_self _)
  · have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact le_trans (by linarith [hx.2, h.right_le]) (neg_le_abs _)

theorem isOpen_bandRegion : IsOpen (bandRegion w a b) :=
  ((isOpen_Ioo.prod isOpen_Ioo).union (isOpen_Ioo.prod isOpen_Ioo)).sdiff
    (isClosed_closedHole h.width_pos h.width_le)

/-- Outside the middle of the bridge the band region is below the first line or near the second. -/
theorem IsBandWindow.low_or_high {q : ℝ × ℝ} (hq : q ∈ bandRegion w a b)
    (hx : w / 2 ≤ |q.1|) : q.2 < 0 ∨ 5 / 2 < q.2 := by
  have hr := h.width_pos
  obtain ⟨hh, hl⟩ := loopHigh_eq_of_forall hr h.width_le fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using hx
    · linarith [h.le_abs_sub (h.fst_mem hq) hn]
  by_contra! hy
  refine hq.2 ⟨?_, by rw [hl]; exact hy.1, by rw [hh]; exact hy.2⟩
  obtain ⟨h1, h2⟩ := h.fst_mem hq
  have := h.le_left
  have := h.right_le
  rcases le_or_gt 0 q.1 with hp | hn
  · rw [abs_of_nonneg hp] at hx
    rw [Int.fract_eq_self.2 ⟨hp, by linarith⟩]
    constructor <;> linarith
  · rw [abs_of_neg hn] at hx
    rw [show Int.fract q.1 = q.1 + 1 from Int.fract_eq_iff.2 ⟨by linarith, by linarith, -1, by simp⟩]
    constructor <;> linarith

omit h in
/-- Above the first line the band region is in the pants. -/
theorem mem_pantsInterior_of_bandRegion {q : ℝ × ℝ} (hq : q ∈ bandRegion w a b) (hy : 0 < q.2) :
    q ∈ pantsInterior w 0 :=
  ⟨⟨hy, (snd_mem_bandRegion hq).2⟩, hq.2⟩

theorem bandRegion_subset_bridgeDomain : bandRegion w a b ⊆ bridgeDomain w := fun q hq => by
  rcases lt_or_ge 0 q.2 with hy | hy
  · exact pantsInterior_subset h.width_pos h.width_le 0 (mem_pantsInterior_of_bandRegion hq hy)
  · exact Or.inl (show q.2 < 1 by linarith)

theorem isBounded_bandRegion : Bornology.IsBounded (bandRegion w a b) :=
  ((Metric.isBounded_Ioo a b).prod (Metric.isBounded_Ioo (-(1 / 2) : ℝ) 3)).subset fun _ hq =>
    ⟨h.fst_mem hq, snd_mem_bandRegion hq⟩

theorem isConnected_bandRegion : IsConnected (bandRegion w a b) := by
  have hr := h.width_pos
  have hhole : ∀ y : ℝ, ((0, y) : ℝ × ℝ) ∉ closedHole w := fun y hc => by
    have h1 : w / 4 ≤ Int.fract (0 : ℝ) := hc.1.1
    rw [Int.fract_zero] at h1
    linarith
  have hpost : {(0 : ℝ)} ×ˢ Ioo (-(1 / 2) : ℝ) 3 ⊆ bandRegion w a b := by
    rintro ⟨x, y⟩ ⟨hx : x = 0, hy⟩
    exact ⟨Or.inr ⟨⟨by show -w < x; linarith, by show x < w; linarith⟩, hy⟩, hx ▸ hhole y⟩
  refine ⟨⟨_, hpost (mk_mem_prod rfl (show (0 : ℝ) ∈ Ioo (-(1 / 2) : ℝ) 3 by norm_num))⟩, ?_⟩
  refine isPreconnected_of_forall ((0 : ℝ), (0 : ℝ)) fun q hq => ?_
  obtain ⟨hxa, hxb⟩ := h.fst_mem hq
  obtain ⟨hy0, hy3⟩ := snd_mem_bandRegion hq
  have hzero : ((0 : ℝ), (0 : ℝ)) ∈ ({(0 : ℝ)} : Set ℝ) ×ˢ Ioo (-(1 / 2) : ℝ) 3 :=
    mk_mem_prod rfl (by norm_num)
  -- a vertical segment to a free height, the horizontal one to the middle of the bridge
  obtain ⟨c, hc, hseg, hrow⟩ : ∃ c ∈ Ioo (-(1 / 2) : ℝ) 3,
      (∀ z ∈ uIcc q.2 c, (q.1, z) ∈ bandRegion w a b) ∧
        ∀ x ∈ uIcc q.1 0, (x, c) ∈ bandRegion w a b := by
    by_cases hlow : q.2 < loopLow w q.1 ∧ |q.1| < w
    · refine ⟨-(1 / 4), by norm_num, fun z hz => ⟨Or.inr ⟨abs_lt.1 hlow.2, ?_⟩, fun hc => ?_⟩,
        fun x hx => ⟨Or.inr ⟨?_, by norm_num⟩, fun hc => ?_⟩⟩
      · rcases le_total q.2 (-(1 / 4)) with hle | hle
        · rw [uIcc_of_le hle] at hz
          exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
        · rw [uIcc_of_ge hle] at hz
          exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      · have h1 : loopLow w q.1 ≤ z := hc.2.1
        have := (loopLow_mem_Icc hr q.1).1
        rcases le_total q.2 (-(1 / 4)) with hle | hle
        · rw [uIcc_of_le hle] at hz; linarith [hz.2]
        · rw [uIcc_of_ge hle] at hz; linarith [hz.2, hlow.1]
      · obtain ⟨h1, h2⟩ := abs_lt.1 hlow.2
        rcases le_total q.1 0 with hle | hle
        · rw [uIcc_of_le hle] at hx
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        · rw [uIcc_of_ge hle] at hx
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · linarith [show loopLow w x ≤ -(1 / 4) from hc.2.1, (loopLow_mem_Icc hr x).1]
    have hcase : q.2 ≤ 0 → False := fun hy => by
      rcases hq.1 with ⟨-, hy', -⟩ | ⟨hx, -⟩
      · linarith
      · refine hlow ⟨lt_of_le_of_ne (hy.trans (loopLow_mem_Icc hr q.1).1) fun he => ?_,
          abs_lt.2 hx⟩
        refine hq.2 ⟨?_, he.ge, ?_⟩
        · rcases le_or_gt (w / 2) |q.1| with hw2 | hw2
          · rcases h.low_or_high hq hw2 with hl | hl <;>
              linarith [(loopLow_mem_Icc hr q.1).1]
          · by_contra hf
            have := loopLow_lt_loopHigh_iff hr h.width_le (x := q.1)
            have he' : loopLow w q.1 = loopHigh w q.1 := le_antisymm
              (by linarith [(loopLow_mem_Icc hr q.1).2, (loopHigh_mem_Icc hr q.1).1])
              (not_lt.1 (mt this.1 fun hI => hf (Ioo_subset_Icc_self hI)))
            linarith [(loopHigh_mem_Icc hr q.1).1]
        · linarith [(loopHigh_mem_Icc hr q.1).1]
    have hpos : 0 < q.2 := not_le.1 hcase
    have hbox : ∀ x ∈ uIcc q.1 0, ∀ z ∈ Ioo (0 : ℝ) 3,
        ((x, z) : ℝ × ℝ) ∈ Ioo a b ×ˢ Ioo (0 : ℝ) 3 := fun x hx z hz => by
      refine ⟨?_, hz⟩
      rcases le_total q.1 0 with hle | hle
      · rw [uIcc_of_le hle] at hx
        exact ⟨by linarith [hx.1], by linarith [hx.2, h.le_right]⟩
      · rw [uIcc_of_ge hle] at hx
        exact ⟨by linarith [hx.1, h.left_le], by linarith [hx.2]⟩
    by_cases hmid : Int.fract q.1 ∈ Icc (w / 4) (1 - w / 4) ∧ q.2 ≤ loopHigh w q.1
    · exfalso
      have hl : q.2 < loopLow w q.1 := by
        by_contra hl
        exact hq.2 ⟨hmid.1, not_lt.1 hl, hmid.2⟩
      refine hlow ⟨hl, not_le.1 fun hx => ?_⟩
      rcases h.low_or_high hq (by linarith) with hl' | hl'
      · linarith
      · linarith [(loopLow_mem_Icc hr q.1).2]
    obtain ⟨c, hc1, hc2, hc3⟩ : ∃ c, max q.2 (5 / 2) < c ∧ c < 3 ∧ 0 < c := by
      obtain ⟨c, h1, h2⟩ := exists_between (show max q.2 (5 / 2) < 3 from max_lt hy3 (by norm_num))
      exact ⟨c, h1, h2, by linarith [le_max_right q.2 (5 / 2 : ℝ)]⟩
    refine ⟨c, ⟨by linarith, hc2⟩, fun z hz => ⟨Or.inl (hbox q.1 left_mem_uIcc z ?_), fun hc => ?_⟩,
      fun x hx => ⟨Or.inl (hbox x hx c ⟨hc3, hc2⟩), fun hc => ?_⟩⟩
    · rw [uIcc_of_le ((le_max_left _ _).trans hc1.le)] at hz
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · rw [uIcc_of_le ((le_max_left _ _).trans hc1.le)] at hz
      exact hmid ⟨hc.1, hz.1.trans hc.2.2⟩
    · linarith [show c ≤ loopHigh w x from hc.2.2, (loopHigh_mem_Icc hr x).2,
        le_max_right q.2 (5 / 2 : ℝ)]
  refine ⟨{(0 : ℝ)} ×ˢ Ioo (-(1 / 2) : ℝ) 3 ∪ (fun x => (x, c)) '' uIcc q.1 0 ∪
    (fun z => (q.1, z)) '' uIcc q.2 c, union_subset (union_subset hpost ?_) ?_,
    Or.inl (Or.inl hzero), Or.inr ⟨q.2, left_mem_uIcc, rfl⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hrow x hx
  · rintro _ ⟨z, hz, rfl⟩
    exact hseg z hz
  · have h1 : IsPreconnected ((fun x => (x, c)) '' uIcc q.1 0) :=
      isPreconnected_uIcc.image _ (continuous_id.prodMk continuous_const).continuousOn
    have h2 : IsPreconnected ((fun z => (q.1, z)) '' uIcc q.2 c) :=
      isPreconnected_uIcc.image _ (continuous_const.prodMk continuous_id).continuousOn
    have h0 : IsPreconnected ({(0 : ℝ)} ×ˢ Ioo (-(1 / 2) : ℝ) 3) :=
      isPreconnected_singleton.prod isPreconnected_Ioo
    have m0 : ((0 : ℝ), c) ∈ (fun x => (x, c)) '' uIcc q.1 0 := ⟨0, right_mem_uIcc, rfl⟩
    have m1 : (q.1, c) ∈ (fun z => (q.1, z)) '' uIcc q.2 c := ⟨c, right_mem_uIcc, rfl⟩
    exact (h0.union ((0 : ℝ), c) (mk_mem_prod (mem_singleton _) hc) m0 h1).union (q.1, c)
      (Or.inr ⟨q.1, left_mem_uIcc, rfl⟩) m1 h2

theorem isPreconnected_compl_bandRegion : IsPreconnected (bandRegion w a b)ᶜ := by
  have hr := h.width_pos
  set W : Set (ℝ × ℝ) := Iic a ×ˢ univ ∪ univ ×ˢ Ici 3 ∪ Ici b ×ˢ univ ∪ univ ×ˢ Iic (-(1 / 2))
    with hW
  have hout : W ⊆ (bandRegion w a b)ᶜ := by
    intro q hq hqB
    obtain ⟨h1, h2⟩ := h.fst_mem hqB
    obtain ⟨h3, h4⟩ := snd_mem_bandRegion hqB
    rcases hq with ((h' | h') | h') | h'
    · exact h1.not_ge h'.1
    · exact h4.not_ge h'.2
    · exact h2.not_ge h'.1
    · exact h3.not_ge h'.2
  have hWc : IsPreconnected W := by
    have hA : IsPreconnected (Iic a ×ˢ (univ : Set ℝ)) :=
      isPreconnected_Iic.prod isPreconnected_univ
    have hB : IsPreconnected (Ici b ×ˢ (univ : Set ℝ)) :=
      isPreconnected_Ici.prod isPreconnected_univ
    have hC : IsPreconnected ((univ : Set ℝ) ×ˢ Ici (3 : ℝ)) :=
      isPreconnected_univ.prod isPreconnected_Ici
    have hD : IsPreconnected ((univ : Set ℝ) ×ˢ Iic (-(1 / 2) : ℝ)) :=
      isPreconnected_univ.prod isPreconnected_Iic
    have pA : ∀ y : ℝ, ((a, y) : ℝ × ℝ) ∈ Iic a ×ˢ (univ : Set ℝ) := fun y =>
      mk_mem_prod (mem_Iic.2 le_rfl) (mem_univ y)
    have pC : ∀ x : ℝ, ((x, 3) : ℝ × ℝ) ∈ (univ : Set ℝ) ×ˢ Ici (3 : ℝ) := fun x =>
      mk_mem_prod (mem_univ x) (mem_Ici.2 le_rfl)
    have pB : ((b, 3) : ℝ × ℝ) ∈ Ici b ×ˢ (univ : Set ℝ) :=
      mk_mem_prod (mem_Ici.2 le_rfl) (mem_univ _)
    exact ((hA.union (a, 3) (pA 3) (pC a) hC).union (b, 3) (Or.inr (pC b)) pB hB).union
      (a, -(1 / 2)) (Or.inl (Or.inl (pA _)))
      (mk_mem_prod (mem_univ _) (mem_Iic.2 le_rfl)) hD
  refine isPreconnected_of_forall (a, (0 : ℝ)) fun q hq => ?_
  have ha0 : (a, (0 : ℝ)) ∈ W :=
    Or.inl (Or.inl (Or.inl (mk_mem_prod (mem_Iic.2 le_rfl) (mem_univ _))))
  by_cases hqW : q ∈ W
  · exact ⟨W, hout, ha0, hqW, hWc⟩
  simp only [hW, mem_union, mem_prod, mem_Iic, mem_Ici, mem_univ, and_true, true_and, not_or,
    not_le] at hqW
  obtain ⟨⟨⟨hxa, hy3⟩, hxb⟩, hy0⟩ := hqW
  by_cases hh : q ∈ closedHole w
  · obtain ⟨hf, hl, hu⟩ := id hh
    have hslice : (fun z => (q.1, z)) '' uIcc q.2 (5 / 4) ⊆ closedHole w := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨h1, h2⟩ := uIcc_subset_Icc (⟨hl, hu⟩ : q.2 ∈ Icc (loopLow w q.1) (loopHigh w q.1))
        ⟨(loopLow_mem_Icc hr q.1).2, (loopHigh_mem_Icc hr q.1).1⟩ hz
      exact ⟨hf, h1, h2⟩
    set e : ℝ := if 0 ≤ q.1 then b else a with he
    have hrow : (fun x => (x, (5 / 4 : ℝ))) '' uIcc q.1 e ⊆ closedHole w := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨?_, (loopLow_mem_Icc hr x).2, (loopHigh_mem_Icc hr x).1⟩
      obtain ⟨hf1, hf2⟩ := hf
      by_cases hp : 0 ≤ q.1
      · rw [Int.fract_eq_self.2 ⟨hp, by linarith [h.right_le]⟩] at hf1
        rw [he, if_pos hp, uIcc_of_le hxb.le] at hx
        rw [Int.fract_eq_self.2 ⟨by linarith [hx.1], by linarith [hx.2, h.right_le]⟩]
        constructor <;> linarith [hx.1, hx.2, h.right_le]
      · rw [show Int.fract q.1 = q.1 + 1 from Int.fract_eq_iff.2
          ⟨by linarith [h.le_left], by linarith [not_le.1 hp], -1, by simp⟩] at hf2
        rw [he, if_neg hp, uIcc_of_ge hxa.le] at hx
        rw [show Int.fract x = x + 1 from Int.fract_eq_iff.2
          ⟨by linarith [hx.1, h.le_left], by linarith [hx.2], -1, by simp⟩]
        constructor <;> linarith [hx.1, hx.2, h.le_left]
    have heW : (e, (5 / 4 : ℝ)) ∈ W := by
      by_cases hp : 0 ≤ q.1
      · exact Or.inl (Or.inr (mk_mem_prod (mem_Ici.2 (if_pos hp).ge) (mem_univ _)))
      · exact Or.inl (Or.inl (Or.inl (mk_mem_prod (mem_Iic.2 (if_neg hp).le) (mem_univ _))))
    refine ⟨(fun z => (q.1, z)) '' uIcc q.2 (5 / 4) ∪ ((fun x => (x, (5 / 4 : ℝ))) '' uIcc q.1 e ∪
      W), union_subset (hslice.trans fun z hz hzB => hzB.2 hz)
      (union_subset (hrow.trans fun z hz hzB => hzB.2 hz) hout), Or.inr (Or.inr ha0),
      Or.inl ⟨q.2, left_mem_uIcc, rfl⟩, ?_⟩
    exact (isPreconnected_uIcc.image _ (by fun_prop)).union (q.1, (5 / 4 : ℝ))
      ⟨_, right_mem_uIcc, rfl⟩ (Or.inl ⟨q.1, left_mem_uIcc, rfl⟩)
      ((isPreconnected_uIcc.image _ (by fun_prop)).union (e, (5 / 4 : ℝ))
        ⟨_, right_mem_uIcc, rfl⟩ heW hWc)
  · have hbox : q ∉ Ioo a b ×ˢ Ioo 0 3 ∪ Ioo (-w) w ×ˢ Ioo (-(1 / 2)) 3 := fun hb => hq ⟨hb, hh⟩
    refine ⟨(fun z => (q.1, z)) '' Icc (-(1 / 2)) q.2 ∪ W, union_subset ?_ hout, Or.inr ha0,
      Or.inl ⟨q.2, ⟨hy0.le, le_rfl⟩, rfl⟩, (isPreconnected_Icc.image _ (by fun_prop)).union
        (q.1, -(1 / 2)) ⟨_, ⟨le_rfl, hy0.le⟩, rfl⟩ (Or.inr (mk_mem_prod (mem_univ _) (mem_Iic.2 le_rfl))) hWc⟩
    rintro _ ⟨z, hz, rfl⟩ ⟨⟨hx', hz'⟩ | ⟨hx', -⟩, -⟩
    · exact hbox (Or.inl ⟨hx', by linarith [hz'.1, hz.2], hy3⟩)
    · exact hbox (Or.inr ⟨hx', hy0, hy3⟩)

omit h

/-- The clamp to the unit interval. -/
def unitClamp (t : ℝ) : ℝ := max 0 (min 1 t)

theorem unitClamp_mem (t : ℝ) : unitClamp t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem unitClamp_of_nonpos {t : ℝ} (ht : t ≤ 0) : unitClamp t = 0 :=
  max_eq_left ((min_le_right _ _).trans ht)

theorem unitClamp_of_one_le {t : ℝ} (ht : 1 ≤ t) : unitClamp t = 1 := by
  rw [unitClamp, min_eq_left ht, max_eq_right zero_le_one]

/-- The horizontal squeeze near the second line. -/
def bandFactor (w y : ℝ) : ℝ := 1 - (1 - w / 4) * unitClamp (2 * (y - 2))

/-- The share of the height kept over a point. -/
def bandShare (w x : ℝ) : ℝ := 1 / 26 + 25 / 26 * unitClamp (4 * (|x| - w / 2) / w)

/-- The map of the plane into the half bridge below. -/
def bandPush (w : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (bandFactor w q.2 * q.1,
    q.2 - (1 - bandShare w (bandFactor w q.2 * q.1)) * max 0 (q.2 + 1 / 4))

theorem continuous_bandPush (w : ℝ) : Continuous (bandPush w) := by
  unfold bandPush bandShare bandFactor unitClamp
  fun_prop

theorem bandShare_mem (w x : ℝ) : bandShare w x ∈ Icc (1 / 26 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := unitClamp_mem (4 * (|x| - w / 2) / w)
  constructor <;> rw [bandShare] <;> linarith

include h

theorem bandFactor_pos (y : ℝ) : 0 < bandFactor w y := by
  obtain ⟨h0, h1⟩ := unitClamp_mem (2 * (y - 2))
  have := h.width_pos
  have := h.width_le
  rw [bandFactor]
  nlinarith

theorem injective_bandPush : Injective (bandPush w) := by
  intro p q he
  simp only [bandPush, Prod.mk.injEq] at he
  obtain ⟨h1, h2⟩ := he
  rw [← h1] at h2
  obtain ⟨hk0, hk1⟩ := bandShare_mem w (bandFactor w p.2 * p.1)
  have hmono : ∀ {x y : ℝ}, x < y → x - (1 - bandShare w (bandFactor w p.2 * p.1)) *
      max 0 (x + 1 / 4) < y - (1 - bandShare w (bandFactor w p.2 * p.1)) * max 0 (y + 1 / 4) :=
    fun {x y} hxy => by
      have hm : max 0 (y + 1 / 4) ≤ max 0 (x + 1 / 4) + (y - x) := max_le
        (by linarith [le_max_left (0 : ℝ) (x + 1 / 4)])
        (by linarith [le_max_right (0 : ℝ) (x + 1 / 4)])
      nlinarith
  have hy : p.2 = q.2 := by
    rcases lt_trichotomy p.2 q.2 with hlt | heq | hgt
    exacts [absurd h2 (hmono hlt).ne, heq, absurd h2.symm (hmono hgt).ne]
  refine Prod.ext ?_ hy
  rw [← hy] at h1
  exact mul_left_cancel₀ (bandFactor_pos h p.2).ne' h1

theorem isOpenMap_bandPush : IsOpenMap (bandPush w) := fun _ hU =>
  Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU (continuous_bandPush w).continuousOn
    (injective_bandPush h).injOn

/-- The band region goes into the half bridge. -/
theorem bandPush_mem {q : ℝ × ℝ} (hq : q ∈ bandRegion w a b) :
    bandPush w q ∈ Ioo (-w) w ×ˢ Ioo (-(1 / 2) : ℝ) 0 := by
  have hr := h.width_pos
  obtain ⟨hy0, hy3⟩ := snd_mem_bandRegion hq
  obtain ⟨hxa, hxb⟩ := h.fst_mem hq
  have hf0 := bandFactor_pos h q.2
  have hf1 : bandFactor w q.2 ≤ 1 := by
    rw [bandFactor]; nlinarith [(unitClamp_mem (2 * (q.2 - 2))).1, h.width_le]
  set ξ := bandFactor w q.2 * q.1 with hξ
  -- above the first line the image is in the middle of the bridge
  have hkey : |ξ| < w ∧ (0 ≤ q.2 → |ξ| ≤ w / 2) := by
    rw [hξ, abs_mul, abs_of_pos hf0]
    rcases lt_or_ge |q.1| (w / 2) with hx | hx
    · exact ⟨by nlinarith [abs_nonneg q.1], fun _ => by nlinarith [abs_nonneg q.1]⟩
    rcases h.low_or_high hq hx with hy | hy
    · rcases hq.1 with ⟨-, hy', -⟩ | ⟨hx', -⟩
      · linarith
      · exact ⟨by nlinarith [abs_lt.2 hx'], fun h0 => by linarith⟩
    · have h1 : bandFactor w q.2 = w / 4 := by
        rw [bandFactor, unitClamp_of_one_le (by linarith)]; ring
      have h2 : |q.1| ≤ 1 := abs_le.2
        ⟨by linarith [h.le_left], by linarith [h.right_le]⟩
      rw [h1]
      exact ⟨by nlinarith, fun _ => by nlinarith⟩
  obtain ⟨hk0, hk1⟩ := bandShare_mem w ξ
  refine ⟨abs_lt.1 hkey.1, ?_, ?_⟩ <;> simp only [bandPush, ← hξ]
  · rcases le_or_gt (q.2 + 1 / 4) 0 with hy | hy
    · rw [max_eq_left hy]; linarith
    · rw [max_eq_right hy.le]; nlinarith
  · rcases le_or_gt (q.2 + 1 / 4) 0 with hy | hy
    · rw [max_eq_left hy]; linarith
    · rw [max_eq_right hy.le]
      rcases lt_or_ge q.2 0 with hy' | hy'
      · nlinarith
      · have hs : bandShare w ξ = 1 / 26 := by
          rw [bandShare, unitClamp_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith [hkey.2 hy']) hr.le)]
          ring
        rw [hs]
        linarith

/-- Low down, and outside the middle of the bridge, the map is the identity. -/
theorem bandPush_eq_self {q : ℝ × ℝ}
    (hq : q.2 ≤ -(1 / 4) ∨ q.2 ≤ 2 ∧ 3 * w / 4 ≤ |q.1|) : bandPush w q = q := by
  have hf : bandFactor w q.2 = 1 := by
    rw [bandFactor, unitClamp_of_nonpos (by rcases hq with hy | ⟨hy, -⟩ <;> linarith)]
    ring
  refine Prod.ext (by simp [bandPush, hf]) ?_
  simp only [bandPush, hf, one_mul]
  rcases hq with hy | ⟨-, hx⟩
  · rw [max_eq_left (by linarith)]; ring
  · have hs : bandShare w q.1 = 1 := by
      rw [bandShare, unitClamp_of_one_le (by rw [le_div_iff₀ h.width_pos]; linarith)]
      ring
    rw [hs]; ring

end Sutured.Nice

end
