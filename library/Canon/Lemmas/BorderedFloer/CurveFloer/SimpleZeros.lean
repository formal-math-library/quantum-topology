/-
The sign changes of a function with simple zeros.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue

/-!
# Simple zeros

A differentiable function with simple zeros changes sign at each of them, so between two points
where it is not zero its zeros are even in number exactly when it has one sign at both.

## Main results

* `BorderedFloer.CurveFloer.eventually_pos_of_simple_zero`: the sign change at one zero.
* `BorderedFloer.CurveFloer.even_ncard_zeros_iff`: the parity of the zeros.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace BorderedFloer.CurveFloer

/-- Near a simple zero a function has the sign of its derivative on the right and the opposite one
on the left. -/
theorem eventually_pos_of_simple_zero {h : ℝ → ℝ} {a d : ℝ} (hh : HasDerivAt h d a) (ha : h a = 0)
    (hd : d ≠ 0) : ∀ᶠ τ in 𝓝[≠] a, 0 < d * ((τ - a) * h τ) := by
  filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hh).const_mul d).eventually_const_lt
    (mul_self_pos.2 hd), self_mem_nhdsWithin] with τ hτ (hne : τ ≠ a)
  rw [slope_def_field, ha, sub_zero] at hτ
  have h2 : 0 < (τ - a) ^ 2 := pow_two_pos_of_ne_zero (sub_ne_zero.2 hne)
  calc (0 : ℝ) < d * (h τ / (τ - a)) * (τ - a) ^ 2 := mul_pos hτ h2
    _ = d * ((τ - a) * h τ) := by field_simp [sub_ne_zero.2 hne]

/-- A continuous function without a zero on an interval has one sign at its ends. -/
theorem mul_pos_of_ne_zero {h : ℝ → ℝ} {a b : ℝ} (hh : Continuous h) (hab : a ≤ b)
    (hz : ∀ x ∈ Icc a b, h x ≠ 0) : 0 < h a * h b := by
  by_contra hle
  rcases mul_nonpos_iff.1 (not_lt.1 hle) with ⟨p, q⟩ | ⟨p, q⟩
  · obtain ⟨x, hx, e⟩ := intermediate_value_Icc' hab hh.continuousOn ⟨q, p⟩
    exact hz x hx e
  · obtain ⟨x, hx, e⟩ := intermediate_value_Icc hab hh.continuousOn ⟨p, q⟩
    exact hz x hx e

/-- The zeros between two points are even in number exactly when the signs there agree. -/
theorem even_ncard_zeros_iff {h : ℝ → ℝ} (hd : Differentiable ℝ h)
    (hs : ∀ x, h x = 0 → deriv h x ≠ 0) {a b : ℝ} (hab : a ≤ b) (ha : h a ≠ 0) (hb : h b ≠ 0)
    (hfin : {x ∈ Icc a b | h x = 0}.Finite) :
    Even {x ∈ Icc a b | h x = 0}.ncard ↔ 0 < h a * h b := by
  induction hn : {x ∈ Icc a b | h x = 0}.ncard using Nat.strong_induction_on generalizing b with
  | _ n ih =>
  subst hn
  rcases {x ∈ Icc a b | h x = 0}.eq_empty_or_nonempty with he | hne
  · simp only [he, ncard_empty, Even.zero, true_iff]
    exact mul_pos_of_ne_zero hd.continuous hab fun x hx e => (he ▸ (⟨hx, e⟩ :
      x ∈ {x ∈ Icc a b | h x = 0}) : x ∈ (∅ : Set ℝ))
  obtain ⟨z, ⟨⟨haz, hzb⟩, hz⟩, hmax⟩ := hfin.exists_maximalFor id _ hne
  have hlast : ∀ x ∈ Icc a b, h x = 0 → x ≤ z := fun x hx e =>
    (le_total x z).elim id fun hle => hmax ⟨hx, e⟩ hle
  have haz' : a < z := haz.lt_of_ne fun e => ha (e ▸ hz)
  have hzb' : z < b := hzb.lt_of_ne fun e => hb (e ▸ hz)
  have hev := eventually_pos_of_simple_zero (hd z).hasDerivAt hz (hs z hz)
  have hother : ∀ᶠ x in 𝓝 z, x ∉ {x ∈ Icc a b | h x = 0} \ {z} :=
    (hfin.sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (Filter.inter_mem (eventually_nhdsWithin_iff.1 hev) hother)
  set y := (max l a + z) / 2 with hy
  set y' := (z + min u b) / 2 with hy'
  have hyI : max l a < y ∧ y < z := ⟨by rw [hy]; exact left_lt_add_div_two.2 (max_lt hl haz'),
    by rw [hy]; exact add_div_two_lt_right.2 (max_lt hl haz')⟩
  have hy'I : z < y' ∧ y' < min u b := ⟨by rw [hy']; exact left_lt_add_div_two.2 (lt_min hu hzb'),
    by rw [hy']; exact add_div_two_lt_right.2 (lt_min hu hzb')⟩
  have h₁ := (hlu (show y ∈ Ioo l u from ⟨(le_max_left _ _).trans_lt hyI.1, hyI.2.trans hu⟩)).1
    (show y ∈ ({z}ᶜ : Set ℝ) from hyI.2.ne)
  have h₂ := (hlu (show y' ∈ Ioo l u from ⟨hl.trans hy'I.1, hy'I.2.trans_le (min_le_left _ _)⟩)).1
    (show y' ∈ ({z}ᶜ : Set ℝ) from hy'I.1.ne')
  have hflip : h y * h y' < 0 := by
    by_contra hle
    nlinarith [mul_pos h₁ h₂, mul_pos (sub_pos.2 hyI.2) (sub_pos.2 hy'I.1),
      mul_nonneg (mul_nonneg (mul_self_nonneg (deriv h z))
        (mul_pos (sub_pos.2 hyI.2) (sub_pos.2 hy'I.1)).le) (not_lt.1 hle)]
  have hay : a ≤ y := ((le_max_right _ _).trans_lt hyI.1).le
  have hy0 : h y ≠ 0 := fun e => by rw [e, zero_mul] at hflip; exact lt_irrefl _ hflip
  have hdrop : {x ∈ Icc a y | h x = 0} = {x ∈ Icc a b | h x = 0} \ {z} := by
    refine Subset.antisymm (fun x ⟨⟨p, q⟩, e⟩ => ⟨⟨⟨p, (q.trans hyI.2.le).trans hzb'.le⟩, e⟩,
      by simp only [mem_singleton_iff]; intro e'; exact hyI.2.not_ge (e'.ge.trans q)⟩) ?_
    rintro x ⟨⟨hx, e⟩, hxz⟩
    refine ⟨⟨hx.1, le_of_not_gt fun hlt => ?_⟩, e⟩
    have hxz' : x < z := (hlast x hx e).lt_of_ne hxz
    exact (hlu (show x ∈ Ioo l u from ⟨((le_max_left _ _).trans_lt hyI.1).trans hlt,
      hxz'.trans hu⟩)).2 ⟨⟨hx, e⟩, hxz⟩
  have hcard := ncard_sdiff_singleton_add_one (a := z)
    (show z ∈ {x ∈ Icc a b | h x = 0} from ⟨⟨haz, hzb⟩, hz⟩) hfin
  have htail : 0 < h y' * h b := mul_pos_of_ne_zero hd.continuous
    (hy'I.2.trans_le (min_le_right _ _)).le fun x hx e =>
      (hlast x ⟨haz.trans (hy'I.1.le.trans hx.1), hx.2⟩ e).not_gt (hy'I.1.trans_le hx.1)
  have hih := ih _ (by rw [← hcard, hdrop]; omega) hay hy0 (hdrop ▸ hfin.sdiff) rfl
  rw [← hcard, Nat.even_add_one, ← hdrop, hih, not_lt]
  constructor
  · intro hle
    have : h a * h y < 0 := hle.lt_of_ne (mul_ne_zero ha hy0)
    nlinarith [mul_pos_of_neg_of_neg this hflip, htail]
  · intro hpos
    by_contra hle
    nlinarith [mul_pos (not_le.1 hle) htail, mul_pos (not_le.1 hle) hpos, hflip]

end BorderedFloer.CurveFloer
