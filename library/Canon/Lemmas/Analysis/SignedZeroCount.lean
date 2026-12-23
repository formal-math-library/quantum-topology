import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue

/-!
# The signed number of simple zeros of a function on an interval

A continuous function on a closed interval whose zeros are simple, and which does not vanish at
the two ends, has finitely many zeros, and the number of upward zeros minus the number of
downward ones is determined by the signs at the ends.

## Main results

* `SignedZeroCount.finite_zeros`: there are finitely many zeros.
* `SignedZeroCount.sum_eq`: the signed number of zeros is the change of the indicator of being
  positive.
-/

open Set Filter Topology

namespace SignedZeroCount

variable {g : ℝ → ℝ} {c d : ℝ}

/-- A function that is continuous and without zeros on an interval has one sign at its ends. -/
theorem pos_iff_pos_of_forall_ne (hcd : c ≤ d) (hg : ContinuousOn g (Icc c d))
    (h : ∀ s ∈ Icc c d, g s ≠ 0) : 0 < g c ↔ 0 < g d := by
  constructor <;> intro hp <;> by_contra hn
  · obtain ⟨s, hs, h0⟩ := intermediate_value_Icc' hcd hg ⟨not_lt.1 hn, hp.le⟩
    exact h s hs h0
  · obtain ⟨s, hs, h0⟩ := intermediate_value_Icc hcd hg ⟨not_lt.1 hn, hp.le⟩
    exact h s hs h0

/-- Simple zeros in a closed interval are finite in number. -/
theorem finite_zeros (hg : ContinuousOn g (Icc c d))
    (hz : ∀ s ∈ Icc c d, g s = 0 → deriv g s ≠ 0) : {s ∈ Icc c d | g s = 0}.Finite := by
  have hK : IsCompact {s ∈ Icc c d | g s = 0} :=
    isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := (0 : ℝ)))) fun _ h => h.1
  refine hK.finite ?_
  refine isDiscrete_iff_discreteTopology.2 (discreteTopology_subtype_iff.2 ?_)
  rintro s ⟨hs, h0⟩
  have hne := (differentiableAt_of_deriv_ne_zero (hz s hs h0)).hasDerivAt.eventually_ne
    (hz s hs h0) (c := g s)
  rw [← disjoint_iff, disjoint_principal_right]
  filter_upwards [hne] with z hz' hzS
  exact hz' (hzS.2.trans h0.symm)

/-- The sign of a zero: `1` upwards and `-1` downwards. -/
noncomputable def zeroSign (g : ℝ → ℝ) (s : ℝ) : ℤ := if 0 < deriv g s then 1 else -1

/-- Near a simple zero a function has the sign of its derivative on the right and the opposite
sign on the left. -/
theorem eventually_sign {z : ℝ} (h0 : g z = 0) (hd : deriv g z ≠ 0) :
    (∀ᶠ s in 𝓝[<] z, (0 < g s ↔ deriv g z < 0) ∧ g s ≠ 0) ∧
      ∀ᶠ s in 𝓝[>] z, (0 < g s ↔ 0 < deriv g z) ∧ g s ≠ 0 := by
  have hslope := hasDerivAt_iff_tendsto_slope.1 (differentiableAt_of_deriv_ne_zero hd).hasDerivAt
  have hev : ∀ᶠ s in 𝓝[≠] z, 0 < slope g z s * deriv g z :=
    (hslope.mul_const _).eventually (eventually_gt_nhds (mul_self_pos.2 hd))
  have key : ∀ s, s ≠ z → 0 < slope g z s * deriv g z →
      0 < g s * ((s - z) * deriv g z) := fun s hs h => by
    have hgs : g s = slope g z s * (s - z) := by
      rw [slope_def_field, h0, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.2 hs)]
    rw [hgs]
    nlinarith [mul_pos h (mul_self_pos.2 (sub_ne_zero.2 hs))]
  refine ⟨?_, ?_⟩
  · filter_upwards [nhdsLT_le_nhdsNE z hev, self_mem_nhdsWithin] with s hs hlt
    have h := key s (ne_of_lt hlt) hs
    refine ⟨⟨fun hp => ?_, fun hn => ?_⟩, fun he => by simp [he] at h⟩
    · by_contra hn
      nlinarith [mul_nonneg (mul_nonneg hp.le (sub_pos.2 hlt).le) (not_lt.1 hn)]
    · by_contra hp
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hp)
        (mul_nonneg_of_nonpos_of_nonpos (sub_neg.2 hlt).le hn.le)]
  · filter_upwards [nhdsGT_le_nhdsNE z hev, self_mem_nhdsWithin] with s hs hlt
    have h := key s (ne_of_gt hlt) hs
    refine ⟨⟨fun hp => ?_, fun hn => ?_⟩, fun he => by simp [he] at h⟩
    · by_contra hn
      nlinarith [mul_nonneg (mul_nonneg hp.le (sub_pos.2 hlt).le)
        (neg_nonneg.2 (not_lt.1 hn))]
    · by_contra hp
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hp)
        (mul_nonneg (sub_pos.2 hlt).le hn.le)]

open Classical in
/-- The signed number of simple zeros on an interval at whose ends the function does not vanish
is the difference of the indicators of being positive at the two ends. -/
theorem sum_eq (hcd : c ≤ d) (hg : ContinuousOn g (Icc c d))
    (hz : ∀ s ∈ Icc c d, g s = 0 → deriv g s ≠ 0) (hc : g c ≠ 0) (hd : g d ≠ 0)
    (S : Finset ℝ) (hS : ∀ s, s ∈ S ↔ s ∈ Icc c d ∧ g s = 0) :
    ∑ s ∈ S, zeroSign g s = (if 0 < g d then 1 else 0) - (if 0 < g c then 1 else 0) := by
  induction S using Finset.induction_on_max generalizing d with
  | empty =>
    have h : ∀ s ∈ Icc c d, g s ≠ 0 := fun s hs h0 => Finset.notMem_empty s ((hS s).2 ⟨hs, h0⟩)
    simp [pos_iff_pos_of_forall_ne hcd hg h]
  | insert z S hlt ih =>
    obtain ⟨⟨hcz, hzd⟩, h0⟩ := (hS z).1 (Finset.mem_insert_self z S)
    have hcz' : c < z := lt_of_le_of_ne hcz fun e => hc (e ▸ h0)
    have hzd' : z < d := lt_of_le_of_ne hzd fun e => hd (e ▸ h0)
    obtain ⟨hl, hr⟩ := eventually_sign h0 (hz z ⟨hcz, hzd⟩ h0)
    have hbelow : ∀ᶠ s in 𝓝[<] z, ∀ x ∈ S, x < s :=
      (Filter.eventually_all_finset S).2 fun x hx => eventually_nhdsWithin_of_eventually_nhds
        (eventually_gt_nhds (hlt x hx))
    have hcz_ev : ∀ᶠ s in 𝓝[<] z, s ∈ Ioo c z := Ioo_mem_nhdsLT hcz'
    have hzd_ev : ∀ᶠ s in 𝓝[>] z, s ∈ Ioo z d := Ioo_mem_nhdsGT hzd'
    obtain ⟨a, ⟨⟨hca, haz⟩, hasign, ha0⟩, haS⟩ := ((hcz_ev.and hl).and hbelow).exists
    obtain ⟨b, ⟨hzb, hbd⟩, hbsign, hb0⟩ := (hzd_ev.and hr).exists
    have hright : 0 < g b ↔ 0 < g d := by
      refine pos_iff_pos_of_forall_ne hbd.le
        (hg.mono (Icc_subset_Icc (hcz.trans hzb.le) le_rfl)) fun s hs e => ?_
      have hs' : s ∈ Icc c d := ⟨hcz.trans (hzb.le.trans hs.1), hs.2⟩
      rcases Finset.mem_insert.1 ((hS s).2 ⟨hs', e⟩) with rfl | hsS
      · exact (hzb.trans_le hs.1).false
      · exact (((hlt s hsS).trans hzb).trans_le hs.1).false
    have hrec := ih hca.le (hg.mono (Icc_subset_Icc le_rfl (haz.le.trans hzd)))
      (fun s hs => hz s ⟨hs.1, hs.2.trans (haz.le.trans hzd)⟩) ha0 fun s => by
        constructor
        · intro hsS
          exact ⟨⟨((hS s).1 (Finset.mem_insert_of_mem hsS)).1.1, (haS s hsS).le⟩,
            ((hS s).1 (Finset.mem_insert_of_mem hsS)).2⟩
        · rintro ⟨hs, e⟩
          rcases Finset.mem_insert.1
            ((hS s).2 ⟨⟨hs.1, hs.2.trans (haz.le.trans hzd)⟩, e⟩) with rfl | h
          · exact absurd (hs.2.trans_lt haz) (lt_irrefl _)
          · exact h
    rw [Finset.sum_insert fun h => (hlt z h).false, hrec, zeroSign]
    rcases lt_or_gt_of_ne (hz z ⟨hcz, hzd⟩ h0) with hneg | hpos
    · rw [if_neg hneg.not_gt, if_pos (hasign.2 hneg),
        if_neg (fun h => hneg.not_gt (hbsign.1 (hright.2 h)))]
      ring
    · rw [if_pos hpos, if_neg (fun h => hpos.not_gt (hasign.1 h)),
        if_pos (hright.1 (hbsign.2 hpos))]
      ring

end SignedZeroCount
