/-
Leading terms of states along a change of data.
-/
import Canon.FieldTheoryResults.BVBFV.Conjugation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Leading terms do not move

Operators that raise the order of perturbation theory move a state, and the orders of the states on
the way are bounded below, though not by one number.  Then the terms of the lowest order stay what
they are.  Near a time with a common bound the terms of the lowest order are constant; by Baire's
theorem there are no other times.

## Main results

* `Supplements.leading_eq`: the same for families of functions with a weight.
* `Supplements.leadingTerms_eq`: **leading terms of states do not move.**

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Topology

set_option maxSynthPendingDepth 3

namespace Supplements

section Weight

variable {X : Type*} (w : X → ℤ) (f : X → ℝ → ℂ)

/-- The times of `[0, 1]` at which the functions of weight below `m` vanish. -/
def timesAbove (m : ℤ) : Set ℝ :=
  {t ∈ Icc (0 : ℝ) 1 | ∀ x, w x < m → f x t = 0}

variable {w f} {f' : X → ℝ → ℂ}

/-- A higher bound is a bound. -/
theorem timesAbove_anti {m k : ℤ} (h : m ≤ k) : timesAbove w f k ⊆ timesAbove w f m :=
  fun _ ht => ⟨ht.1, fun x hx => ht.2 x (hx.trans_le h)⟩

variable (hf : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, HasDerivWithinAt (f x) (f' x t) (Icc 0 1) t)
  (hf' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ m, (∀ x, w x < m → f x t = 0) → ∀ x, w x ≤ m → f' x t = 0)

include hf in
/-- The times with a given bound are closed. -/
theorem isClosed_timesAbove (m : ℤ) : IsClosed (timesAbove w f m) := by
  have : timesAbove w f m = Icc (0 : ℝ) 1 ∩ ⋂ (x : X) (_ : w x < m), Icc 0 1 ∩ f x ⁻¹' {0} := by
    ext t
    simp only [timesAbove, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage,
      mem_singleton_iff]
    exact ⟨fun h => ⟨h.1, fun x hx => ⟨h.1, h.2 x hx⟩⟩, fun h => ⟨h.1, fun x hx => (h.2 x hx).2⟩⟩
  rw [this]
  exact isClosed_Icc.inter (isClosed_iInter fun x => isClosed_iInter fun _ =>
    ContinuousOn.preimage_isClosed_of_isClosed
      (fun t ht => (hf t ht x).continuousWithinAt) isClosed_Icc isClosed_singleton)

include hf hf' in
/-- On an interval with the bound `m` the functions of weight `m` are constant. -/
theorem eq_of_subset_timesAbove {m : ℤ} {s : Set ℝ} (hs : Convex ℝ s) (h : s ⊆ timesAbove w f m)
    {x : X} (hx : w x ≤ m) {t t' : ℝ} (ht : t ∈ s) (ht' : t' ∈ s) : f x t = f x t' := by
  have := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) (f := f x) (f' := fun _ => 0)
    (fun t ht => by
      have hd := hf t (h ht).1 x
      rw [hf' t (h ht).1 m (h ht).2 x hx] at hd
      exact hd.mono fun t ht => (h ht).1) (fun _ _ => norm_zero.le) ht' ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at this

include hf hf' in
/-- **A bound at one time holds on every interval** around it on which there is some bound. -/
theorem subset_timesAbove {m k : ℤ} {s : Set ℝ} (hs : Convex ℝ s) (h : s ⊆ timesAbove w f m)
    {t : ℝ} (ht : t ∈ s) (htk : t ∈ timesAbove w f k) : s ⊆ timesAbove w f k := by
  rcases le_total k m with hkm | hmk
  · exact h.trans (timesAbove_anti hkm)
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = m + j := ⟨(k - m).toNat, by omega⟩
    have key : ∀ i : ℕ, i ≤ j → s ⊆ timesAbove w f (m + i) := by
      intro i
      induction i with
      | zero => intro; simpa using h
      | succ i ih =>
        intro hi t' ht'
        have hi' := ih (by omega)
        refine ⟨(hi' ht').1, fun x hx => ?_⟩
        rw [eq_of_subset_timesAbove hf hf' hs hi' (by push_cast at hx; omega) ht' ht]
        exact htk.2 x (by push_cast at hx; omega)
    exact key j le_rfl

include hf hf' in
/-- **The functions of the lowest weight are constant**, if at each time the weights are bounded
below and a function changes only by functions of lower weight. -/
theorem leading_eq (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∃ m, ∀ x, w x < m → f x t = 0) {m : ℤ}
    (hm : ∀ x, w x < m → f x 0 = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∀ x, w x < m → f x t = 0) ∧ ∀ x, w x = m → f x t = f x 0 := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- the times near which there is no common bound
  let N : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ∀ k : ℕ, ∀ U ∈ 𝓝 t, ¬ U ∩ Icc 0 1 ⊆ timesAbove w f (-k)}
  have hbound : ∀ s : Set ℝ, IsCompact s → s ⊆ Icc 0 1 → Disjoint s N →
      ∃ k : ℕ, s ⊆ timesAbove w f (-k) := by
    intro s hs hs1 hN
    refine hs.induction_on (p := fun s => ∃ k : ℕ, s ∩ Icc 0 1 ⊆ timesAbove w f (-k)) ⟨0, by simp⟩
      (fun s t hst ⟨k, hk⟩ => ⟨k, (inter_subset_inter_left _ hst).trans hk⟩) ?_ ?_ |>.imp
        fun k hk => (subset_inter subset_rfl hs1).trans hk
    · rintro s t ⟨k, hk⟩ ⟨j, hj⟩
      refine ⟨max k j, ?_⟩
      rw [union_inter_distrib_right]
      exact union_subset (hk.trans (timesAbove_anti (by simp)))
        (hj.trans (timesAbove_anti (by simp)))
    · intro t ht
      have : t ∉ N := fun h => hN.le_bot ⟨ht, h⟩
      simp only [N, mem_ofPred_eq, not_and, not_forall, not_not] at this
      obtain ⟨k, U, hU, hk⟩ := this (hs1 ht)
      exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, k, hk⟩
  have hNc : IsClosed N := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro t ht
    by_cases h1 : t ∈ Icc (0 : ℝ) 1
    · simp only [N, mem_compl_iff, mem_ofPred_eq, not_and, not_forall, not_not] at ht
      obtain ⟨k, U, hU, hk⟩ := ht h1
      filter_upwards [eventually_mem_nhds_iff.2 hU] with s hs h
      exact h.2 k U hs hk
    · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h1] with s hs h
      exact hs h.1
  have hNe : N = ∅ := by
    by_contra hne
    obtain ⟨t₀, ht₀⟩ := nonempty_iff_ne_empty.2 hne
    have : Nonempty N := ⟨⟨t₀, ht₀⟩⟩
    have : CompleteSpace N := hNc.completeSpace_coe
    obtain ⟨k, s, hs⟩ := nonempty_interior_of_iUnion_of_closed
      (f := fun k : ℕ => ((↑) : N → ℝ) ⁻¹' timesAbove w f (-k))
      (fun k => (isClosed_timesAbove hf _).preimage continuous_subtype_val) (by
        refine eq_univ_of_forall fun s => ?_
        obtain ⟨m, hm⟩ := h0 s.1 s.2.1
        refine mem_iUnion.2 ⟨(-m).toNat, s.2.1, fun x hx => hm x ?_⟩
        have := Int.self_le_toNat (-m)
        omega)
    obtain ⟨U, hU, hUk⟩ := mem_nhds_subtype N s _ |>.1 (mem_interior_iff_mem_nhds.1 hs)
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    refine s.2.2 k _ (Metric.ball_mem_nhds _ hε) fun t ht => ?_
    -- the point of `N` next to `t` on the way to `s`
    have hseg : segment ℝ t s.1 ⊆ Metric.ball s.1 ε ∩ Icc 0 1 :=
      ((convex_ball _ _).inter (convex_Icc _ _)).segment_subset ht
        ⟨Metric.mem_ball_self hε, s.2.1⟩
    obtain ⟨u, hu, hmin⟩ := ((segment_eq_uIcc t s.1 ▸ isCompact_uIcc :
      IsCompact (segment ℝ t s.1)).inter_right hNc).exists_isMinOn
        ⟨s.1, right_mem_segment _ _ _, s.2⟩ (f := fun x => dist t x)
        (continuous_const.dist continuous_id).continuousOn
    have huk : u ∈ timesAbove w f (-k) := @hUk ⟨u, hu.2⟩ (hεU (hseg hu.1).1)
    have htu : segment ℝ t u ⊆ segment ℝ t s.1 :=
      (convex_segment _ _).segment_subset (left_mem_segment _ _ _) hu.1
    obtain ⟨p, hp⟩ := h0 t ht.2
    have hbefore : ∀ v ∈ openSegment ℝ t u, v ∈ timesAbove w f p := by
      intro v hv
      have hsub : segment ℝ t v ⊆ segment ℝ t u := (convex_segment _ _).segment_subset
        (left_mem_segment _ _ _) (openSegment_subset_segment _ _ _ hv)
      rcases eq_or_ne t u with rfl | hne
      · rw [openSegment_same] at hv
        exact hv ▸ ⟨ht.2, hp⟩
      obtain ⟨k', hk'⟩ := hbound (segment ℝ t v) (segment_eq_uIcc t v ▸ isCompact_uIcc)
        ((hsub.trans htu).trans fun x hx => (hseg hx).2) (disjoint_left.2 fun x hx hxN => by
          refine (show dist t u ≤ dist t x from hmin ⟨htu (hsub hx), hxN⟩).not_gt ?_
          rw [openSegment_eq_image_lineMap] at hv
          rw [segment_eq_image_lineMap] at hx
          obtain ⟨r, hr, rfl⟩ := hv
          obtain ⟨q, hq, rfl⟩ := hx
          rw [dist_left_lineMap, dist_left_lineMap, Real.norm_of_nonneg hq.1,
            Real.norm_of_nonneg hr.1.le]
          have hd := dist_pos.2 hne
          calc q * (r * dist t u) ≤ 1 * (r * dist t u) :=
              mul_le_mul_of_nonneg_right hq.2 (mul_nonneg hr.1.le hd.le)
            _ < dist t u := by rw [one_mul]; exact mul_lt_of_lt_one_left hd hr.2)
      exact subset_timesAbove hf hf' (convex_segment t v) hk' (left_mem_segment _ _ _) ⟨ht.2, hp⟩
        (right_mem_segment _ _ _)
    have hall : segment ℝ t u ⊆ timesAbove w f p := by
      rw [← closure_openSegment]
      exact closure_minimal hbefore (isClosed_timesAbove hf p)
    exact subset_timesAbove hf hf' (convex_segment t u) hall (right_mem_segment _ _ _) huk
      (left_mem_segment _ _ _)
  obtain ⟨k, hk⟩ := hbound _ isCompact_Icc subset_rfl (by rw [hNe]; exact disjoint_empty _)
  have h1 := subset_timesAbove hf hf' (convex_Icc _ _) hk hz ⟨hz, hm⟩
  exact ⟨(h1 ht).2, fun x hx => eq_of_subset_timesAbove hf hf' (convex_Icc _ _) h1 hx.le ht hz⟩

end Weight

section States

open BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} {deg : ρ → ℕ}
  {τ : ℝ → StateOperator P ι deg}
  {ψ : ℝ → boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation}

/-- **Leading terms of states do not move**: let the state `ψ` solve `dψ/dt = -τψ`, where the
operators `τ` raise the order of perturbation theory.  If it starts without terms of order below `c`
then it never has any, and its terms of order `c` are constant. -/
theorem leadingTerms_eq (hτ : ∀ t ∈ Icc (0 : ℝ) 1, RaisesOrder (τ t))
    (hψ : ∀ t ∈ Icc (0 : ℝ) 1, HasFunctionalDerivAt (fun s => (ψ s).1) (-(τ t (ψ t)).1) t) {c : ℤ}
    (hc : ∀ l e, 2 * e + listWeight l < c → ((ψ 0).1 l).coeff e = 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (∀ l e, 2 * e + listWeight l < c → ((ψ t).1 l).coeff e = 0) ∧
      ∀ l e, 2 * e + listWeight l = c → ((ψ t).1 l).coeff e = ((ψ 0).1 l).coeff e := by
  have h := leading_eq (X := _ × ℤ) (w := fun x => 2 * x.2 + listWeight x.1)
    (f := fun x s => ((ψ s).1 x.1).coeff x.2)
    (f' := fun x s => ((-(τ s (ψ s)).1) x.1).coeff x.2) (fun s hs x => hψ s hs x.1 x.2)
    (fun s hs m hm x hx => ?_) (fun s _ => ?_) (fun x hx => hc x.1 x.2 hx) ht
  · exact ⟨fun l e he => h.1 (l, e) he, fun l e he => h.2 (l, e) he⟩
  · rw [Pi.neg_apply, HahnSeries.coeff_neg,
      hτ s hs m (ψ s) (fun l e he => hm (l, e) he) x.1 x.2 hx, neg_zero]
  · obtain ⟨-, m, hm⟩ := (ψ s).2
    exact ⟨m, fun x hx => hm x.1 x.2 hx⟩

end States

end Supplements
