/-
Orbits of a completed flow through the open side cross its level zero once.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Orbits
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.TietzeExtension

/-!
# The level zero of a side flow on a completed flow

An orbit of the completed flow meets the open side in an interval, along which the height of the
side flow increases.  It takes both signs there, so each orbit through the open side crosses the
level zero inside it once, at a time that depends continuously on the foot of the orbit.

## Main results

* `Canon.Sutured.FilledFlow.exists_crossing`: an orbit through the open side crosses there.
* `Canon.Sutured.FilledFlow.exists_time`: a time on the whole middle surface that is the time of
  crossing on one given closed set and zero on another.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.FilledFlow

variable {M : ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1} {h s : M.carrier → ℝ}
  {F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s} (G : FilledFlow K F)

/-- The completed field has no zero off both graphs. -/
theorem field_ne_zero {x : M.carrier} (hx : x ∈ range G.middle.collar) : G.flow.field x ≠ 0 := by
  obtain ⟨⟨q, t⟩, rfl⟩ := hx
  intro h0
  have e := G.flow.isFlow.eq_self_of_field_eq_zero G.flow.contMDiff_field h0 1
  rw [G.middle.flow_collar] at e
  simpa using congrArg Prod.snd (G.middle.injective e)

/-- An orbit meets the open side in an interval. -/
theorem segment_pos {x : M.carrier} {a b u : ℝ} (ha : 0 < h (G.flow.flow a x))
    (hb : 0 < h (G.flow.flow b x)) (hu : u ∈ Icc a b) : 0 < h (G.flow.flow u x) := by
  by_contra! hle
  rcases le_total 0 (s (G.flow.flow u x)) with hs | hs
  · exact (G.nonpos_of_le hu.2 hle hs).not_gt hb
  · exact (G.nonpos_of_ge hu.1 hle hs).not_gt ha

/-- The height increases along a line of the collar where it is in the open side. -/
theorem strictMonoOn_height (q : G.middle.surface.carrier) :
    StrictMonoOn (fun t => F.height (G.middle.collar (q, t)))
      {t | 0 < h (G.middle.collar (q, t))} := by
  intro a ha b hb hab
  simp only [mem_ofPred_eq, G.middle.collar_eq_flow q a, G.middle.collar_eq_flow q b] at ha hb
  have hd : ∀ t, HasDerivAt (fun t => F.height (G.middle.collar (q, t)))
      (rateAlong G.flow.field F.height (G.middle.collar (q, t))) t := fun t => by
    have e := G.flow.isFlow.hasDerivAt_comp (F.contMDiff_height.mdifferentiable (by simp))
      (G.middle.collar (q, 0)) t
    simp only [← G.middle.collar_eq_flow q] at e
    exact e
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t ht => ?_)
    (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  have h0 : 0 ≤ h (G.middle.collar (q, t)) := by
    rw [G.middle.collar_eq_flow]
    exact (G.segment_pos ha hb (interior_subset ht)).le
  have hf := G.field_ne_zero (mem_range_self (q, t))
  rw [G.field_eq _ h0] at hf
  rw [(hd t).deriv, rateAlong, G.field_eq _ h0]
  exact F.increases _ h0 hf

variable (hh : Continuous h)
include hh

/-- An orbit off both graphs that is in the open side is there at height at least zero at some
later time. -/
theorem exists_nonneg_forward {x : M.carrier} (hx : 0 < h x) (hr : x ∈ range G.middle.collar) :
    ∃ t, 0 ≤ t ∧ 0 < h (G.flow.flow t x) ∧ 0 ≤ F.height (G.flow.flow t x) := by
  by_contra! hneg
  have hc : Continuous fun t => G.flow.flow t x :=
    G.flow.isFlow.continuous.comp (continuous_id.prodMk continuous_const)
  by_cases hall : ∀ t, 0 ≤ t → 0 < h (G.flow.flow t x)
  · obtain ⟨p, hp, hlim⟩ := G.flow.toLinearZeroFlow.exists_tendsto_atTop_of_notMem_lowGraph
      (G.middle.mem_range_iff.1 hr).1
    rcases hp with hp | hp
    · rw [G.mem_zeros_three_iff.1 hp] at hlim
      obtain ⟨t, ht, ht0⟩ := ((((hh.tendsto _).comp hlim).eventually
        (eventually_lt_nhds (G.knot_outside (-1)))).and (eventually_ge_atTop 0)).exists
      exact (hall t ht0).not_gt ht
    · obtain ⟨j, rfl⟩ := G.mem_zeros_two_iff.1 hp
      obtain ⟨t, ht, ht0⟩ := ((((F.contMDiff_height.continuous.tendsto _).comp hlim).eventually
        (eventually_gt_nhds (F.high_zero j).2.2)).and (eventually_ge_atTop 0)).exists
      exact (hneg t ht0 (hall t ht0)).not_gt ht
  · push Not at hall
    set A : Set ℝ := {t | 0 ≤ t ∧ h (G.flow.flow t x) ≤ 0}
    have hA : IsClosed A := isClosed_Ici.inter (isClosed_le (hh.comp hc) continuous_const)
    have hbd : BddBelow A := ⟨0, fun t ht => ht.1⟩
    obtain ⟨hT0, hTle⟩ : sInf A ∈ A := hA.csInf_mem hall hbd
    set τ := sInf A
    have hτ : 0 < τ := hT0.lt_of_ne fun e => by
      rw [← e, G.flow.isFlow.map_zero] at hTle
      exact hTle.not_gt hx
    have hbefore : ∀ t ∈ Ico 0 τ, 0 < h (G.flow.flow t x) := fun t ht => by
      by_contra! hle
      exact ht.2.not_ge (csInf_le hbd ⟨ht.1, hle⟩)
    have hleft : ∀ᶠ t in 𝓝[<] τ, t ∈ Ico 0 τ :=
      Ico_mem_nhdsLT hτ
    have h0 : h (G.flow.flow τ x) = 0 :=
      le_antisymm hTle (ge_of_tendsto ((hh.comp hc).continuousWithinAt (s := Iio τ) (x := τ))
        (hleft.mono fun t ht => (hbefore t ht).le))
    have hs : 0 < s (G.flow.flow τ x) := by
      by_contra! hs
      have := G.nonpos_of_ge hT0 hTle hs
      rw [G.flow.isFlow.map_zero] at this
      exact this.not_gt hx
    obtain ⟨t, ht, htI⟩ := ((((F.contMDiff_height.continuous.comp hc).continuousWithinAt
      (s := Iio τ) (x := τ)).eventually
        (eventually_gt_nhds ((F.height_edge _ h0).1.2 hs))).and hleft).exists
    exact (hneg t htI.1 (hbefore t htI)).not_gt ht

/-- An orbit off both graphs that is in the open side is there at height at most zero at some
earlier time. -/
theorem exists_nonpos_backward {x : M.carrier} (hx : 0 < h x) (hr : x ∈ range G.middle.collar) :
    ∃ t, t ≤ 0 ∧ 0 < h (G.flow.flow t x) ∧ F.height (G.flow.flow t x) ≤ 0 := by
  by_contra! hpos
  have hc : Continuous fun t => G.flow.flow t x :=
    G.flow.isFlow.continuous.comp (continuous_id.prodMk continuous_const)
  by_cases hall : ∀ t, t ≤ 0 → 0 < h (G.flow.flow t x)
  · obtain ⟨p, hp, hlim⟩ := G.flow.toLinearZeroFlow.exists_tendsto_atBot_of_notMem_highGraph
      (G.middle.mem_range_iff.1 hr).2
    rcases hp with hp | hp
    · rw [G.mem_zeros_zero_iff.1 hp] at hlim
      obtain ⟨t, ht, ht0⟩ := ((((hh.tendsto _).comp hlim).eventually
        (eventually_lt_nhds (G.knot_outside 1))).and (eventually_le_atBot 0)).exists
      exact (hall t ht0).not_gt ht
    · obtain ⟨i, rfl⟩ := G.mem_zeros_one_iff.1 hp
      obtain ⟨t, ht, ht0⟩ := ((((F.contMDiff_height.continuous.tendsto _).comp hlim).eventually
        (eventually_lt_nhds (F.low_zero i).2.2)).and (eventually_le_atBot 0)).exists
      exact (hpos t ht0 (hall t ht0)).not_gt ht
  · push Not at hall
    set A : Set ℝ := {t | t ≤ 0 ∧ h (G.flow.flow t x) ≤ 0}
    have hA : IsClosed A := isClosed_Iic.inter (isClosed_le (hh.comp hc) continuous_const)
    have hbd : BddAbove A := ⟨0, fun t ht => ht.1⟩
    obtain ⟨hT0, hTle⟩ : sSup A ∈ A := hA.csSup_mem hall hbd
    set τ := sSup A
    have hτ : τ < 0 := hT0.lt_of_ne fun e => by
      rw [e, G.flow.isFlow.map_zero] at hTle
      exact hTle.not_gt hx
    have hafter : ∀ t ∈ Ioc τ 0, 0 < h (G.flow.flow t x) := fun t ht => by
      by_contra! hle
      exact ht.1.not_ge (le_csSup hbd ⟨ht.2, hle⟩)
    have hright : ∀ᶠ t in 𝓝[>] τ, t ∈ Ioc τ 0 := Ioc_mem_nhdsGT hτ
    have h0 : h (G.flow.flow τ x) = 0 :=
      le_antisymm hTle (ge_of_tendsto ((hh.comp hc).continuousWithinAt (s := Ioi τ) (x := τ))
        (hright.mono fun t ht => (hafter t ht).le))
    have hs : s (G.flow.flow τ x) < 0 := by
      by_contra! hs
      have := G.nonpos_of_le hT0 hTle hs
      rw [G.flow.isFlow.map_zero] at this
      exact this.not_gt hx
    have hneg : F.height (G.flow.flow τ x) < 0 := by
      obtain ⟨h1, h2⟩ := F.height_edge _ h0
      exact lt_of_le_of_ne (le_of_not_gt fun e => hs.not_gt (h1.1 e)) fun e => hs.ne (h2.1 e)
    obtain ⟨t, ht, htI⟩ := ((((F.contMDiff_height.continuous.comp hc).continuousWithinAt
      (s := Ioi τ) (x := τ)).eventually (eventually_lt_nhds hneg)).and hright).exists
    exact (hpos t htI.2 (hafter t htI)).not_gt ht

/-- **An orbit through the open side crosses the level zero inside it.** -/
theorem exists_crossing {q : G.middle.surface.carrier} {t₀ : ℝ}
    (ht₀ : 0 < h (G.middle.collar (q, t₀))) :
    ∃ t, 0 < h (G.middle.collar (q, t)) ∧ F.height (G.middle.collar (q, t)) = 0 := by
  obtain ⟨a, ha, ha0, hneg⟩ := G.exists_nonpos_backward hh ht₀ (mem_range_self _)
  obtain ⟨b, hb, hb0, hpos⟩ := G.exists_nonneg_forward hh ht₀ (mem_range_self _)
  have hc : Continuous fun t => G.flow.flow t (G.middle.collar (q, t₀)) :=
    G.flow.isFlow.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc (ha.trans hb)
    (F.contMDiff_height.continuous.comp hc).continuousOn (show (0 : ℝ) ∈ Icc
      (F.height (G.flow.flow a (G.middle.collar (q, t₀))))
      (F.height (G.flow.flow b (G.middle.collar (q, t₀)))) from ⟨hneg, hpos⟩)
  refine ⟨u + t₀, ?_, ?_⟩ <;> rw [← G.middle.flow_collar]
  · exact G.segment_pos ha0 hb0 hu
  · exact e

/-- **The time of crossing.** Over a closed set of orbits through the open side it extends to a
continuous time on the middle surface that is zero on a closed set disjoint from it. -/
theorem exists_time {S Z : Set G.middle.surface.carrier} (hS : IsClosed S) (hZ : IsClosed Z)
    (hd : Disjoint S Z) (hpos : ∀ q ∈ S, ∃ t, 0 < h (G.middle.collar (q, t))) :
    ∃ τ : C(G.middle.surface.carrier, ℝ), (∀ q ∈ S, 0 < h (G.middle.collar (q, τ q)) ∧
      F.height (G.middle.collar (q, τ q)) = 0) ∧ ∀ q ∈ Z, τ q = 0 := by
  classical
  have hex : ∀ q, ∃ t, q ∈ S →
      0 < h (G.middle.collar (q, t)) ∧ F.height (G.middle.collar (q, t)) = 0 := fun q => by
    by_cases hq : q ∈ S
    · obtain ⟨t₀, ht₀⟩ := hpos q hq
      exact (G.exists_crossing hh ht₀).imp fun t ht _ => ht
    · exact ⟨0, fun h => absurd h hq⟩
  choose c hc using hex
  have hC : Continuous G.middle.collar := G.middle.isLocalDiffeomorph.contMDiff.continuous
  have hcS : ContinuousOn c S := by
    intro q hq
    obtain ⟨h0, e0⟩ := hc q hq
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hline : ∀ᶠ t in 𝓝 (c q), 0 < h (G.middle.collar (q, t)) :=
      ((hh.comp (hC.comp (continuous_const.prodMk continuous_id))).tendsto (c q)).eventually
        (eventually_gt_nhds h0)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hline
    set η := min (δ / 2) (ε / 2)
    have hη : 0 < η := lt_min (half_pos hδ) (half_pos hε)
    have hηδ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hηε : η < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    have hin : ∀ t ∈ Icc (c q - η) (c q + η), 0 < h (G.middle.collar (q, t)) := fun t ht =>
      hball ((abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩ : |t - c q| ≤ η).trans_lt hηδ)
    have hlo := hin _ ⟨le_rfl, by linarith⟩
    have hhi := hin _ ⟨by linarith, le_rfl⟩
    have hlt := G.strictMonoOn_height q hlo h0 (by linarith : c q - η < c q)
    have hgt := G.strictMonoOn_height q h0 hhi (by linarith : c q < c q + η)
    simp only [e0] at hlt hgt
    have hH : Continuous fun p : G.middle.surface.carrier × ℝ => F.height (G.middle.collar p) :=
      F.contMDiff_height.continuous.comp hC
    have hev : ∀ᶠ p in 𝓝 q, (∀ t ∈ Icc (c q - η) (c q + η), 0 < h (G.middle.collar (p, t))) ∧
        F.height (G.middle.collar (p, c q - η)) < 0 ∧
          0 < F.height (G.middle.collar (p, c q + η)) := by
      refine (isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_).and
        (Eventually.and ?_ ?_)
      · exact (hh.comp hC).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (hin t ht))
      · exact ((hH.comp (continuous_id.prodMk continuous_const)).tendsto q).eventually
          (eventually_lt_nhds hlt)
      · exact ((hH.comp (continuous_id.prodMk continuous_const)).tendsto q).eventually
          (eventually_gt_nhds hgt)
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with p ⟨h1, h2, h3⟩ hp
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc (by linarith : c q - η ≤ c q + η)
      (hH.comp (continuous_const.prodMk continuous_id)).continuousOn
      (show (0 : ℝ) ∈ Icc (F.height (G.middle.collar (p, c q - η)))
        (F.height (G.middle.collar (p, c q + η))) from ⟨h2.le, h3.le⟩)
    obtain rfl : u = c p := (G.strictMonoOn_height p).injOn (h1 u hu) (hc p hp).1
      (e.trans (hc p hp).2.symm)
    rw [Real.dist_eq]
    exact (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩ : |c p - c q| ≤ η).trans_lt hηε
  have hf : ContinuousOn (fun q => if q ∈ S then c q else 0) (S ∪ Z) :=
    ((hcS.congr fun q hq => if_pos hq).union_of_isClosed
      (continuousOn_const.congr fun q hq => if_neg fun h => disjoint_left.1 hd h hq) hS hZ)
  obtain ⟨τ, hτ⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ) (hS.union hZ)
    ⟨_, hf.domRestrict⟩
  have key : ∀ q ∈ S ∪ Z, τ q = if q ∈ S then c q else 0 := fun q hq =>
    DFunLike.congr_fun hτ ⟨q, hq⟩
  refine ⟨τ, fun q hq => ?_, fun q hq => ?_⟩
  · rw [key q (Or.inl hq), if_pos hq]
    exact hc q hq
  · rw [key q (Or.inr hq), if_neg fun h => disjoint_left.1 hd h hq]

end Canon.Sutured.FilledFlow

end
