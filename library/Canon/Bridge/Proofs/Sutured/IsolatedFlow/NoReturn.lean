/-
Orbits that have left a side do not come back.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.CutOrbits
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.EdgeFlow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# No return to a side

An edge flow under which the sign increases at its zeros outside the side, where the field is not
zero, has orbits that meet the side in one interval of time: an orbit leaves where the sign is not
negative and could come back only where it is not positive.  Every edge flow is changed to such a
one outside the side, by switching the field off below a small negative height.

## Main results

* `Canon.Sutured.IsEdgeFlow.segment_nonneg`
* `Canon.Sutured.exists_outsideCutoff`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h s : N → ℝ} {X : N → EuclideanSpace ℝ (Fin 3)}

/-- **No return.**  When the sign increases at its zeros outside the side at which the field is not
zero, an orbit segment with both ends in the side is in the side. -/
theorem IsEdgeFlow.segment_nonneg [T2Space N] {φ : ℝ → N → N} (hE : IsEdgeFlow h s X φ)
    (hout : ∀ x, h x < 0 → s x = 0 → X x ≠ 0 → 0 < rateAlong X s x) {x : N} {a b : ℝ}
    (ha : 0 ≤ h (φ a x)) (hb : 0 ≤ h (φ b x)) {t : ℝ} (ht : t ∈ Icc a b) :
    0 ≤ h (φ t x) := by
  by_contra! hneg
  have hat : a < t := ht.1.lt_of_ne fun e => ha.not_gt (e ▸ hneg)
  have htb : t < b := ht.2.lt_of_ne fun e => hb.not_gt (e ▸ hneg)
  set S := Icc a b ∩ {u | 0 ≤ h (φ u x)}
  have hS : IsClosed S := isClosed_Icc.inter
    (isClosed_le continuous_const (hE.side.contMDiff.continuous.comp (hE.continuous_orbit x)))
  -- the last time in the side before and the first after
  obtain ⟨u₁, ⟨⟨hu₁, hu₁0⟩, hu₁t⟩, hmax⟩ :=
    (isCompact_Icc.inter_left hS : IsCompact (S ∩ Icc a t)).exists_isGreatest
      ⟨a, ⟨left_mem_Icc.2 (ht.1.trans ht.2), ha⟩, left_mem_Icc.2 ht.1⟩
  obtain ⟨u₂, ⟨⟨hu₂, hu₂0⟩, hu₂t⟩, hmin⟩ :=
    (isCompact_Icc.inter_left hS : IsCompact (S ∩ Icc t b)).exists_isLeast
      ⟨b, ⟨right_mem_Icc.2 (ht.1.trans ht.2), hb⟩, right_mem_Icc.2 ht.2⟩
  have h1t : u₁ < t := hu₁t.2.lt_of_ne fun e => hu₁0.not_gt (e ▸ hneg)
  have ht2 : t < u₂ := hu₂t.1.lt_of_ne fun e => hu₂0.not_gt (e ▸ hneg)
  have hout' : ∀ u ∈ Ioo u₁ u₂, h (φ u x) < 0 := fun u hu => by
    by_contra! hu0
    have huS : u ∈ S := ⟨⟨by linarith [hu₁.1, hu.1], by linarith [hu₂.2, hu.2]⟩, hu0⟩
    rcases le_total u t with hle | hle
    · exact (hmax ⟨huS, by linarith [hu₁.1, hu.1], hle⟩).not_gt hu.1
    · exact (hmin ⟨huS, hle, by linarith [hu₂.2, hu.2]⟩).not_gt hu.2
  obtain ⟨c, -, hr⟩ := hE.rate_edge
  have hcont := (hE.side.contMDiff.continuous.comp (hE.continuous_orbit x))
  have h10 : h (φ u₁ x) = 0 := le_antisymm (le_of_tendsto
    (hcont.continuousWithinAt (s := Ioi u₁) (x := u₁))
    (mem_of_superset (Ioo_mem_nhdsGT (h1t.trans ht2)) fun u hu => (hout' u hu).le)) hu₁0
  have h20 : h (φ u₂ x) = 0 := le_antisymm (le_of_tendsto
    (hcont.continuousWithinAt (s := Iio u₂) (x := u₂))
    (mem_of_superset (Ioo_mem_nhdsLT (h1t.trans ht2)) fun u hu => (hout' u hu).le)) hu₂0
  have hd := fun u => hE.isFlow.hasDerivAt_comp (hE.contMDiff_sign.mdifferentiable (by simp)) x u
  have hdh := fun u => hE.hasDerivAt_height x u
  -- it leaves where the sign is not negative and comes where it is not positive
  have hs1 : 0 ≤ s (φ u₁ x) := by
    by_contra! hs
    have hp : 0 < rateAlong X h (φ u₁ x) := by
      rw [(hr _ h10).2, neg_pos]
      exact mul_neg_of_pos_of_neg (hr _ h10).1 hs
    obtain ⟨r, hr1, hr2, hr3⟩ := ((((hdh u₁).tendsto_slope_zero_right).eventually
      (lt_mem_nhds hp)).and (Eventually.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
        (Ioo_mem_nhdsGT (sub_pos.2 (h1t.trans ht2))))).exists
    rw [h10, sub_zero, smul_eq_mul] at hr1
    exact (hout' (u₁ + r) ⟨by linarith [hr3.1], by linarith [hr3.2]⟩).not_gt
      (pos_of_mul_pos_right hr1 (inv_nonneg.2 (le_of_lt hr2)))
  have hs2 : s (φ u₂ x) ≤ 0 := by
    by_contra! hs
    have hp : rateAlong X h (φ u₂ x) < 0 := by
      rw [(hr _ h20).2, neg_lt_zero]
      exact mul_pos (hr _ h20).1 hs
    obtain ⟨r, hr1, hr2⟩ := ((((hdh u₂).tendsto_slope_zero_left).eventually
      (gt_mem_nhds hp)).and (Ioo_mem_nhdsLT (sub_neg.2 (h1t.trans ht2)))).exists
    rw [h20, sub_zero, smul_eq_mul] at hr1
    nlinarith [hout' (u₂ + r) ⟨by linarith [hr2.1], by linarith [hr2.2]⟩,
      inv_lt_zero.2 hr2.2]
  -- at a last zero of the sign between it would have to fall
  have hne : ∀ u, X (φ u x) ≠ 0 := fun u h0 => by
    have hfix := hE.isFlow.eq_self_of_field_eq_zero hE.contMDiff_field h0
    have : φ t x = φ a x := by
      rw [← sub_add_cancel t u, hE.isFlow.map_add, hfix, ← sub_add_cancel a u,
        hE.isFlow.map_add, hfix]
    rw [this] at hneg
    exact ha.not_gt hneg
  have hrate : ∀ u ∈ Icc u₁ u₂, s (φ u x) = 0 → 0 < rateAlong X s (φ u x) := fun u hu h0 => by
    rcases hu.1.lt_or_eq with hlt | rfl
    · rcases hu.2.lt_or_eq with hgt | rfl
      · exact hout _ (hout' u ⟨hlt, hgt⟩) h0 (hne u)
      · exact hE.rate_sign _ h20 h0
    · exact hE.rate_sign _ h10 h0
  have h12 : u₁ < u₂ := h1t.trans ht2
  obtain ⟨v, hv, hvneg⟩ : ∃ v ∈ Ioc u₁ u₂, s (φ v x) < 0 := by
    rcases hs2.lt_or_eq with hlt | h0
    · exact ⟨u₂, ⟨h12, le_rfl⟩, hlt⟩
    obtain ⟨r, hr1, hr2⟩ := (((hd u₂).tendsto_slope_zero_left.eventually
      (lt_mem_nhds (hrate u₂ ⟨h12.le, le_rfl⟩ h0))).and
        (Ioo_mem_nhdsLT (sub_neg.2 h12))).exists
    rw [h0, sub_zero, smul_eq_mul] at hr1
    refine ⟨u₂ + r, ⟨by linarith [hr2.1], by linarith [hr2.2]⟩, ?_⟩
    by_contra! hge
    exact (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 hr2.2.le) hge).not_gt hr1
  obtain ⟨u, hu, hu0, hud⟩ := exists_zero_deriv_nonpos hd hv.1 hs1 hvneg
  exact (hrate u ⟨hu.1, hu.2.le.trans hv.2⟩ hu0).not_ge hud

variable [CompactSpace N]

/-- **The cut-off.**  A field along which the sign increases at its zeros on the edge is, outside
the side, switched off below a small negative height, so that the sign increases at all its zeros
outside the side at which the new field is not zero. -/
theorem exists_outsideCutoff (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (hrate : ∀ x, h x = 0 → s x = 0 → 0 < rateAlong X s x) :
    ∃ X' : N → EuclideanSpace ℝ (Fin 3),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X' x⟩ : TangentBundle (𝓡 3) N)) ∧
      (∀ x, 0 ≤ h x → X' x = X x) ∧
      ∀ x, h x < 0 → s x = 0 → X' x ≠ 0 → 0 < rateAlong X' s x := by
  set K := {x | h x ≤ 0 ∧ s x = 0 ∧ rateAlong X s x ≤ 0}
  have hK : IsCompact K := IsClosed.isCompact
    ((isClosed_le hh.continuous continuous_const).inter
      ((isClosed_eq hs.continuous continuous_const).inter
        (isClosed_le (contMDiff_rateAlong hs hX).continuous continuous_const)))
  obtain ⟨η, hη, hsafe⟩ : ∃ η > 0, ∀ x ∈ K, h x ≤ -η := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => absurd hx (he ▸ notMem_empty x)⟩
    obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne hh.continuous.continuousOn
    have h0 : h x₀ < 0 := hx₀.1.lt_of_ne fun e => hx₀.2.2.not_gt (hrate x₀ e hx₀.2.1)
    refine ⟨-h x₀, neg_pos.2 h0, fun x hx => ?_⟩
    rw [neg_neg]
    exact hmax hx
  refine ⟨fun x => Real.smoothTransition (h x / η + 1) • X x,
    ((Real.smoothTransition.contDiff.comp ((contDiff_id.div_const η).add contDiff_const)).contMDiff.comp
      hh).smul_section hX, fun x hx => ?_, fun x hx hsx hne => ?_⟩
  · show Real.smoothTransition (h x / η + 1) • X x = X x
    rw [Real.smoothTransition.one_of_one_le (by have := div_nonneg hx hη.le; linarith), one_smul]
  set w := Real.smoothTransition (h x / η + 1)
  have hw : 0 < w := by
    refine (Real.smoothTransition.nonneg _).lt_of_ne fun e => hne ?_
    show w • X x = 0
    rw [show w = 0 from e.symm, zero_smul]
  have hpos : 0 < rateAlong X s x := by
    by_contra! hle
    have h1 := hsafe x ⟨hx.le, hsx, hle⟩
    have : h x / η + 1 ≤ 0 := by
      rw [div_add_one hη.ne']
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    exact hw.ne' (Real.smoothTransition.zero_of_nonpos this)
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s x
  show 0 < L (w • X x)
  rw [map_smul]
  exact mul_pos hw hpos

end Canon.Sutured

end
