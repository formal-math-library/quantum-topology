/-
A moving front passes through every point between its first and last positions.
-/
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# What a moving front covers

A front moves right and down along its places.  If a continuous family of fronts starts at
`u₀` and ends with a point behind it, and the first end of every front is at least as high as the
point and the last end at least as far right, then the point is behind the first front or on one
of the fronts.

## Main results

* `DiscEmbedding.CapModel.exists_front_eq`: the point is on a front.
-/

open Set Filter
open scoped Topology

namespace DiscEmbedding

namespace CapModel

/-- Along a front starting at a point where the first coordinate is `x` and the second above `y`,
with neither coordinate ever beyond both, `(x, y)` is met before the second falls below `y`. -/
theorem exists_eq_after {f g : ℝ → ℝ} {s b x y : ℝ} (hsb : s ≤ b)
    (hf : ContinuousOn f (Icc s b)) (hg : ContinuousOn g (Icc s b))
    (hmono : MonotoneOn f (Icc s b)) (hfs : f s = x) (hgs : y < g s) (hgb : g b ≤ y)
    (hnot : ∀ r ∈ Icc s b, f r ≤ x ∨ g r ≤ y) : ∃ r ∈ Icc s b, f r = x ∧ g r = y := by
  have hS : IsCompact (Icc s b ∩ g ⁻¹' Iic y) :=
    isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨r, ⟨hr, hry⟩, hmin⟩ := hS.exists_isLeast ⟨b, ⟨hsb, le_rfl⟩, hgb⟩
  have hry : g r ≤ y := hry
  have hsr : s < r := hr.1.lt_of_ne fun e => hgs.not_ge (e.symm ▸ hry)
  have hbefore : ∀ᶠ q in 𝓝[Ico s r] r, y < g q ∧ q ∈ Icc s b ∧ f q ≤ x :=
    eventually_nhdsWithin_of_forall fun q hq => by
      have hqb : q ∈ Icc s b := ⟨hq.1, hq.2.le.trans hr.2⟩
      have hy : y < g q := not_le.1 fun h => hq.2.not_ge (hmin ⟨hqb, h⟩)
      exact ⟨hy, hqb, (hnot q hqb).resolve_right hy.not_ge⟩
  have : (𝓝[Ico s r] r).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hsr.ne]
    exact ⟨hsr.le, le_rfl⟩
  have hsub : Ico s r ⊆ Icc s b := fun q hq => ⟨hq.1, hq.2.le.trans hr.2⟩
  refine ⟨r, hr, le_antisymm ?_ (hfs ▸ hmono ⟨le_rfl, hsb⟩ hr hr.1),
    le_antisymm hry ?_⟩
  · exact le_of_tendsto ((hf r hr).mono hsub) (hbefore.mono fun q hq => hq.2.2)
  · exact ge_of_tendsto ((hg r hr).mono hsub) (hbefore.mono fun q hq => hq.1.le)

/-- **A moving front covers**: a point behind the last front, below the first ends and left of
the last ends is behind the first front or on one of the fronts. -/
theorem exists_front_eq {u₀ u₁ a b : ℝ} {Γ : ℝ → ℝ → ℝ × ℝ}
    (hc : ContinuousOn (fun q : ℝ × ℝ => Γ q.1 q.2) (Icc u₀ u₁ ×ˢ Icc a b))
    (hfst : ∀ u ∈ Icc u₀ u₁, MonotoneOn (fun s => (Γ u s).1) (Icc a b))
    (hsnd : ∀ u ∈ Icc u₀ u₁, AntitoneOn (fun s => (Γ u s).2) (Icc a b)) {x : ℝ × ℝ}
    (htop : ∀ u ∈ Icc u₀ u₁, x.2 ≤ (Γ u a).2) (hend : ∀ u ∈ Icc u₀ u₁, x.1 ≤ (Γ u b).1)
    (hlast : u₀ ≤ u₁ ∧ ∃ s ∈ Icc a b, x.1 ≤ (Γ u₁ s).1 ∧ x.2 ≤ (Γ u₁ s).2) :
    (∃ s ∈ Icc a b, x.1 ≤ (Γ u₀ s).1 ∧ x.2 ≤ (Γ u₀ s).2) ∨
      ∃ u ∈ Icc u₀ u₁, ∃ s ∈ Icc a b, Γ u s = x := by
  obtain ⟨hu, s₁, hs₁, hx₁⟩ := hlast
  have hS : IsCompact ((Icc u₀ u₁ ×ˢ Icc a b) ∩ (fun q : ℝ × ℝ => Γ q.1 q.2) ⁻¹'
      (Ici x.1 ×ˢ Ici x.2)) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc)
        (isClosed_Ici.prod isClosed_Ici)) inter_subset_left
  obtain ⟨⟨u, s⟩, ⟨⟨hu', hs⟩, hxs⟩, hmin⟩ :=
    hS.exists_isMinOn ⟨(u₁, s₁), ⟨⟨hu, le_rfl⟩, hs₁⟩, hx₁⟩ continuous_fst.continuousOn
  obtain ⟨h1, h2⟩ : x.1 ≤ (Γ u s).1 ∧ x.2 ≤ (Γ u s).2 := hxs
  rcases hu'.1.eq_or_lt with e | e
  · have e' : u₀ = u := e
    exact Or.inl ⟨s, hs, by rw [e']; exact ⟨h1, h2⟩⟩
  refine Or.inr ⟨u, hu', ?_⟩
  -- before the earliest front having the point behind there is none
  have key : ∀ r ∈ Icc a b, ∀ {O : Set (ℝ × ℝ)}, IsOpen O → Γ u r ∈ O →
      (∀ v ∈ Icc u₀ u₁, Γ v r ∈ O → x.1 ≤ (Γ v r).1 ∧ x.2 ≤ (Γ v r).2) → False := by
    intro r hr O hO hur himp
    have : (𝓝[Ico u₀ u] u).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico e.ne]
      exact ⟨e.le, le_rfl⟩
    have ht : ContinuousWithinAt (fun v => Γ v r) (Ico u₀ u) u :=
      (hc (u, r) ⟨hu', hr⟩).comp (f := fun v => ((v, r) : ℝ × ℝ))
        (continuous_id.prodMk continuous_const).continuousWithinAt
        fun v hv => ⟨⟨hv.1, hv.2.le.trans hu'.2⟩, hr⟩
    obtain ⟨v, hv, hvO⟩ := ((eventually_mem_nhdsWithin (s := Ico u₀ u)).and
      (ht.eventually (hO.mem_nhds hur))).exists
    have hv' : v ∈ Icc u₀ u₁ := ⟨hv.1, hv.2.le.trans hu'.2⟩
    exact hv.2.not_ge (hmin (show (v, r) ∈ _ from ⟨⟨hv', hr⟩, himp v hv' hvO⟩))
  have hnot : ∀ r ∈ Icc a b, (Γ u r).1 ≤ x.1 ∨ (Γ u r).2 ≤ x.2 := fun r hr => by
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    exact key r hr (isOpen_Ioi.prod isOpen_Ioi)
      (show Γ u r ∈ Ioi x.1 ×ˢ Ioi x.2 from hcon) fun v _ h => ⟨le_of_lt h.1, le_of_lt h.2⟩
  have hab : a ≤ b := hs.1.trans hs.2
  have hleft : (Γ u a).1 ≤ x.1 := not_lt.1 fun h =>
    key a ⟨le_rfl, hab⟩ (isOpen_Ioi.preimage continuous_fst) (show Γ u a ∈ Prod.fst ⁻¹' Ioi x.1 from h)
      fun v hv h' => ⟨le_of_lt h', htop v hv⟩
  have hdown : (Γ u b).2 ≤ x.2 := not_lt.1 fun h =>
    key b ⟨hab, le_rfl⟩ (isOpen_Ioi.preimage continuous_snd) (show Γ u b ∈ Prod.snd ⁻¹' Ioi x.2 from h)
      fun v hv h' => ⟨hend v hv, le_of_lt h'⟩
  have hf : ContinuousOn (fun r => (Γ u r).1) (Icc a b) :=
    (hc.comp (continuousOn_const.prodMk continuousOn_id) fun r hr => ⟨hu', hr⟩).fst
  have hg : ContinuousOn (fun r => (Γ u r).2) (Icc a b) :=
    (hc.comp (continuousOn_const.prodMk continuousOn_id) fun r hr => ⟨hu', hr⟩).snd
  rcases h1.eq_or_lt with e1 | e1
  · rcases h2.eq_or_lt with e2 | e2
    · exact ⟨s, hs, Prod.ext e1.symm e2.symm⟩
    have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc hs.1 le_rfl
    obtain ⟨r, hr, r1, r2⟩ := exists_eq_after hs.2 (hf.mono hsub) (hg.mono hsub)
      ((hfst u hu').mono hsub) e1.symm e2 hdown fun r hr => hnot r (hsub hr)
    exact ⟨r, hsub hr, Prod.ext r1 r2⟩
  · have e2 : (Γ u s).2 = x.2 := le_antisymm ((hnot s hs).resolve_left e1.not_ge) h2
    -- backwards the roles of the coordinates are exchanged
    have hsub : MapsTo (fun r => -r) (Icc (-s) (-a)) (Icc a b) := fun r hr =>
      ⟨by linarith [hr.2], by linarith [hr.1, hs.2]⟩
    obtain ⟨r, hr, r1, r2⟩ := exists_eq_after (f := fun r => (Γ u (-r)).2)
      (g := fun r => (Γ u (-r)).1) (neg_le_neg hs.1)
      (hg.comp continuous_neg.continuousOn hsub) (hf.comp continuous_neg.continuousOn hsub)
      (fun p hp q hq hpq => hsnd u hu' (hsub hq) (hsub hp) (neg_le_neg hpq))
      (by simpa using e2) (by simpa using e1) (by simpa using hleft)
      fun r hr => (hnot (-r) (hsub hr)).symm
    exact ⟨-r, hsub hr, Prod.ext r2 r1⟩

end CapModel

end DiscEmbedding
