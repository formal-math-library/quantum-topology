/-
Placing the ends in positive position away from the circle at depth one.
-/
import Canon.Bridge.Proofs.Skein.Marked.Collar.Clear
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.LinkSpan
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeMotion
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.EdgeChartInside

/-!
# Moving ends without touching the circle at depth one

An end slides to any point of its edge inside a thin chart along the edge, which avoids the circle
at depth one and the other edges.  So a link gets its ends to distinct points in positive order
without any change over the circle.

## Main results

* `Skein.MarkedBridge.exists_moveEnd`
* `Skein.MarkedBridge.exists_isIsotopic_positivelyOrdered`
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}

/-- One end slides along its edge, nothing changes over the circle at depth one. -/
theorem exists_moveEnd (hπ : IsBoundaryStrip S π) {T : Tangle S.punctured} (hT : IsClear π T)
    (q : T.End) (hm : HasMarkedCircle (T.endPoint q).proj.1) {y : S.punctured}
    (hy : SameBoundaryEdge (T.endPoint q).proj.1 y) :
    ∃ (T' : Tangle S.punctured) (e : T.End ≃ T'.End),
      (∀ σ : T.End → ℤˣ, StatedTangle.IsIsotopic ⟨T, σ⟩ ⟨T', σ ∘ e.symm⟩) ∧
      IsClear π T' ∧ overInner π T' = overInner π T ∧
      (∀ p, (T'.endPoint (e p)).height = (T.endPoint p).height) ∧
      (T'.endPoint (e q)).proj.1 = y ∧
      ∀ p, p ≠ q → (T'.endPoint (e p)).proj.1 = (T.endPoint p).proj.1 := by
  classical
  set x := (T.endPoint q).proj.1
  set h₀ := (T.endPoint q).height
  have hxb : (𝓡∂ 2).IsBoundaryPoint x := T.isTangleBand.end_boundary q.1 q.2
  -- a chart on the edge off the circle and the other ends at this height
  obtain ⟨ψ₀, hψ₀, hr₀⟩ := exists_edgeChart_finite (o := S.puncturedOrientation) hxb
    (finite_singleton y) (by simpa using hy)
  obtain ⟨a₀, ha₀⟩ := hψ₀.eq_edgePoint hxb (hr₀ (mem_insert _ _))
  obtain ⟨b₀, hb₀⟩ := hψ₀.eq_edgePoint hy.symm.mem_boundary (hr₀ (mem_insert_of_mem _ rfl))
  set K : Set S.punctured := (fun v => ψ₀ (edgePoint v)) '' uIcc a₀ b₀
  set P : Set S.punctured :=
    (fun p => (T.endPoint p).proj.1) '' {p | p ≠ q ∧ (T.endPoint p).height = h₀}
  set W : Set S.punctured := ((Subtype.val : S.punctured → S.carrier) ⁻¹' innerCircle π ∪ P)ᶜ
  have hW : IsOpen W := ((hπ.isClosed_innerCircle.preimage continuous_subtype_val).union
    ((toFinite _).image fun p : T.End => (T.endPoint p).proj.1).isClosed).isOpen_compl
  have hKedge : ∀ z ∈ K, SameBoundaryEdge x z := by
    rintro _ ⟨v, -, rfl⟩
    rw [← ha₀]
    exact hψ₀.sameBoundaryEdge_edgePoint a₀ v
  have hKW : K ⊆ W := fun z hz => by
    rintro (hz' | ⟨p, ⟨hne, hh⟩, hpz⟩)
    · exact hπ.notMem_innerCircle
        (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 (hKedge z hz).symm.mem_boundary)
        hz'
    · refine T.isTangleBand.heights_ne p q hne ?_ hh
      show SameBoundaryEdge (T.endPoint p).proj.1 x
      rw [show (T.endPoint p).proj.1 = z from hpz]
      exact (hKedge z hz).symm
  have hψc : Continuous fun v => ψ₀ (edgePoint v) := hψ₀.1.continuous.comp continuous_edgePoint
  obtain ⟨ψ, hψ, hKψ, hψW⟩ := exists_edgeChart_inside (x := x) hxb hm
    (isCompact_uIcc.image hψc) (isPreconnected_uIcc.image _ hψc.continuousOn)
    ⟨a₀, left_mem_uIcc, ha₀⟩ hKedge hW hKW
  obtain ⟨a, ha⟩ := hψ.eq_edgePoint hxb (hKψ ⟨a₀, left_mem_uIcc, ha₀⟩)
  obtain ⟨b, hb⟩ := hψ.eq_edgePoint hy.symm.mem_boundary (hKψ ⟨b₀, right_mem_uIcc, hb₀⟩)
  -- the layered motion at the height of the end
  obtain ⟨f, hf, hfpos, ⟨R, hR⟩, hfa⟩ := exists_deriv_pos_interpolation ({()} : Finset Unit)
    (fun _ => a) (fun _ => b) (fun _ _ _ _ h => absurd h (lt_irrefl _)) fun _ _ _ _ _ => rfl
  obtain ⟨Φ, hΦ, h0, ⟨C, hCψ, hC, hΦout⟩, hΦv⟩ := exists_family_chartEdge hψ hf hfpos hR
  obtain ⟨ρ, hρ, hρv⟩ := exists_contDiff_eventuallyEq_const
    (finite_range fun p : T.End => (T.endPoint p).height) (fun h => if h = h₀ then 1 else 0)
  have hlayer : ∀ p : T.End, IsLayerPoint Φ ρ (T.endPoint p).proj := fun p => .inl <| by
    have := hρv _ (mem_range_self p)
    exact this.mono fun u hu => hu.trans this.self_of_nhds.symm
  set T' := layerTangle hΦ hρ h0 T hlayer
  have hfix : ∀ z : S.punctured, z ∉ W → ∀ s, Φ s z = z := fun z hz s =>
    hΦout s z fun hc => hz (by obtain ⟨v, hv⟩ := hCψ hc; exact hv ▸ hψW (mem_range_self v))
  have hfixC : ∀ (w : S.punctured × ℝ), ((layerMap Φ ρ w).1 : S.carrier) ∈ innerCircle π →
      layerMap Φ ρ w = w := fun w hw => by
    have hW' : (layerMap Φ ρ w).1 ∉ W := fun h => h (.inl hw)
    have : Φ (ρ w.2) (layerMap Φ ρ w).1 = Φ (ρ w.2) w.1 := hfix _ hW' _
    exact Prod.ext ((Φ (ρ w.2)).injective this) rfl
  have himage : T'.image = layerMap Φ ρ '' T.image := by
    simp only [T', Tangle.image, Tangle.support, layerTangle, image_union, image_iUnion,
      ← range_comp, image_image]
    rfl
  have hinner : overInner π T' = overInner π T := by
    ext z
    simp only [overInner, himage, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      exact ⟨(hfixC w hz).symm ▸ hw, hz⟩
    · rintro ⟨hz, hz'⟩
      exact ⟨⟨z, hz, Prod.ext (hfix _ (fun h => h (.inl hz')) _) rfl⟩, hz'⟩
  refine ⟨T', Equiv.refl _, fun σ => isIsotopic_layerTangle hΦ hρ h0 T hlayer σ,
    ⟨hinner ▸ hT.finite, hinner ▸ hT.injOn, fun i t h => hT.loop_notMem i t ?_,
      fun i t ht h => ?_⟩, hinner, fun p => rfl, ?_, fun p hp => ?_⟩
  · exact (hfixC (T.loop i t).proj h) ▸ h
  · have hA : ((T.arc i t).proj.1 : S.carrier) ∈ innerCircle π := hfixC (T.arc i t).proj h ▸ h
    have hnC : (T.arc i t).proj.1 ∉ C := fun hc => by
      obtain ⟨v, hv⟩ := hCψ hc
      exact (hv ▸ hψW (mem_range_self v)) (.inl hA)
    have hev : (fun u => (T'.arc i u).proj.1) =ᶠ[𝓝[Icc 0 1] t] fun u => (T.arc i u).proj.1 := by
      filter_upwards [((T.contMDiffOn_arcShadow i t ht).continuousWithinAt).eventually_mem
        (hC.isClosed.isOpen_compl.mem_nhds hnC)] with u hu
      exact hΦout _ _ hu
    intro h'
    refine hT.immersed i t ht hA ?_
    rw [shadowVelocity] at h' ⊢
    rwa [hev.mfderivWithin_eq (hΦout _ _ hnC)] at h'
  · show Φ (ρ h₀) x = y
    rw [(hρv h₀ (mem_range_self q)).self_of_nhds, if_pos rfl, ← ha, hΦv,
      hfa () (Finset.mem_singleton_self _), hb]
  · show Φ (ρ (T.endPoint p).height) (T.endPoint p).proj.1 = _
    rw [(hρv _ (mem_range_self p)).self_of_nhds]
    split_ifs with hh
    · exact hfix _ (fun h => h (.inr ⟨p, ⟨hp, hh⟩, rfl⟩)) _
    · exact h0 _

/-- **Ends in positive position.** A link that passes the circle at depth one clearly is isotopic
to one that does so in the same points, with ends at distinct points in positive order and as many
on the boundary circle. -/
theorem exists_isIsotopic_positivelyOrdered (hπ : IsBoundaryStrip S π)
    {α : StatedTangle S.punctured} (hα : S.IsLink α) (hc : IsClear π α.toTangle) :
    ∃ β : StatedTangle S.punctured, α.IsIsotopic β ∧ IsClear π β.toTangle ∧
      overInner π β.toTangle = overInner π α.toTangle ∧ β.toTangle.IsPositivelyOrdered ∧
      Injective (fun p : β.End => (β.endPoint p).proj.1) ∧
      {p : β.End | ((β.endPoint p).proj.1 : S.carrier) ∈ outerCircle π}.ncard =
        {p : α.End | ((α.endPoint p).proj.1 : S.carrier) ∈ outerCircle π}.ncard := by
  classical
  obtain ⟨β₀, hiso₀, hpos₀, hinj₀⟩ := hα.exists_isPositivelyOrdered
  obtain ⟨f, hfedge, hfabove⟩ := hiso₀.toTangle.sameEndCounts.exists_endEquiv
  set y : α.End → S.punctured := fun p => (β₀.endPoint (f p)).proj.1
  -- move the ends to their targets one by one
  suffices key : ∀ s : Finset α.End, ∃ (T : Tangle S.punctured) (e : α.End ≃ T.End),
      α.IsIsotopic ⟨T, α.state ∘ e.symm⟩ ∧ IsClear π T ∧
      overInner π T = overInner π α.toTangle ∧
      (∀ p, (T.endPoint (e p)).height = (α.endPoint p).height) ∧
      ∀ p, (T.endPoint (e p)).proj.1 = if p ∈ s then y p else (α.endPoint p).proj.1 by
    obtain ⟨T, e, hiso, hclear, hinner, hh, hpos⟩ := key Finset.univ
    have hp' : ∀ p, (T.endPoint (e p)).proj.1 = y p := fun p =>
      (hpos p).trans (if_pos (Finset.mem_univ p))
    refine ⟨⟨T, α.state ∘ e.symm⟩, hiso, hclear, hinner, ?_, ?_, ?_⟩
    · intro u v huv
      obtain ⟨p, rfl⟩ := e.surjective u
      obtain ⟨r, rfl⟩ := e.surjective v
      rw [hp', hp'] at huv
      rw [hh, hh]
      have hlt := hpos₀ (f p) (f r) huv
      have hne : p ≠ r := fun h => lt_irrefl _ (h ▸ hlt)
      have hs : SameBoundaryEdge (α.endPoint p).proj.1 (α.endPoint r).proj.1 :=
        (hfedge p).trans ((sameBoundaryEdge_of_boundaryPrecedes huv).trans (hfedge r).symm)
      rcases lt_or_gt_of_ne (α.isTangleBand.heights_ne p r hne hs) with h | h
      · exact h
      · exact absurd (hfabove r p ⟨hs.symm, h⟩).2 hlt.not_gt
    · intro u v huv
      obtain ⟨p, rfl⟩ := e.surjective u
      obtain ⟨r, rfl⟩ := e.surjective v
      simp only [hp'] at huv
      rw [f.injective (hinj₀ huv)]
    · refine (ncard_congr (fun p _ => e p) (fun p hp => ?_) (fun p r _ _ h => e.injective h)
        fun u hu => ?_).symm
      · show ((T.endPoint (e p)).proj.1 : S.carrier) ∈ outerCircle π
        rw [hp', hπ.mem_outerCircle_iff_of_sameBoundaryEdge (hfedge p)]
        exact hp
      · obtain ⟨p, rfl⟩ := e.surjective u
        refine ⟨p, ?_, rfl⟩
        have hu' : ((T.endPoint (e p)).proj.1 : S.carrier) ∈ outerCircle π := hu
        rw [hp', hπ.mem_outerCircle_iff_of_sameBoundaryEdge (hfedge p)] at hu'
        exact hu'
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨α.toTangle, Equiv.refl _, .refl _, hc, rfl, fun _ => rfl, fun p => by simp⟩
  | @insert q s hqs ih =>
    obtain ⟨T, e, hiso, hclear, hinner, hh, hpos⟩ := ih
    have hq : (T.endPoint (e q)).proj.1 = (α.endPoint q).proj.1 := by rw [hpos, if_neg hqs]
    obtain ⟨T', e', hiso', hclear', hinner', hh', hq', hoth⟩ := exists_moveEnd hπ hclear (e q)
      (y := y q) (hq ▸ hα.2 q) (hq ▸ hfedge q)
    refine ⟨T', e.trans e', hiso.trans _ _ _ (hiso' (α.state ∘ e.symm)), hclear',
      hinner'.trans hinner, fun p => (hh' (e p)).trans (hh p), fun p => ?_⟩
    rcases eq_or_ne p q with rfl | hp
    · rw [Equiv.trans_apply, hq', if_pos (Finset.mem_insert_self _ _)]
    · rw [Equiv.trans_apply, hoth _ fun h => hp (e.injective h), hpos]
      simp [hp]

end Skein.MarkedBridge
