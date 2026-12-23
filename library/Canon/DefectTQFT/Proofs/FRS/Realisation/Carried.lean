/-
Replacements of carried networks are carried.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Carry
import Canon.Lemmas.DefectTQFT.FRS.Realisation.InRegion
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Replace.Points

/-!
# Fillings carrying replacements

When fillings carry two drawn networks in the region, one carries the network with a disc of the
one and the rest of the other.

## Main results

* `DefectTQFT.FRS.IsReplacement.exists_isCarried`.
-/

open CategoryTheory MonoidalCategory Set Filter DGGPR
open RibbonGraphB (level)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E G' V' E' : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier}
  {K K' H : Network X} {q : X.carrier} {c : ℝ}

/-- **A replacement of carried networks is carried.** -/
theorem IsReplacement.exists_isCarried
    (h : IsReplacement P G V E disc K G' V' E' disc' K' q c H)
    (hK : K.IsInRegion D) (hK' : K'.IsInRegion D)
    {M M' : DecoratedCobordism DecoratedSurface.empty D.surface} (hM : IsCarried D K M)
    (hM' : IsCarried D K' M') : ∃ N, IsCarried D H N := by
  obtain ⟨-, e, he, hf, -⟩ := id hM
  obtain ⟨-, e', he', hf', -⟩ := id hM'
  obtain ⟨U, hU, hfr, -, -, hag, -⟩ := h.band
  have hH := h.isInRegion hK hK'
  set O := P.openReach c (disc q).openPart with hO
  have hout := h.splice.agreeOn_out (h := D.height) h.coupon_right
  have hin := h.splice.agreeOn_in (h := D.height) h.coupon_left
  have hdeep : ∀ x ∈ closure O, 1 / 2 ≤ P.depth x := fun x hx =>
    P.le_depth_of_mem_reach (P.closure_openReach_openPart_subset h.half_lt.le _ hx)
  have hfix : Network.AgreeOn D.height H K' P.fixedPart :=
    h.agree_fixedPart.trans h.drawn'.agree.symm
  have hzones : P.zones ⊆ P.fixedPart := fun x hx => Or.inr hx
  have hagree : Network.AgreeOn D.height H K' (closure O \ P.zones)ᶜ :=
    Network.AgreeOn.of_inter_of_sdiff (O := P.zones) (hfix.mono fun x hx => hzones hx.2)
      (hout.mono fun x hx hxO => hx.1 ⟨subset_closure hxO, hx.2⟩)
  have hfree : ∀ b, H.graph.IsFree b → (H.strand b.1 (level b.2)).1 ∉ closure O \ P.zones := by
    intro b hb hmem
    obtain ⟨U', -, -, hs, hs', -, -⟩ := h.band
    have hfp : (H.strand b.1 (level b.2)).1 ∈ P.fixedPart := by
      rcases h.splice.isFree_source hs hs' hb with ⟨-, ρ, hf, e⟩ | ⟨-, ρ, hf, e⟩
      · rw [e]
        exact h.drawn.free_end (ρ, b.2) hf
      · rw [e]
        exact h.drawn'.free_end (ρ, b.2) hf
    rcases hfp with hd | hz
    · exact absurd (hdeep _ hmem.1) (not_le.2 hd)
    · exact hmem.2 hz
  refine exists_isCarried_of_agreeOn hM' (isClosed_closure.sdiff
      (isOpen_iUnion fun b => (P.zone b).isOpen_openPart)) hagree (fun r s hs => hH.le hs)
    (fun r s hs hne => hH.lt hs hne) (fun b hb => ⟨hfree b hb, hH.free_end b hb⟩)
    (fun m hm hmem => ?_) fun r s hs hmem => ?_
  · rcases D.marks_over m hm with ⟨b, hb⟩ | ⟨b, hb⟩
    · refine hmem.2 (mem_iUnion.2 ⟨b, ?_⟩)
      rw [← hb, ← P.zone_centre b]
      exact (P.zone b).centrePt_mem_openPart
    · have h0 := (P.isCollar.1.eq_zero_iff _).2 (X.bdryPt_boundary b)
      rw [hb] at h0
      linarith [hdeep _ hmem.1]
  · have hne : ∀ b, H.graph.IsFree (r, b) → s ≠ level b := fun b hb e =>
      hfree (r, b) hb (e ▸ hmem)
    have hlt := hH.lt hs hne
    by_cases hsO : (H.strand r s).1 ∈ O
    · exact hasSmoothFramingAt_of_subset he hf h.isOpen_region hsO
        (fun z hz hzO => ((Set.ext_iff.1 hin.1 z).1 ⟨hz, hzO⟩).1) hs hlt
    · have hsU : (H.strand r s).1 ∈ U := by
        refine hfr ?_
        rw [h.isOpen_region.frontier_eq]
        exact ⟨hmem.1, hsO⟩
      refine hasSmoothFramingAt_of_subset he' hf' hU hsU (fun z hz hzU => ?_) hs hlt
      by_cases hzO : z.1.1 ∈ O
      · exact ((Set.ext_iff.1 hag.1 z).1 ⟨((Set.ext_iff.1 hin.1 z).1 ⟨hz, hzO⟩).1, hzU⟩).1
      · exact ((Set.ext_iff.1 hout.1 z).1 ⟨hz, hzO⟩).1

end DefectTQFT.FRS

end
