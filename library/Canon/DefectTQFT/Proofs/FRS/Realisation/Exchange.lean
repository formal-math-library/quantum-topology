/-
Replacing the content of one small disc of a drawn network keeps its vector.
-/
import Canon.DefectTQFT.Proofs.FRS.Realisation.BoundaryMove
import Canon.DefectTQFT.Proofs.FRS.Realisation.BulkExchange

/-!
# Exchange

Replacing the content of a small disc keeps the vector: at inner points by the invariance in
discs, at boundary points by that in half discs and at bulk insertions by that in annuli.

## Main results

* `DefectTQFT.FRS.IsReplacement.haveEqualVectors_of_boundary`: the disc of a boundary point.
* `DefectTQFT.FRS.canExchange`: replacements keep vectors, given the three invariances.
-/

open CategoryTheory MonoidalCategory Set Filter Metric DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {Z : RTTheory k θ d}
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E G' V' E' : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier}
  {K K' H : Network X} {q : X.carrier} {c : ℝ}

/-- **The content of the disc of a boundary point may be exchanged.** -/
theorem IsReplacement.haveEqualVectors_of_boundary (hhalf : IsHalfDiscInvariant Z P)
    (h : IsReplacement P G V E disc K G' V' E' disc' K' q c H)
    (hi : q ∉ (𝓡∂ 2).interior X.carrier) (hb : ∀ b, X.bulkPt b ≠ q)
    (hK : K.IsInRegion D) (hK' : K'.IsInRegion D) (hM : ∃ M, IsCarried D K M)
    (hM' : ∃ M, IsCarried D K' M) : HaveEqualVectors Z.map Z.unit D H K' := by
  obtain ⟨M₀, hM₀⟩ := hM
  obtain ⟨M₁, hM₁⟩ := hM'
  refine ⟨iff_of_true (h.exists_isCarried hK hK' hM₀ hM₁) ⟨M₁, hM₁⟩, fun N N' hN hN' => ?_⟩
  have hH := h.isDrawnAlong
  have hq := h.mem_union'
  have hbd : q ∈ (𝓡∂ 2).boundary X.carrier := by
    rwa [← ModelWithCorners.compl_interior]
  have hW : (disc' q).centre 0 = 0 := (disc' q).isBoundaryPoint_centrePt_iff.1
    (by rw [h.drawn'.centre q hq]; exact hbd)
  refine hhalf (disc' q) hW (by rw [h.drawn'.centre q hq]; exact h.drawn'.marks_centre q hq) H K'
    (hH.isHalfDiscPart_disc hq hb) (h.drawn'.isHalfDiscPart_disc hq hb)
    (by rw [h.disc_eq]; exact h.agreeOn_compl) ?_ N N' hN hN'
  have hlink : ∀ {N : Network X}, IsDrawnAlong P G' V' E' disc' N →
      ∀ a ∈ P.push ⁻¹' N.trace ∩ (disc' q).carrier, ∀ b ∈ P.push ⁻¹' N.trace ∩ (disc' q).carrier,
      Net.Linked (P.push ⁻¹' N.trace) (disc' q) a b := fun {N} hN a ha b hb' => by
    have hz : Disjoint (disc' q).carrier P.zones := disjoint_iUnion_right.2 fun b =>
      (hN.disjoint_zone_disc hq (hb b)).symm.mono_right (P.zone b).openPart_subset_carrier
    have hconn := hN.isPreconnected_preimage_disc hq
    rw [hz.sdiff_eq_left] at hconn
    exact hconn.subset_connectedComponentIn ha Subset.rfl hb'
  have hto : ∀ p ∈ P.push ⁻¹' H.trace ∩ (disc' q).rim, p ∈ P.push ⁻¹' K'.trace := fun p hp =>
    (h.push_mem_trace_iff' fun ho => (mem_ball.1 ho.2).ne
      (mem_sphere.1 (h.disc_eq ▸ hp.2).2)).1 hp.1
  exact fun a ha b hb' => iff_of_true
    (hlink hH a ⟨ha.1, (disc' q).rim_subset_carrier ha.2⟩ b
      ⟨hb'.1, (disc' q).rim_subset_carrier hb'.2⟩)
    (hlink h.drawn' a ⟨hto a ha, (disc' q).rim_subset_carrier ha.2⟩ b
      ⟨hto b hb', (disc' q).rim_subset_carrier hb'.2⟩)

/-- **Replacing the content of a disc keeps the vector**, given the invariances in discs, half
discs and annuli. -/
theorem canExchange (hdisc : IsDiscInvariant Z.map Z.unit D) (hhalf : IsHalfDiscInvariant Z P)
    (hann : IsAnnulusInvariant Z P) (hdraw : CanDraw P) : CanExchange Z P := by
  intro G V E disc K G' V' E' disc' K' q c H h hG hK hK' hKc hK'c
  by_cases hb : ∃ b, X.bulkPt b = q
  · obtain ⟨b, rfl⟩ := hb
    obtain ⟨M₀, hM₀⟩ := hKc
    obtain ⟨M₁, hM₁⟩ := hK'c
    refine h.drawn'.haveEqualVectors_of_agree_mark hann hdraw hG hK' ⟨M₁, hM₁⟩ h.isDrawnAlong
      (h.isInRegion hK hK') (h.exists_isCarried hK hK' hM₀ hM₁) b ?_
    rw [h.disc_eq]
    exact h.agreeOn_compl
  push Not at hb
  by_cases hi : q ∈ (𝓡∂ 2).interior X.carrier
  · exact h.haveEqualVectors_of_interior hdisc hi hb hK hK' hKc hK'c
  · exact h.haveEqualVectors_of_boundary hhalf hi hb hK hK' hKc hK'c

end DefectTQFT.FRS

end
