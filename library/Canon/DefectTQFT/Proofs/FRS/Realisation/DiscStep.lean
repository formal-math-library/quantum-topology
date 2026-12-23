/-
The content of one small disc of a drawn network may be exchanged.
-/
import Canon.DefectTQFT.Proofs.FRS.Realisation.Carried
import Canon.Lemmas.DefectTQFT.FRS.Realisation.DiscPart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Replace.Agree
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Replace.Drawn

/-!
# Exchanging the content of a disc

Vectors are kept when the content of the small disc of an inner point is replaced, given the
invariance in an interior disc.

## Main definitions

* `DefectTQFT.FRS.IsDiscInvariant map unit D`: networks in an interior disc with the same linking
  have equal vectors.

## Main results

* `DefectTQFT.FRS.IsReplacement.haveEqualVectors_of_interior`.
-/

open CategoryTheory MonoidalCategory Set DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {obj : DecoratedSurface C → ModuleCat.{v} k}
  (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
  (unit : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty)

/-- Two carried networks which agree outside an interior disc, are disc parts in it and link the
rim alike have equal vectors. -/
def IsDiscInvariant (D : Double X) : Prop :=
  ∀ (W : Net.Disc X.carrier), W.carrier ⊆ (𝓡∂ 2).interior X.carrier →
    ∀ N N' : Network X, IsDiscPart N W → IsDiscPart N' W →
      Network.AgreeOn D.height N N' W.openPartᶜ →
      (∀ a ∈ N.trace ∩ W.rim, ∀ b ∈ N.trace ∩ W.rim,
        Net.Linked N.trace W a b ↔ Net.Linked N'.trace W a b) →
      ∀ M M', IsCarried D N M → IsCarried D N' M' →
        fillingVector map unit M = fillingVector map unit M'

variable {map unit} {D : Double X} {P : Model D} {G V E G' V' E' : Set X.carrier}
  {disc disc' : X.carrier → Net.Disc X.carrier} {K K' H : Network X} {q : X.carrier} {c : ℝ}

/-- In the small disc of a point which is no bulk insertion all rim points of the network are
linked. -/
theorem IsDrawnAlong.linked_pushedDisc {G V E : Set X.carrier}
    {disc : X.carrier → Net.Disc X.carrier} {K : Network X} (hK : IsDrawnAlong P G V E disc K)
    {q : X.carrier} (hq : q ∈ V ∪ E) (hb : ∀ b, X.bulkPt b ≠ q) {W : Net.Disc X.carrier}
    (hcarr : W.carrier = P.push '' (disc q).carrier) {a b : X.carrier}
    (ha : a ∈ K.trace ∩ W.carrier) (hb' : b ∈ K.trace ∩ W.carrier) :
    Net.Linked K.trace W a b := by
  obtain ⟨haT, x, hx, rfl⟩ := (hcarr ▸ ha : a ∈ K.trace ∩ P.push '' (disc q).carrier)
  obtain ⟨hbT, y, hy, rfl⟩ := (hcarr ▸ hb' : b ∈ K.trace ∩ P.push '' (disc q).carrier)
  refine Net.linked_image P.continuous_push hcarr ?_
  have hz : Disjoint (disc q).carrier P.zones := disjoint_iUnion_right.2 fun b =>
    ((hK.apart _ (hK.bulkPt_mem_union b) q hq (hb b)).symm).mono_right
      ((P.zone b).openPart_subset_carrier.trans
        ((hK.zone_subset b).trans (disc _).openPart_subset_carrier))
  have hconn := hK.isPreconnected_preimage_disc hq
  rw [hz.sdiff_eq_left] at hconn
  exact hconn.subset_connectedComponentIn ⟨haT, hx⟩ Subset.rfl ⟨hbT, hy⟩

/-- **The content of the disc of an inner point may be exchanged.** -/
theorem IsReplacement.haveEqualVectors_of_interior (hdisc : IsDiscInvariant map unit D)
    (h : IsReplacement P G V E disc K G' V' E' disc' K' q c H)
    (hi : q ∈ (𝓡∂ 2).interior X.carrier) (hb : ∀ b, X.bulkPt b ≠ q)
    (hK : K.IsInRegion D) (hK' : K'.IsInRegion D) (hM : ∃ M, IsCarried D K M)
    (hM' : ∃ M, IsCarried D K' M) : HaveEqualVectors map unit D H K' := by
  obtain ⟨M₀, hM₀⟩ := hM
  obtain ⟨M₁, hM₁⟩ := hM'
  refine ⟨iff_of_true (h.exists_isCarried hK hK' hM₀ hM₁) ⟨M₁, hM₁⟩, fun N N' hN hN' => ?_⟩
  have hint : (disc q).carrier ⊆ (𝓡∂ 2).interior X.carrier := h.drawn.inner q h.mem_union hi
  obtain ⟨W, hcentre, -, hcarr, hopen, hrim, -, -, -, hsrc, hcoord⟩ := P.exists_pushedDisc hint
  have hd := h.disc_eq
  have hKd := h.isDrawnAlong
  have hH : IsDiscPart H W := hKd.isDiscPart_disc h.mem_union' hi hb (by rw [hd]; exact hcentre)
    (by rw [hd]; exact hcarr) (by rw [hd]; exact hopen) (by rw [hd]; exact hrim)
    (by rw [hd]; exact hsrc) (by rw [hd]; exact hcoord)
  have hK'' : IsDiscPart K' W := h.drawn'.isDiscPart_disc h.mem_union' hi hb
    (by rw [hd]; exact hcentre) (by rw [hd]; exact hcarr) (by rw [hd]; exact hopen)
    (by rw [hd]; exact hrim) (by rw [hd]; exact hsrc) (by rw [hd]; exact hcoord)
  have hreach : P.reach (disc q).openPart ⊆ W.openPart := by
    rintro x (hx | ⟨-, h1, h2⟩)
    · exact hopen.symm ▸ hx
    · have := hint ((disc q).openPart_subset_carrier h2)
      rw [← ModelWithCorners.compl_boundary] at this
      exact absurd (P.proj_mem_boundary h1.le) this
  refine hdisc W ?_ H K' hH hK'' (h.agreeOn_compl.mono (compl_subset_compl.2 hreach)) ?_ N N' hN hN'
  · rw [hcarr]
    rintro _ ⟨x, hx, rfl⟩
    exact P.push_mem_interior (hint hx)
  intro a ha b hb'
  refine iff_of_true ?_ ?_
  · exact hKd.linked_pushedDisc h.mem_union' hb (hd.symm ▸ hcarr)
      ⟨ha.1, W.rim_subset_carrier ha.2⟩ ⟨hb'.1, W.rim_subset_carrier hb'.2⟩
  · have hto : ∀ p ∈ H.trace ∩ W.rim, p ∈ K'.trace ∩ W.carrier := by
      rintro p ⟨hpT, hp⟩
      refine ⟨?_, W.rim_subset_carrier hp⟩
      obtain ⟨x, hx, rfl⟩ := hrim ▸ hp
      exact (h.push_mem_trace_iff' fun ho =>
        (Metric.mem_ball.1 ho.2).ne (Metric.mem_sphere.1 hx.2)).1 hpT
    exact h.drawn'.linked_pushedDisc h.mem_union' hb (hd.symm ▸ hcarr) (hto a ha) (hto b hb')

end DefectTQFT.FRS

end
