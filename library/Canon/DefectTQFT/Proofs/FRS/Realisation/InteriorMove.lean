/-
Drawings which agree outside an interior disc have equal vectors.
-/
import Canon.DefectTQFT.Proofs.FRS.Realisation.Local

/-!
# Moves in interior discs

## Main results

* `DefectTQFT.FRS.IsDrawnAlong.haveEqualVectors_of_agree`: two carried drawings which agree
  outside the region over an interior disc without bulk insertions, along nets that link its rim
  alike, have equal vectors.
-/

open CategoryTheory MonoidalCategory Set Filter DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.IsDrawnAlong

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {Z : RTTheory k θ d}
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X} {P : Model D}
  {G V E G' V' E' : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier}
  {K K' H : Network X}

/-- Near the rim of a disc which contains or misses each small disc the pushed net is drawn. -/
theorem eventually_trace_iff_of_rim (hK : IsDrawnAlong P G V E disc K) {W : Net.Disc X.carrier}
    (hsep : ∀ q ∈ V ∪ E, (disc q).carrier ⊆ W.openPart ∨ Disjoint (disc q).carrier W.carrier)
    {x : X.carrier} (hx : x ∈ W.rim) : ∀ᶠ y in 𝓝 x, P.push y ∈ K.trace ↔ y ∈ G := by
  have hx' : ∀ q ∈ V ∪ E, x ∉ (disc q).carrier := fun q hq h => (hsep q hq).elim
    (fun h' => (Metric.mem_ball.1 (h' h).2).ne (Metric.mem_sphere.1 hx.2))
    fun h' => disjoint_left.1 h' h (W.rim_subset_carrier hx)
  filter_upwards [((hK.division.finite.union hK.division.finite').eventually_all).2 fun q hq =>
    (disc q).isClosed_carrier.isOpen_compl.mem_nhds (hx' q hq)] with y hy
  refine hK.trace_eq y fun h => ?_
  obtain ⟨q, hq, h⟩ := mem_iUnion₂.1 h
  exact hy q hq ((disc q).openPart_subset_carrier h)

/-- Near the rim of such a disc pushed trace and net cut it alike, so the one cleanly if the other
does. -/
theorem cutsCleanly_preimage (hK : IsDrawnAlong P G V E disc K) {W : Net.Disc X.carrier}
    (hsep : ∀ q ∈ V ∪ E, (disc q).carrier ⊆ W.openPart ∨ Disjoint (disc q).carrier W.carrier)
    {M : Set X.carrier} (hcut : Net.CutsCleanly M G W) :
    Net.CutsCleanly M (P.push ⁻¹' K.trace) W :=
  hcut.congr (U := interior {y | P.push y ∈ K.trace ↔ y ∈ G}) isOpen_interior
    (fun _ hx => mem_interior_iff_mem_nhds.2 (hK.eventually_trace_iff_of_rim hsep hx))
    (Set.ext fun _ => and_congr_left fun hy => (interior_subset hy).symm)

/-- **Drawings which agree outside an interior disc have equal vectors**, if their nets cut it
cleanly and link its rim alike and it has no bulk insertion. -/
theorem haveEqualVectors_of_agree (hdisc : IsDiscInvariant Z.map Z.unit D)
    (hK : IsDrawnAlong P G V E disc K) (hKc : ∃ M, IsCarried D K M)
    (hH : IsDrawnAlong P G' V' E' disc' H) (hHc : ∃ M, IsCarried D H M)
    (W : Net.Disc X.carrier) (hW : W.carrier ⊆ (𝓡∂ 2).interior X.carrier)
    (hbulk : ∀ b, Disjoint (disc (X.bulkPt b)).carrier W.carrier)
    (hbulk' : ∀ b, Disjoint (disc' (X.bulkPt b)).carrier W.carrier)
    (hs : ∀ q ∈ V ∪ E, (disc q).carrier ⊆ W.openPart ∨ Disjoint (disc q).carrier W.carrier)
    (hs' : ∀ q ∈ V' ∪ E', (disc' q).carrier ⊆ W.openPart ∨ Disjoint (disc' q).carrier W.carrier)
    (hag : Network.AgreeOn D.height K H (P.reach W.openPart)ᶜ)
    (hrim : ∀ x ∈ W.rim, x ∈ G → x ∈ G')
    (hcut : Net.CutsCleanly ∅ G W) (hcut' : Net.CutsCleanly ∅ G' W)
    (hlink : ∀ x ∈ G ∩ W.carrier, ∃ p ∈ G ∩ W.rim, Net.Linked G W x p)
    (hlink' : ∀ x ∈ G' ∩ W.carrier, ∃ p ∈ G' ∩ W.rim, Net.Linked G' W x p)
    (hiff : ∀ a ∈ G ∩ W.rim, ∀ b ∈ G ∩ W.rim, Net.Linked G W a b ↔ Net.Linked G' W a b) :
    HaveEqualVectors Z.map Z.unit D K H := by
  refine ⟨iff_of_true hKc hHc, fun M M' hM hM' => ?_⟩
  obtain ⟨W', hcentre, -, hcarr, hopen, hrim', -, -, -, hsrc, hcoord⟩ := P.exists_pushedDisc hW
  have hpart : ∀ {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier} {N : Network X},
      IsDrawnAlong P G V E disc N → (∀ b, Disjoint (disc (X.bulkPt b)).carrier W.carrier) →
      (∀ q ∈ V ∪ E, (disc q).carrier ⊆ W.openPart ∨ Disjoint (disc q).carrier W.carrier) →
      Net.CutsCleanly ∅ G W → (∀ x ∈ G ∩ W.carrier, ∃ p ∈ G ∩ W.rim, Net.Linked G W x p) →
      IsDiscPart N W' ∧ ∀ a ∈ G ∩ W.rim, ∀ b ∈ G ∩ W.rim,
        (Net.Linked N.trace W' (P.push a) (P.push b) ↔ Net.Linked G W a b) := by
    intro G V E disc N hN hb hsp hc hl
    have hmark : ∀ b, X.bulkPt b ∉ W.carrier := fun b h => disjoint_left.1 (hb b)
      ((disc _).openPart_subset_carrier (hN.mem_openPart (hN.bulkPt_mem_union b))) h
    obtain ⟨h1, h2⟩ := hN.linked_iff W hmark hsp hl
    refine ⟨hN.isDiscPart hW hcentre hcarr hopen hrim' hsrc hcoord
      (fun q hq => (hsp q hq).imp (fun h => (disc q).openPart_subset_carrier.trans h)
        fun h => h.mono_left (disc q).openPart_subset_carrier) hb hc
      (fun x hx => hN.eventually_trace_iff_of_rim hsp hx) fun x hx => ?_, fun a ha b hb' => ?_⟩
    · obtain ⟨p, hp, hxp⟩ := h1 x hx
      exact ⟨p, ⟨(connectedComponentIn_subset _ _ hxp).1, hp.2⟩, hxp⟩
    · rw [Net.linked_image_iff P.isClosedEmbedding_push.isEmbedding hcarr]
      exact h2 a ha b hb'
  obtain ⟨hKp, hKl⟩ := hpart hK hbulk hs hcut hlink
  obtain ⟨hHp, hHl⟩ := hpart hH hbulk' hs' hcut' hlink'
  have hreach : P.reach W.openPart ⊆ W'.openPart := by
    rintro x (hx | ⟨-, h1, h2⟩)
    · exact hopen.symm ▸ hx
    · have := hW (W.openPart_subset_carrier h2)
      rw [← ModelWithCorners.compl_boundary] at this
      exact absurd (P.proj_mem_boundary h1.le) this
  refine hdisc W' ?_ K H hKp hHp (hag.mono (compl_subset_compl.2 hreach)) ?_ M M' hM hM'
  · rw [hcarr]
    rintro _ ⟨x, hx, rfl⟩
    exact P.push_mem_interior (hW hx)
  have hpre : ∀ a ∈ K.trace ∩ W'.rim, ∃ x ∈ G ∩ W.rim, P.push x = a := by
    rintro a ⟨hT, ha⟩
    obtain ⟨x, hx, rfl⟩ := hrim' ▸ ha
    exact ⟨x, ⟨(hK.eventually_trace_iff_of_rim hs hx).self_of_nhds.1 hT, hx⟩, rfl⟩
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := hpre a ha
  obtain ⟨y, hy, rfl⟩ := hpre b hb
  have hto : ∀ z ∈ G ∩ W.rim, z ∈ G' ∩ W.rim := fun z hz => ⟨hrim z hz.2 hz.1, hz.2⟩
  rw [hKl x hx y hy, hHl x (hto x hx) y (hto y hy)]
  exact hiff x hx y hy

end DefectTQFT.FRS.IsDrawnAlong

end
