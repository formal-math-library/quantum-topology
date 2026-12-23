/-
Changes of a net inside one disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Star

/-!
# Moves of nets in a disc

Two nets that agree outside the open disc `D`, cross its circle cleanly, and link the points on
the circle (and the mark at the centre, if any) in the same way inside `D`, differ by a move in
`D`. The value of a network does not change under a move: this is where the symmetric special
Frobenius relations enter.

## Main definitions

* `DefectTQFT.Net.CutsCleanly M G D`, `DefectTQFT.Net.Linked G D a b`,
  `DefectTQFT.Net.IsMove M G G' D`, `DefectTQFT.Net.Related M G G'`: related by moves away from
  the interior marks.

## Main results

* `DefectTQFT.Net.IsMove.of_union`: adding a closed set inside the disc, touching one linked
  piece of the net, is a move.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- A star stays a star in small discs for a set that agrees with the first near the apex. -/
theorem IsStar.congr_nhds {n : ℕ} {G G' : Set X} {D : Disc X} {θ : Fin n → ℝ → ℝ}
    (h : IsStar G D θ) {U : Set X} (hU : U ∈ 𝓝 D.centrePt) (hGG' : G ∩ U = G' ∩ U) :
    ∃ r₀, 0 < r₀ ∧ r₀ ≤ D.radius ∧
      ∀ r (hr : 0 < r) (hle : r ≤ D.radius), r ≤ r₀ → IsStar G' (D.shrink r hr hle) θ := by
  obtain ⟨r₀, hr₀, hr₀D, hsub⟩ := D.exists_shrink_subset hU
  refine ⟨r₀, hr₀, hr₀D, fun r hr hle hrr => ?_⟩
  have h' := h.shrink hr hle
  refine ⟨h'.pos, h'.continuous, h'.smooth, h'.separated, ?_⟩
  rw [← h'.image_eq]
  congr 1
  have hs := hsub r hr hle hrr
  rw [← inter_eq_self_of_subset_right hs, ← inter_assoc, ← inter_assoc, hGG']

/-- The circle of the disc meets the net in finitely many points, none of them a mark, at each of
which the net is two rays, one going out of the disc and one going into it. -/
structure CutsCleanly (M G : Set X) (D : Disc X) : Prop where
  finite : (G ∩ D.rim).Finite
  notMem_marks : ∀ p ∈ G ∩ D.rim, p ∉ M
  crossing : ∀ p ∈ G ∩ D.rim, ∃ (E : Disc X) (θ : Fin 2 → ℝ → ℝ), E.chart = D.chart ∧
    E.centrePt = p ∧ IsStar G E θ ∧
    0 < ⟪dir (θ 0 0), D.coord p - D.centre⟫ ∧ ⟪dir (θ 1 0), D.coord p - D.centre⟫ < 0

/-- Clean cuts only depend on the set near the circle. -/
theorem CutsCleanly.congr {M G G' : Set X} {D : Disc X} (h : CutsCleanly M G D) {U : Set X}
    (hU : IsOpen U) (hrim : D.rim ⊆ U) (hGG' : G ∩ U = G' ∩ U) : CutsCleanly M G' D := by
  have heq : G' ∩ D.rim = G ∩ D.rim := by
    rw [← inter_eq_self_of_subset_right hrim, ← inter_assoc, ← inter_assoc, hGG']
  refine ⟨heq ▸ h.finite, fun p hp => h.notMem_marks p (heq ▸ hp), fun p hp => ?_⟩
  obtain ⟨E, θ, hEc, hEp, hstar, hout, hin⟩ := h.crossing p (heq ▸ hp)
  obtain ⟨r₀, hr₀, hr₀E, hs⟩ :=
    hstar.congr_nhds (hU.mem_nhds (hEp ▸ hrim hp.2)) hGG'
  exact ⟨E.shrink r₀ hr₀ hr₀E, θ, hEc, hEp, hs r₀ hr₀ hr₀E le_rfl, hout, hin⟩

/-- The points `a` and `b` of the disc are linked by the net inside the closed disc. -/
def Linked (G : Set X) (D : Disc X) (a b : X) : Prop :=
  b ∈ connectedComponentIn (G ∩ D.carrier) a

/-- Being linked is symmetric. -/
theorem Linked.symm {G : Set X} {D : Disc X} {a b : X} (h : Linked G D a b) :
    Linked G D b a := by
  have ha : a ∈ G ∩ D.carrier := connectedComponentIn_nonempty_iff.1 ⟨b, h⟩
  rw [Linked, ← connectedComponentIn_eq h]
  exact mem_connectedComponentIn ha

/-- Being linked is transitive. -/
theorem Linked.trans {G : Set X} {D : Disc X} {a b c : X} (h : Linked G D a b)
    (h' : Linked G D b c) : Linked G D a c := by
  rwa [Linked, connectedComponentIn_eq h]

/-- More net links more points. -/
theorem Linked.mono {G G' : Set X} {D : Disc X} {a b : X} (h : Linked G D a b) (hG : G ⊆ G') :
    Linked G' D a b :=
  connectedComponentIn_mono a (inter_subset_inter_left _ hG) h

/-- A net and another one differ by a move in the disc: they agree outside its open part, cross
its circle cleanly, the disc has at most its centre as a mark, every point of either net in the
disc is linked to the circle, and the two link the points on the circle and the mark alike. -/
structure IsMove (M G G' : Set X) (D : Disc X) : Prop where
  left : IsNet G
  right : IsNet G'
  agree : G \ D.openPart = G' \ D.openPart
  marks : M ∩ D.carrier ⊆ {D.centrePt}
  marks_subset_left : M ⊆ G
  marks_subset_right : M ⊆ G'
  cuts_left : CutsCleanly M G D
  cuts_right : CutsCleanly M G' D
  linked_left : ∀ x ∈ G ∩ D.carrier, ∃ p ∈ G ∩ D.rim, Linked G D x p
  linked_right : ∀ x ∈ G' ∩ D.carrier, ∃ p ∈ G' ∩ D.rim, Linked G' D x p
  linked_iff : ∀ a ∈ (G ∩ D.rim) ∪ (M ∩ D.carrier), ∀ b ∈ (G ∩ D.rim) ∪ (M ∩ D.carrier),
    Linked G D a b ↔ Linked G' D a b

/-- Nets related by moves in discs that hold no interior mark. -/
def Related (M : Set X) : Set X → Set X → Prop :=
  Relation.EqvGen fun G G' => ∃ D : Disc X, IsMove M G G' D ∧
    M ∩ D.carrier ⊆ (𝓡∂ 2).boundary X

/-- A net meets a circle in the same points after a move. -/
theorem IsMove.inter_rim {M G G' : Set X} {D : Disc X} (h : IsMove M G G' D) :
    G ∩ D.rim = G' ∩ D.rim := by
  have hrim : Disjoint D.rim D.openPart := by
    rw [disjoint_left]
    rintro x ⟨-, hx⟩ ⟨-, hx'⟩
    exact (mem_ball.1 hx').ne (mem_sphere.1 hx)
  have key : ∀ S : Set X, S ∩ D.rim = (S \ D.openPart) ∩ D.rim := fun S => by
    ext x
    exact ⟨fun hx => ⟨⟨hx.1, hrim.notMem_of_mem_left hx.2⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
  rw [key G, key G', h.agree]

/-- **Linking after an addition.** If every point of the net in the disc is linked to the circle
and the points of the net on a closed set are linked to each other, then adding the set links no
new points of the net. -/
theorem linked_of_union [T2Space X] {M G A : Set X} {D : Disc X} (hG : IsClosed G)
    (hAc : IsClosed A) (hcut : CutsCleanly M G D)
    (hlink : ∀ x ∈ G ∩ D.carrier, ∃ p ∈ G ∩ D.rim, Linked G D x p)
    (hAA : ∀ x ∈ G ∩ A, ∀ y ∈ G ∩ A, Linked G D x y) {a b : X} (ha : a ∈ G ∩ D.carrier)
    (hb : b ∈ G ∩ D.carrier) (hab : Linked (G ∪ A) D a b) : Linked G D a b := by
  -- the components of the smaller net in the disc are finitely many
  have hfin : (connectedComponentIn (G ∩ D.carrier) '' (G ∩ D.carrier)).Finite := by
    refine (hcut.finite.image (connectedComponentIn (G ∩ D.carrier))).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp, hxp⟩ := hlink x hx
    exact ⟨p, hp, (connectedComponentIn_eq hxp).symm⟩
  have hclosed : ∀ x, IsClosed (connectedComponentIn (G ∩ D.carrier) x) := by
    intro x
    by_cases hx : x ∈ G ∩ D.carrier
    · rw [connectedComponentIn_eq_image hx]
      exact (hG.inter D.isClosed_carrier).isClosedEmbedding_subtypeVal.isClosedMap _
        isClosed_connectedComponent
    · rw [connectedComponentIn_eq_empty hx]
      exact isClosed_empty
  by_contra hne
  -- one of the two is not linked to the added set
  wlog haq : ∀ q ∈ G ∩ A, ¬ Linked G D q a generalizing a b with H
  · push Not at haq
    obtain ⟨q, hq, hqa⟩ := haq
    refine H hb ha hab.symm (fun h => hne h.symm) fun q' hq' hq'b => ?_
    exact hne ((hqa.symm.trans (hAA q hq q' hq')).trans hq'b)
  set C := connectedComponentIn (G ∩ D.carrier) a with hC
  have hCA : Disjoint C A := disjoint_left.2 fun x hx hxA =>
    haq x ⟨(connectedComponentIn_subset _ _ hx).1, hxA⟩ (Linked.symm hx)
  set R := (⋃₀ ((connectedComponentIn (G ∩ D.carrier) '' (G ∩ D.carrier)) \ {C})) ∪ A with hR
  have hRc : IsClosed R := by
    rw [hR, sUnion_eq_biUnion]
    refine ((hfin.subset sdiff_subset).isClosed_biUnion ?_).union hAc
    rintro _ ⟨⟨x, -, rfl⟩, -⟩
    exact hclosed x
  have hcover : (G ∪ A) ∩ D.carrier ⊆ C ∪ R := by
    rintro x ⟨hx | hx, hxD⟩
    · by_cases hxC : connectedComponentIn (G ∩ D.carrier) x = C
      · exact Or.inl (hxC ▸ mem_connectedComponentIn ⟨hx, hxD⟩)
      · exact Or.inr (Or.inl ⟨_, ⟨⟨x, ⟨hx, hxD⟩, rfl⟩, hxC⟩,
          mem_connectedComponentIn ⟨hx, hxD⟩⟩)
    · exact Or.inr (Or.inr hx)
  have hdisj : Disjoint C R := by
    refine disjoint_left.2 fun x hxC hxR => ?_
    rcases hxR with ⟨s, ⟨⟨y, hy, rfl⟩, hys⟩, hxs⟩ | hxA
    · exact hys ((connectedComponentIn_eq hxs).trans (connectedComponentIn_eq hxC).symm)
    · exact hCA.notMem_of_mem_left hxC hxA
  have hsub : connectedComponentIn ((G ∪ A) ∩ D.carrier) a ⊆ C := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
      C R (hclosed a) hRc ((connectedComponentIn_subset _ _).trans hcover)
      (by rw [disjoint_iff_inter_eq_empty.1 hdisj, inter_empty]) with h | h
    · exact h
    · exact absurd (h (mem_connectedComponentIn ⟨Or.inl ha.1, ha.2⟩))
        (hdisj.notMem_of_mem_left (mem_connectedComponentIn ha))
  exact hne (hsub hab)

/-- **Adding a set inside the disc.** If in the net and in the larger one every point of the disc
is linked to the circle, and the points of the net on the added closed set are linked to each
other, then adding the set is a move. -/
theorem IsMove.of_union [T2Space X] {M G A : Set X} {D : Disc X} (hG : IsNet G)
    (hGA : IsNet (G ∪ A)) (hA : A ⊆ D.openPart) (hAc : IsClosed A)
    (hM : M ∩ D.carrier ⊆ {D.centrePt}) (hMG : M ⊆ G) (hcut : CutsCleanly M G D)
    (hlink : ∀ x ∈ G ∩ D.carrier, ∃ p ∈ G ∩ D.rim, Linked G D x p)
    (hlink' : ∀ x ∈ (G ∪ A) ∩ D.carrier, ∃ p ∈ (G ∪ A) ∩ D.rim, Linked (G ∪ A) D x p)
    (hAA : ∀ x ∈ G ∩ A, ∀ y ∈ G ∩ A, Linked G D x y) :
    IsMove M G (G ∪ A) D := by
  have hrimA : D.rim ⊆ Aᶜ := fun x hx hxA => (mem_ball.1 (hA hxA).2).ne (mem_sphere.1 hx.2)
  have hGU : G ∩ Aᶜ = (G ∪ A) ∩ Aᶜ := by
    rw [union_inter_distrib_right, inter_compl_self, union_empty]
  have hkey := fun a ha b hb => linked_of_union (a := a) (b := b) hG.isClosed hAc hcut hlink hAA ha hb
  refine ⟨hG, hGA, ?_, hM, hMG, hMG.trans subset_union_left, hcut,
    hcut.congr hAc.isOpen_compl hrimA hGU, hlink, hlink', fun a ha b hb => ⟨?_, ?_⟩⟩
  · rw [union_sdiff_distrib, sdiff_eq_empty.2 hA, union_empty]
  · exact fun h => h.mono subset_union_left
  · have hin : ∀ c ∈ (G ∩ D.rim) ∪ (M ∩ D.carrier), c ∈ G ∩ D.carrier := by
      rintro c (hc | hc)
      exacts [⟨hc.1, D.rim_subset_carrier hc.2⟩, ⟨hMG hc.1, hc.2⟩]
    exact hkey a (hin a ha) b (hin b hb)

end

end DefectTQFT.Net
