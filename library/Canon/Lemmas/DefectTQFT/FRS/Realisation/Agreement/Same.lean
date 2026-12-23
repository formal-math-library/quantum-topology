/-
Two networks drawn along one divided net.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Agreement.Point
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Exists

/-!
# Two drawings of one divided net

Each part of a divided net off the discs reaches the rim of a disc of a vertex or of an edge, so
the directions of the ribbons on it are given by the division: two drawings along one divided net
with the same discs agree outside the regions over the discs.

## Main results

* `DefectTQFT.FRS.IsDrawnAlong.exists_rim_of_off`: parts of a divided net off the discs reach
  their rims.
* `DefectTQFT.FRS.IsDrawnAlong.agreeOn_outside`: drawings along nets equal outside an open set.
* `DefectTQFT.FRS.IsDrawnAlong.agreeOn_off_discs`: two drawings agree off the discs.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E G' V' E' : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier}
  {K K' : Network X}

namespace IsDrawnAlong

/-- From every inner point of the net off the discs the net runs off the discs to a rim. -/
theorem exists_rim_of_off (hK : IsDrawnAlong P G V E disc K) {x : X.carrier}
    (hx : ∀ q ∈ V ∪ E, x ∉ (disc q).openPart) (hxG : x ∈ G)
    (hxI : x ∈ (𝓡∂ 2).interior X.carrier) :
    ∃ S, IsPreconnected S ∧ x ∈ S ∧ S ⊆ G ∧ (∀ z ∈ S, ∀ q ∈ V ∪ E, z ∉ (disc q).openPart) ∧
      ∃ q ∈ V ∪ E, ∃ p ∈ S, p ∈ (disc q).rim := by
  set F := G \ ⋃ q ∈ V ∪ E, (disc q).openPart with hF
  have hFoff : ∀ z ∈ F, ∀ q ∈ V ∪ E, z ∉ (disc q).openPart := fun z hz q hq h =>
    hz.2 (mem_iUnion₂.2 ⟨q, hq, h⟩)
  have hxF : x ∈ F := ⟨hxG, fun h => by
    obtain ⟨q, hq, h'⟩ := mem_iUnion₂.1 h
    exact hx q hq h'⟩
  set S := connectedComponentIn F x with hS
  refine ⟨S, isPreconnected_connectedComponentIn, mem_connectedComponentIn hxF,
    fun z hz => (connectedComponentIn_subset F x hz).1,
    fun z hz => hFoff z (connectedComponentIn_subset F x hz), ?_⟩
  by_contra hno
  push Not at hno
  -- without rims the part is open in the net
  have hopen : ∀ z ∈ S, ∃ U, IsOpen U ∧ z ∈ U ∧ G ∩ U ⊆ S := fun z hz => by
    have hzF := connectedComponentIn_subset F x hz
    have hout : ∀ q ∈ V ∪ E, z ∉ (disc q).carrier := fun q hq h =>
      hno q hq z hz (((disc q).openPart_union_rim.symm ▸ h).resolve_left (hFoff z hzF q hq))
    have hzV : z ∉ V := fun h => hout z (Or.inl h)
      ((disc z).openPart_subset_carrier (hK.mem_openPart (Or.inl h)))
    obtain ⟨W, t, rfl, hstar⟩ := hK.division.straight z ⟨hzF.1, hzV⟩
    have hev : ∀ᶠ y in 𝓝 W.centrePt, ∀ q ∈ V ∪ E, y ∉ (disc q).carrier :=
      ((hK.division.finite.union hK.division.finite').eventually_all).2 fun q hq =>
        (disc q).isClosed_carrier.isOpen_compl.mem_nhds (hout q hq)
    obtain ⟨r, hr, hrW, hsub⟩ := W.exists_shrink_subset hev
    have hc := (hstar.shrink hr hrW).isConnected_inter_carrier.isPreconnected
    refine ⟨(W.shrink r hr hrW).openPart, (W.shrink r hr hrW).isOpen_openPart,
      (W.shrink r hr hrW).centrePt_mem_openPart, fun y hy => ?_⟩
    rw [hS, connectedComponentIn_eq hz]
    refine hc.subset_connectedComponentIn (F := F)
      ⟨hzF.1, (W.shrink r hr hrW).openPart_subset_carrier
        (W.shrink r hr hrW).centrePt_mem_openPart⟩ (fun w hw => ⟨hw.1, fun h => ?_⟩)
      ⟨hy.1, (W.shrink r hr hrW).openPart_subset_carrier hy.2⟩
    obtain ⟨q, hq, h'⟩ := mem_iUnion₂.1 h
    exact hsub r hr hrW le_rfl hw.2 q hq ((disc q).openPart_subset_carrier h')
  choose! U hUo hUm hUsub using hopen
  -- so it is a whole part between the division points
  have hxD : x ∈ G \ (V ∪ E) := ⟨hxG, fun h => hx x h (hK.mem_openPart h)⟩
  set T := connectedComponentIn (G \ (V ∪ E)) x with hT
  have hclosed : G ∩ closure S ⊆ S := fun y hy => by
    have hyF : y ∈ F := ⟨hy.1, fun h => by
      obtain ⟨q, hq, h'⟩ := mem_iUnion₂.1 h
      obtain ⟨w, hw, hwS⟩ := mem_closure_iff.1 hy.2 _ (disc q).isOpen_openPart h'
      exact hFoff w (connectedComponentIn_subset F x hwS) q hq hw⟩
    refine (IsPreconnected.subset_connectedComponentIn
      (isPreconnected_connectedComponentIn.subset_closure (subset_insert y S) ?_)
      (mem_insert_of_mem y (mem_connectedComponentIn hxF)) ?_) (mem_insert y S)
    · exact insert_subset hy.2 subset_closure
    · exact insert_subset hyF (connectedComponentIn_subset F x)
  have hTS : T ⊆ S := by
    intro y hy
    by_contra hyS
    have hyG : y ∈ G := (connectedComponentIn_subset _ x hy).1
    obtain ⟨w, hwT, hw, hw'⟩ :=
      (isPreconnected_connectedComponentIn (F := G \ (V ∪ E)) (x := x))
      (⋃ z ∈ S, U z) (closure S)ᶜ (isOpen_biUnion hUo) isClosed_closure.isOpen_compl
      (fun w hw => by
        by_cases hwS : w ∈ closure S
        · have := hclosed ⟨(connectedComponentIn_subset _ x hw).1, hwS⟩
          exact Or.inl (mem_iUnion₂.2 ⟨w, this, hUm w this⟩)
        · exact Or.inr hwS)
      ⟨x, mem_connectedComponentIn hxD,
        mem_iUnion₂.2 ⟨x, mem_connectedComponentIn hxF, hUm x (mem_connectedComponentIn hxF)⟩⟩
      ⟨y, hy, fun h => hyS (hclosed ⟨hyG, h⟩)⟩
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 hw
    exact hw' (subset_closure (hUsub z hz ⟨(connectedComponentIn_subset _ x hwT).1, hwz⟩))
  obtain ⟨a, haV, e, -, hcl⟩ := hK.division.segment x hxD hxI
  have ha : a ∈ closure S := closure_mono hTS (hcl ▸ mem_insert a _)
  obtain ⟨w, hw, hwS⟩ :=
    mem_closure_iff.1 ha _ (disc a).isOpen_openPart (hK.mem_openPart (Or.inl haV))
  exact hFoff w (connectedComponentIn_subset F x hwS) a (Or.inl haV) hw

/-- The coupons lie in the regions over the discs. -/
theorem plaque_subset_reach (hK : IsDrawnAlong P G V E disc K) (c : Fin K.graph.coupons) :
    K.plaque c '' RibbonGraphB.unitSquare ⊆ P.reach (⋃ q ∈ V ∪ E, (disc q).openPart) := by
  by_cases hc : K.plaque c '' RibbonGraphB.unitSquare ⊆ P.zones
  · refine hc.trans fun y hy => ?_
    obtain ⟨b, hb⟩ := mem_iUnion.1 hy
    have hb' := (P.zone b).openPart_subset_carrier hb
    exact Or.inl ⟨y, mem_iUnion₂.2 ⟨_, hK.bulkPt_mem_union b, hK.zone_subset b hb'⟩,
      P.push_zone b y hb'⟩
  · obtain ⟨q, hq, hs⟩ := hK.coupon_in_disc c hc
    exact hs.trans (P.reach_mono (subset_biUnion_of_mem (u := fun q => (disc q).openPart) hq))

/-- Over a point of the nets off the open set and the common discs the two drawings agree, if
the part of the net there runs to the rim of a common disc. -/
theorem push_mem_agreedPoints_of_outside (hK : IsDrawnAlong P G V E disc K)
    (hK' : IsDrawnAlong P G' V' E' disc' K') {O : Set X.carrier} {S₀ : Set X.carrier}
    (hcov : ∀ q ∈ V ∪ E, (disc q).openPart ⊆ O ∨ q ∈ S₀)
    (hcov' : ∀ q ∈ V' ∪ E', (disc' q).openPart ⊆ O ∨ q ∈ S₀)
    (hside : ∀ q ∈ S₀, (q ∈ V ∧ q ∈ V') ∨ (q ∈ E ∧ q ∈ E'))
    (hdisc : ∀ q ∈ S₀, disc' q = disc q) (hGG' : ∀ x ∉ O, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G')
    (hrim : ∀ q ∈ S₀, ∀ x ∈ (disc q).rim, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G')
    (hspread : ∀ x ∈ G, x ∉ O → x ∈ (𝓡∂ 2).interior X.carrier →
      (∀ q ∈ S₀, x ∉ (disc q).openPart) →
      ∃ S, IsPreconnected S ∧ x ∈ S ∧ S ⊆ G \ O ∧ (∀ z ∈ S, ∀ q ∈ S₀, z ∉ (disc q).openPart) ∧
        ∃ q ∈ S₀, ∃ p ∈ S, p ∈ (disc q).rim)
    {x : X.carrier} (hxO : x ∉ O) (hx : ∀ q ∈ S₀, x ∉ (disc q).openPart) (hxG : x ∈ G) :
    P.push x ∈ K.agreedPoints K' := by
  have hout : ∀ z ∉ O, (∀ q ∈ S₀, z ∉ (disc q).openPart) →
      z ∉ ⋃ q ∈ V ∪ E, (disc q).openPart := fun z hzO hz h => by
    obtain ⟨q, hq, h⟩ := mem_iUnion₂.1 h
    exact (hcov q hq).elim (fun h' => hzO (h' h)) fun h' => hz q h' h
  have hout' : ∀ z ∉ O, (∀ q ∈ S₀, z ∉ (disc q).openPart) →
      z ∉ ⋃ q ∈ V' ∪ E', (disc' q).openPart := fun z hzO hz h => by
    obtain ⟨q, hq, h⟩ := mem_iUnion₂.1 h
    exact (hcov' q hq).elim (fun h' => hzO (h' h)) fun h' => hz q h' (hdisc q h' ▸ h)
  by_cases hxI : x ∈ (𝓡∂ 2).interior X.carrier
  · obtain ⟨S, hS, hxS, hSG, hSoff, q, hq, p, hpS, hp⟩ := hspread x hxG hxO hxI hx
    obtain ⟨U, hU, hUs⟩ := hK.exists_sameAt_rim hK' (hside q hq) (hdisc q hq) hp (hrim q hq p hp)
    exact interior_subset (hK.agreedPoints_of_isPreconnected hK' hS (fun z hz => (hSG hz).1)
      (fun z hz => hout z (hSG hz).2 (hSoff z hz)) (fun z hz => hout' z (hSG hz).2 (hSoff z hz))
      (fun z hz => hGG' z (hSG hz).2) hpS
      (mem_interior_iff_mem_nhds.2 (mem_of_superset hU fun y hy r v hv e =>
        hUs r v hv (e ▸ hy))) hxS).1
  · rw [← ModelWithCorners.compl_boundary, mem_compl_iff, not_not] at hxI
    exact interior_subset (hK.agreedPoints_of_boundary hK' hxI (hout x hxO hx) (hout' x hxO hx)
      (hGG' x hxO))

/-- Off the regions over the open set and the common discs the strand figure of the one drawing
lies in that of the other. -/
theorem strandFigure_subset_outside (hK : IsDrawnAlong P G V E disc K)
    (hK' : IsDrawnAlong P G' V' E' disc' K') {O : Set X.carrier} {S₀ : Set X.carrier}
    (hcov : ∀ q ∈ V ∪ E, (disc q).openPart ⊆ O ∨ q ∈ S₀)
    (hcov' : ∀ q ∈ V' ∪ E', (disc' q).openPart ⊆ O ∨ q ∈ S₀)
    (hside : ∀ q ∈ S₀, (q ∈ V ∧ q ∈ V') ∨ (q ∈ E ∧ q ∈ E'))
    (hdisc : ∀ q ∈ S₀, disc' q = disc q) (hGG' : ∀ x ∉ O, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G')
    (hrim : ∀ q ∈ S₀, ∀ x ∈ (disc q).rim, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G')
    (hspread : ∀ x ∈ G, x ∉ O → x ∈ (𝓡∂ 2).interior X.carrier →
      (∀ q ∈ S₀, x ∉ (disc q).openPart) →
      ∃ S, IsPreconnected S ∧ x ∈ S ∧ S ⊆ G \ O ∧ (∀ z ∈ S, ∀ q ∈ S₀, z ∉ (disc q).openPart) ∧
        ∃ q ∈ S₀, ∃ p ∈ S, p ∈ (disc q).rim) :
    {z ∈ K.strandFigure D.height | z.1.1 ∈ (P.reach (O ∪ ⋃ q ∈ S₀, (disc q).openPart))ᶜ} ⊆
      {z ∈ K'.strandFigure D.height | z.1.1 ∈ (P.reach (O ∪ ⋃ q ∈ S₀, (disc q).openPart))ᶜ} := by
  rintro z ⟨hz, hout⟩
  refine ⟨?_, hout⟩
  rcases lt_or_ge (P.depth z.1.1) (1 / 2) with h | h
  · exact ((Set.ext_iff.1 (hK.agree.trans hK'.agree.symm).1 z).1 ⟨hz, Or.inl h⟩).1
  have hin : ∀ q ∈ V ∪ E, (disc q).openPart ⊆ O ∪ ⋃ p ∈ S₀, (disc p).openPart := fun q hq =>
    (hcov q hq).elim (fun h => h.trans subset_union_left)
      fun h => (subset_biUnion_of_mem (u := fun p => (disc p).openPart) h).trans subset_union_right
  obtain ⟨r, s, hs, ht, a, ha, b, hb, c, rfl⟩ := hz
  rcases lt_or_ge (P.depth (K.strand r s).1) 1 with h1 | h1
  · obtain ⟨i, -, hi⟩ := hK.strand_leg hs h h1
    exact absurd (Or.inr ⟨h, h1, hin _ (hK.bdryPt_mem_union i)
      (hi.symm ▸ hK.mem_openPart (hK.bdryPt_mem_union i))⟩) hout
  · obtain ⟨x, hx⟩ : (K.strand r s).1 ∈ range P.push := by rw [P.range_push]; exact h1
    have hnot : x ∉ O ∪ ⋃ q ∈ S₀, (disc q).openPart := fun h' => hout (Or.inl ⟨x, h', hx⟩)
    have hxG : x ∈ G :=
      (hK.eventually_trace_iff fun q hq h' => hnot (hin q hq h')).self_of_nhds.1
        (Or.inr (mem_iUnion.2 ⟨r, s, hs, hx.symm⟩))
    obtain ⟨ρ, w, hw, hsame, hcol⟩ := hK.push_mem_agreedPoints_of_outside hK' hcov hcov' hside
      hdisc hGG' hrim hspread (fun h' => hnot (Or.inl h'))
      (fun q hq h' => hnot (Or.inr (mem_iUnion₂.2 ⟨q, hq, h'⟩))) hxG r s hs hx.symm
    exact Network.mem_strandFigure_of_sameAt hw hsame hcol.symm ht ha hb

/-- **Two drawings along nets equal outside an open set**, with common small discs there, agree
off the regions over it and the discs. -/
theorem agreeOn_outside (hK : IsDrawnAlong P G V E disc K)
    (hK' : IsDrawnAlong P G' V' E' disc' K') {O : Set X.carrier} {S₀ : Set X.carrier}
    (hcov : ∀ q ∈ V ∪ E, (disc q).openPart ⊆ O ∨ q ∈ S₀)
    (hcov' : ∀ q ∈ V' ∪ E', (disc' q).openPart ⊆ O ∨ q ∈ S₀)
    (hside : ∀ q ∈ S₀, (q ∈ V ∧ q ∈ V') ∨ (q ∈ E ∧ q ∈ E'))
    (hdisc : ∀ q ∈ S₀, disc' q = disc q) (hGG' : ∀ x ∉ O, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G')
    (hrim : ∀ q ∈ S₀, ∀ x ∈ (disc q).rim, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G')
    (hspread : ∀ x ∈ G, x ∉ O → x ∈ (𝓡∂ 2).interior X.carrier →
      (∀ q ∈ S₀, x ∉ (disc q).openPart) →
      ∃ S, IsPreconnected S ∧ x ∈ S ∧ S ⊆ G \ O ∧ (∀ z ∈ S, ∀ q ∈ S₀, z ∉ (disc q).openPart) ∧
        ∃ q ∈ S₀, ∃ p ∈ S, p ∈ (disc q).rim) :
    Network.AgreeOn D.height K K' (P.reach (O ∪ ⋃ q ∈ S₀, (disc q).openPart))ᶜ := by
  have he : (⋃ q ∈ S₀, (disc' q).openPart) = ⋃ q ∈ S₀, (disc q).openPart :=
    iUnion₂_congr fun q hq => by rw [hdisc q hq]
  have hd : ∀ q ∈ S₀, disc q = disc' q := fun q hq => (hdisc q hq).symm
  refine ⟨Subset.antisymm (hK.strandFigure_subset_outside hK' hcov hcov' hside hdisc hGG' hrim
    hspread) ?_, ?_⟩
  · have := hK'.strandFigure_subset_outside hK hcov' hcov
      (fun q hq => (hside q hq).imp And.symm And.symm) hd
      (fun x hx => (hGG' x hx).mono fun _ h => h.symm)
      (fun q hq x hx => (hrim q hq x (hdisc q hq ▸ hx)).mono fun _ h => h.symm)
      fun x hxG hxO hxI hx => by
        obtain ⟨S, hS, hxS, hSG, hSoff, q, hq, p, hpS, hp⟩ :=
          hspread x ((hGG' x hxO).self_of_nhds.2 hxG) hxO hxI fun q hq => hdisc q hq ▸ hx q hq
        exact ⟨S, hS, hxS, fun z hz => ⟨(hGG' z (hSG hz).2).self_of_nhds.1 (hSG hz).1, (hSG hz).2⟩,
          fun z hz q hq => (hdisc q hq).symm ▸ hSoff z hz q hq, q, hq, p, hpS,
          (hdisc q hq).symm ▸ hp⟩
    rwa [he] at this
  · have hempty : ∀ {N : Network X} {T : Set X.carrier}, (∀ c,
          N.plaque c '' RibbonGraphB.unitSquare ⊆ P.reach T) →
        T ⊆ O ∪ ⋃ q ∈ S₀, (disc q).openPart →
        {w ∈ N.couponFigure |
          ∃ q, (w.1 q).1 ∈ (P.reach (O ∪ ⋃ q ∈ S₀, (disc q).openPart))ᶜ} = ∅ := fun hN hT => by
      refine eq_empty_of_forall_notMem ?_
      rintro w ⟨⟨c, -, hsame⟩, q, hq⟩
      obtain ⟨σ, hσ, -⟩ := id hsame
      rw [hσ] at hq
      exact hq (P.reach_mono hT (hN c (mem_image_of_mem _ (σ q).2)))
    rw [hempty hK.plaque_subset_reach (iUnion₂_subset fun q hq => (hcov q hq).elim
        (fun h => h.trans subset_union_left) fun h =>
          (subset_biUnion_of_mem (u := fun p => (disc p).openPart) h).trans subset_union_right),
      hempty hK'.plaque_subset_reach (iUnion₂_subset fun q hq => (hcov' q hq).elim
        (fun h => h.trans subset_union_left) fun h => hdisc q h ▸
          (subset_biUnion_of_mem (u := fun p => (disc p).openPart) h).trans subset_union_right)]

/-- **Two drawings of one divided net with the same discs agree off the discs.** -/
theorem agreeOn_off_discs (hK : IsDrawnAlong P G V E disc K)
    (hK' : IsDrawnAlong P G V E disc' K') (hd : ∀ q ∈ V ∪ E, disc' q = disc q) :
    Network.AgreeOn D.height K K' (P.reach (⋃ q ∈ V ∪ E, (disc q).openPart))ᶜ := by
  have := hK.agreeOn_outside hK' (O := ∅) (S₀ := V ∪ E) (fun q hq => Or.inr hq)
    (fun q hq => Or.inr hq) (fun q hq => hq.imp (fun h => ⟨h, h⟩) fun h => ⟨h, h⟩) hd
    (fun _ _ => Eventually.of_forall fun _ => Iff.rfl)
    (fun _ _ _ _ => Eventually.of_forall fun _ => Iff.rfl) fun x hxG _ hxI hx => by
      obtain ⟨S, hS, hxS, hSG, hSoff, hrest⟩ := hK.exists_rim_of_off hx hxG hxI
      exact ⟨S, hS, hxS, fun z hz => ⟨hSG hz, notMem_empty z⟩, hSoff, hrest⟩
  rwa [empty_union] at this

end IsDrawnAlong

end DefectTQFT.FRS

end
