/-
Divisions of two nets which differ inside a disc only.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Subdivide.Choice
import Canon.Lemmas.DefectTQFT.FRS.Net.Outward
import Canon.Lemmas.DefectTQFT.FRS.Net.CutSide
import Canon.Lemmas.DefectTQFT.FRS.Net.Local
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Agreement.Resize

/-!
# Agreeing divisions

Two nets which are equal outside an open disc, cut its circle cleanly and have every point in it
linked to the circle have divisions which are equal outside the closed disc and avoid the circle,
in which every point of the first net outside the open disc is joined outside it to a point of the
division.

## Main results

* `DefectTQFT.FRS.exists_agreeing_divisions`.
-/

open Set Filter Metric Topology Real
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace DefectTQFT

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [T2Space X]

namespace Net

/-- Near a clean crossing the net has points in the open disc. -/
theorem CutsCleanly.frequently_mem_openPart {M G : Set X} {D : Disc X} (h : CutsCleanly M G D)
    {p : X} (hp : p ∈ G ∩ D.rim) : ∃ᶠ y in 𝓝 p, y ∈ G ∩ D.openPart := by
  obtain ⟨E, θ, hEc, rfl, hs, hout, hin⟩ := h.crossing p hp
  obtain ⟨r₀, hr₀, hr₀E, hstar⟩ := exists_star_inward hEc hp.2 hs hout hin
  refine frequently_iff.2 fun {U} hU => ?_
  obtain ⟨r₁, hr₁, hr₁E, hsub⟩ := E.exists_shrink_subset (U := U ∩ ((G ∩ D.rim) \ {E.centrePt})ᶜ)
    (inter_mem hU (h.finite.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)))
  have hr : 0 < min r₀ r₁ := lt_min hr₀ hr₁
  have hle : min r₀ r₁ ≤ E.radius := (min_le_left _ _).trans hr₀E
  obtain ⟨y, hy, hyr⟩ := (hstar _ hr hle (min_le_left _ _)).exists_mem_rim
  obtain ⟨hyU, hyne⟩ := hsub _ hr hle (min_le_right _ _) hy.2
  refine ⟨y, hyU, hy.1.1, ((D.openPart_union_rim.symm ▸ hy.1.2 : y ∈ D.openPart ∪ D.rim)
    |>.resolve_right fun hyD => hyne ⟨⟨hy.1.1, hyD⟩, fun he => ?_⟩)⟩
  have hd := mem_sphere.1 hyr.2
  rw [show y = (E.shrink _ hr hle).centrePt from he, Disc.coord_centrePt, dist_self] at hd
  exact hr.ne hd

variable [IsManifold (𝓡∂ 2) ∞ X] [CompactSpace X]

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- **Outside a clean cut each crossing is joined to a further point.** -/
theorem CutsCleanly.exists_outward_points {M G : Set X} {D : Disc X} (hG : IsClosed G)
    (hM : M.Finite) (hMG : M ⊆ G) (h : CutsCleanly M G D) :
    ∃ R : Set X, R.Finite ∧ R ⊆ G ∧ Disjoint R D.carrier ∧
      ∀ p ∈ G ∩ D.rim, ∃ S, IsCompact S ∧ _root_.IsPreconnected S ∧ p ∈ S ∧
        S ⊆ G \ D.openPart ∧ (S ∩ R).Nonempty := by
  obtain ⟨D₁, retr, hc, hx, hR, -, -, -, -, hr⟩ := h.exists_outer hG hM hMG (lt_add_one D.radius)
  obtain ⟨hcut, hretr, hreach⟩ := hr D₁.radius D₁.radius_pos le_rfl hR.le
  set W := D₁.shrink D₁.radius D₁.radius_pos le_rfl
  have hcd : ∀ y, W.coord y = D.coord y := fun y => by
    show D₁.coord y = _
    rw [Disc.coord, hc]; rfl
  have hne : ∀ y ∈ W.rim, y ∉ D.carrier := fun y hy hyD => by
    have h1 := mem_sphere.1 hy.2
    rw [hcd, show W.centre = D.centre from hx] at h1
    have h2 := mem_closedBall.1 hyD.2
    rw [h1] at h2
    exact hR.not_ge h2
  refine ⟨G ∩ W.rim, hcut.finite, inter_subset_left, disjoint_left.2 fun y hy => hne y hy.2,
    fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hreach p hp
  have hqA : q ∈ G ∩ (W.carrier \ D.openPart) :=
    ⟨hq.1, W.rim_subset_carrier hq.2, fun ho => hne q hq.2 (D.openPart_subset_carrier ho)⟩
  refine ⟨connectedComponentIn (G ∩ (W.carrier \ D.openPart)) q, ?_,
    isPreconnected_connectedComponentIn, (hretr q hqA).2,
    fun y hy => ⟨(connectedComponentIn_subset _ _ hy).1, (connectedComponentIn_subset _ _ hy).2.2⟩,
    q, mem_connectedComponentIn hqA, hq⟩
  have hcl : IsClosed (G ∩ (W.carrier \ D.openPart)) :=
    hG.inter (W.isClosed_carrier.sdiff D.isOpen_openPart)
  rw [connectedComponentIn_eq_image hqA]
  exact (hcl.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent).isCompact

omit [IsManifold (𝓡∂ 2) ∞ X] [CompactSpace X] in
/-- **A segment off a disc is one of every net that agrees outside it.** -/
theorem component_eq_of_disjoint {G V G' V' : Set X} (hV' : V'.Finite) {W : Disc X}
    (hGG' : ∀ x ∉ W.openPart, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G')
    (hVV' : ∀ x ∉ W.carrier, x ∈ V ↔ x ∈ V') (hrim : Disjoint V W.rim)
    (hstraight : ∀ x ∈ G' \ V', ∃ (U : Disc X) (t : ℝ),
      U.centrePt = x ∧ IsStar G' U ![fun _ => t, fun _ => t + π])
    {x : X} (hx : x ∈ G \ V) (hdis : Disjoint (connectedComponentIn (G \ V) x) W.carrier) :
    connectedComponentIn (G' \ V') x = connectedComponentIn (G \ V) x := by
  set σ := connectedComponentIn (G \ V) x
  set σ' := connectedComponentIn (G' \ V') x
  have hin : σ ⊆ G' \ V' := fun y hy => by
    have hyW := disjoint_left.1 hdis hy
    obtain ⟨hyG, hyV⟩ := connectedComponentIn_subset _ _ hy
    exact ⟨(hGG' y fun h => hyW (W.openPart_subset_carrier h)).self_of_nhds.1 hyG,
      fun h => hyV ((hVV' y hyW).2 h)⟩
  have hsub : σ ⊆ σ' := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hx) hin
  -- its closure adds nothing
  have hclo : closure σ ∩ σ' ⊆ σ := by
    rintro y ⟨hy, hy'⟩
    have hyo : y ∉ W.openPart := fun h => by
      obtain ⟨z, hz, hzσ⟩ := mem_closure_iff.1 hy _ W.isOpen_openPart h
      exact disjoint_left.1 hdis hzσ (W.openPart_subset_carrier hz)
    obtain ⟨hyG', hyV'⟩ := connectedComponentIn_subset _ _ hy'
    have hyV : y ∉ V := fun h => by
      by_cases hyW : y ∈ W.carrier
      · exact disjoint_left.1 hrim h
          ((W.openPart_union_rim.symm ▸ hyW : y ∈ W.openPart ∪ W.rim).resolve_left hyo)
      · exact hyV' ((hVV' y hyW).1 h)
    exact (isPreconnected_connectedComponentIn.subset_closure (t := σ ∪ {y})
      subset_union_left (union_subset subset_closure (singleton_subset_iff.2 hy)))
        |>.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hx))
        (union_subset (connectedComponentIn_subset _ _)
          (singleton_subset_iff.2 ⟨(hGG' y hyo).self_of_nhds.2 hyG', hyV⟩)) (Or.inr rfl)
  -- and it is open in the segment of the other net
  have hlines : ∀ y : σ, ∃ U : Disc X, (y : X) ∈ U.openPart ∧
      _root_.IsPreconnected (G ∩ U.carrier) ∧ Disjoint U.carrier W.carrier ∧
        Disjoint U.carrier V := by
    rintro ⟨y, hy⟩
    obtain ⟨U, τ, rfl, hUs, hUV⟩ := exists_line_avoiding hV' hstraight (hin hy)
    obtain ⟨r, hr, hle, hshr⟩ := U.exists_shrink_subset (U := W.carrierᶜ)
      (W.isClosed_carrier.isOpen_compl.mem_nhds (disjoint_left.1 hdis hy))
    have hoff := hshr r hr hle le_rfl
    have heq : G ∩ (U.shrink r hr hle).carrier = G' ∩ (U.shrink r hr hle).carrier := by
      ext v
      exact and_congr_left fun hv => (hGG' v fun h =>
        hoff hv (W.openPart_subset_carrier h)).self_of_nhds
    refine ⟨U.shrink r hr hle, (U.shrink r hr hle).centrePt_mem_openPart,
      heq ▸ (hUs.shrink hr hle).isConnected_inter_carrier.isPreconnected,
      disjoint_left.2 fun v hv => hoff hv,
      disjoint_left.2 fun v hv hvV =>
        disjoint_left.1 hUV (U.carrier_shrink_subset hr hle hv) ((hVV' v (hoff hv)).1 hvV)⟩
  choose U hUy hUc hUW hUV using hlines
  refine (Subset.antisymm hsub fun z hz => ?_).symm
  by_contra hzσ
  obtain ⟨w, hw, hwO, hwσ⟩ := isPreconnected_connectedComponentIn (⋃ y, (U y).openPart)
    (closure σ)ᶜ (isOpen_iUnion fun y => (U y).isOpen_openPart) isClosed_closure.isOpen_compl
    (fun w hw => (em (w ∈ closure σ)).elim
      (fun h => Or.inl (mem_iUnion.2 ⟨⟨w, hclo ⟨h, hw⟩⟩, hUy _⟩)) Or.inr)
    ⟨x, mem_connectedComponentIn (hin (mem_connectedComponentIn hx)),
      mem_iUnion.2 ⟨⟨x, mem_connectedComponentIn hx⟩, hUy _⟩⟩
    ⟨z, hz, fun h => hzσ (hclo ⟨h, hz⟩)⟩
  obtain ⟨⟨y, hy⟩, hwU⟩ := mem_iUnion.1 hwO
  have hwc := (U ⟨y, hy⟩).openPart_subset_carrier hwU
  refine hwσ (subset_closure ?_)
  rw [show σ = connectedComponentIn (G \ V) y from connectedComponentIn_eq hy]
  exact (hUc ⟨y, hy⟩).subset_connectedComponentIn (F := G \ V)
    ⟨(connectedComponentIn_subset _ _ hy).1,
      (U ⟨y, hy⟩).openPart_subset_carrier (hUy ⟨y, hy⟩)⟩
    (fun v hv => ⟨hv.1, disjoint_left.1 (hUV ⟨y, hy⟩) hv.2⟩)
    (show w ∈ G ∩ (U ⟨y, hy⟩).carrier from
      ⟨(hGG' w fun h => disjoint_left.1 (hUW ⟨y, hy⟩) hwc
        (W.openPart_subset_carrier h)).self_of_nhds.2 (connectedComponentIn_subset _ _ hw).1, hwc⟩)

end Net

namespace FRS

open Net

variable [IsManifold (𝓡∂ 2) ∞ X] [CompactSpace X]

/-- **Divisions of two nets which differ inside a disc**, equal outside it, avoiding its circle,
in which the first net outside the open disc is joined outside it to points of the division.  The
points off which the nets are straight are given, off the circle. -/
theorem exists_agreeing_divisions {M G G' : Set X} {W : Disc X} (hM : M.Finite) (hG : IsNet G)
    (hG' : IsNet G') (hMG : M ⊆ G) (hMG' : M ⊆ G') (hcut : CutsCleanly M G W)
    (hcut' : CutsCleanly M G' W) (hGG' : ∀ x ∉ W.openPart, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G')
    (hlink' : ∀ x ∈ G' ∩ W.carrier, ∃ p ∈ G' ∩ W.rim, Linked G' W x p)
    {F F' : Set X} (hF : F.Finite) (hFG : F ⊆ G) (hF' : F'.Finite) (hFG' : F' ⊆ G')
    (hFs : ∀ x ∈ G \ F, ∃ (U : Disc X) (t : ℝ), U.centrePt = x ∧
      IsStar G U ![fun _ => t, fun _ => t + π])
    (hFs' : ∀ x ∈ G' \ F', ∃ (U : Disc X) (t : ℝ), U.centrePt = x ∧
      IsStar G' U ![fun _ => t, fun _ => t + π])
    (hFm : ∀ x ∈ G, (connectedComponentIn G x ∩ F).Nonempty)
    (hFb : ∀ x ∈ (𝓡∂ 2).boundary X, (connectedComponentIn ((𝓡∂ 2).boundary X) x ∩ F).Nonempty)
    (hFr : Disjoint F W.rim) (hFr' : Disjoint F' W.rim) :
    ∃ V E V' E', IsDivision M G V E ∧ IsDivision M G' V' E' ∧ Disjoint (V ∪ E) W.rim ∧
      Disjoint (V' ∪ E') W.rim ∧ (∀ q ∉ W.carrier, (q ∈ V ↔ q ∈ V') ∧ (q ∈ E ↔ q ∈ E')) ∧
      ∀ x ∈ G, x ∉ W.openPart → ∃ S, IsCompact S ∧ _root_.IsPreconnected S ∧ x ∈ S ∧
        S ⊆ G \ W.openPart ∧ (S ∩ V).Nonempty := by
  classical
  obtain ⟨R, hR, hRG, hRW, hRS⟩ := hcut.exists_outward_points hG.isClosed hM hMG
  have hMrim : Disjoint M W.rim := disjoint_left.2 fun m hm hmr =>
    hcut.notMem_marks m ⟨hMG hm, hmr⟩ hm
  set V := M ∪ F ∪ R with hVdef
  set V' := V \ W.carrier ∪ (F' ∩ W.carrier ∪ M ∩ W.carrier ∪
    V ∩ W.carrier ∩ (𝓡∂ 2).boundary X) with hV'def
  have hV : V.Finite := (hM.union hF).union hR
  have hV' : V'.Finite := hV.sdiff.union (((hF'.inter_of_left _).union (hM.inter_of_left _)).union
    ((hV.inter_of_left _).inter_of_left _))
  have hVrim : Disjoint V W.rim := disjoint_union_left.2
    ⟨disjoint_union_left.2 ⟨hMrim, hFr⟩, hRW.mono_right W.rim_subset_carrier⟩
  have hV'rim : Disjoint V' W.rim := by
    refine disjoint_left.2 fun q hq hqr => ?_
    rcases hq with hq | (hq | hq) | hq
    exacts [hq.2 (W.rim_subset_carrier hqr), disjoint_left.1 hFr' hq.1 hqr,
      disjoint_left.1 hMrim hq.1 hqr, disjoint_left.1 hVrim hq.1.1 hqr]
  have hVG : V ⊆ G := union_subset (union_subset hMG hFG) hRG
  have hout : ∀ x ∉ W.openPart, x ∈ G ↔ x ∈ G' := fun x hx => (hGG' x hx).self_of_nhds
  have hV'G : V' ⊆ G' := by
    rintro q (hq | (hq | hq) | hq)
    exacts [(hout q fun h => hq.2 (W.openPart_subset_carrier h)).1 (hVG hq.1), hFG' hq.1,
      hMG' hq.1, hG'.boundary_subset hq.2]
  have hVV' : ∀ q ∉ W.carrier, q ∈ V ↔ q ∈ V' := fun q hq =>
    ⟨fun h => Or.inl ⟨h, hq⟩, fun h => h.elim And.left
      fun h => absurd (h.elim (fun h => h.elim And.right And.right) fun h => h.1.2) hq⟩
  have hsV : ∀ x ∈ G \ V, ∃ (U : Disc X) (t : ℝ), U.centrePt = x ∧
      IsStar G U ![fun _ => t, fun _ => t + π] := fun x hx =>
    hFs x ⟨hx.1, fun h => hx.2 (Or.inl (Or.inr h))⟩
  have hsV' : ∀ x ∈ G' \ V', ∃ (U : Disc X) (t : ℝ), U.centrePt = x ∧
      IsStar G' U ![fun _ => t, fun _ => t + π] := fun x hx => by
    by_cases hxW : x ∈ W.carrier
    · exact hFs' x ⟨hx.1, fun h => hx.2 (Or.inr (Or.inl (Or.inl ⟨h, hxW⟩)))⟩
    have hxo : x ∉ W.openPart := fun h => hxW (W.openPart_subset_carrier h)
    obtain ⟨U, t, rfl, hU⟩ :=
      hsV x ⟨(hout x hxo).2 hx.1, fun h => hx.2 ((hVV' x hxW).1 h)⟩
    obtain ⟨r, hr, hle, hsub⟩ :=
      U.exists_shrink_subset (W.isClosed_carrier.isOpen_compl.mem_nhds hxW)
    have h' := hU.shrink hr hle
    refine ⟨U.shrink r hr hle, t, rfl, h'.pos, h'.continuous, h'.smooth, h'.separated, ?_⟩
    rw [show G' ∩ (U.shrink r hr hle).carrier = G ∩ (U.shrink r hr hle).carrier from Set.ext
      fun v => and_congr_left fun hv => (hout v fun h =>
        hsub r hr hle le_rfl hv (W.openPart_subset_carrier h)).symm]
    exact h'.image_eq
  -- outside the open disc everything is joined to a vertex outside
  have hreach : ∀ x ∈ G, x ∉ W.openPart → ∃ S, IsCompact S ∧ _root_.IsPreconnected S ∧ x ∈ S ∧
      S ⊆ G \ W.openPart ∧ (S ∩ (V \ W.carrier)).Nonempty := by
    intro x hx hxo
    set A := connectedComponentIn G x with hA
    have hAc : IsCompact A := by
      rw [hA, connectedComponentIn_eq_image hx]
      exact (hG.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
        isClosed_connectedComponent).isCompact
    have hAG : A ⊆ G := connectedComponentIn_subset _ _
    by_cases hAW : (A ∩ W.openPart).Nonempty
    · obtain ⟨y, hy⟩ := hAW
      obtain ⟨p, hp, hpW⟩ := Net.exists_mem_connectedComponentIn_sdiff hAc
        isPreconnected_connectedComponentIn W.isOpen_openPart W.isClosed_carrier
        W.openPart_subset_carrier (x := x) (y := y) ⟨mem_connectedComponentIn hx, hxo⟩ hy
      have hpA := connectedComponentIn_subset _ _ hp
      obtain ⟨S, hS, hSp, hpS, hSG, q, hqS, hqR⟩ := hRS p ⟨hAG hpA.1,
        (W.openPart_union_rim.symm ▸ hpW : p ∈ W.openPart ∪ W.rim).resolve_left hpA.2⟩
      refine ⟨connectedComponentIn (A \ W.openPart) x ∪ S, IsCompact.union ?_ hS,
        isPreconnected_connectedComponentIn.union p hp hpS hSp,
        Or.inl (mem_connectedComponentIn ⟨mem_connectedComponentIn hx, hxo⟩), ?_,
        q, Or.inr hqS, Or.inr hqR, disjoint_left.1 hRW hqR⟩
      · rw [connectedComponentIn_eq_image
          (show x ∈ A \ W.openPart from ⟨mem_connectedComponentIn hx, hxo⟩)]
        exact ((hAc.diff W.isOpen_openPart).isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
          isClosed_connectedComponent).isCompact
      · exact union_subset ((connectedComponentIn_subset _ _).trans
          (sdiff_subset_sdiff_left hAG)) hSG
    · obtain ⟨f, hfA, hf⟩ := hFm x hx
      have hAo : ∀ y ∈ A, y ∉ W.openPart := fun y hy h => hAW ⟨y, hy, h⟩
      exact ⟨A, hAc, isPreconnected_connectedComponentIn, mem_connectedComponentIn hx,
        fun y hy => ⟨hAG hy, hAo y hy⟩, f, hfA, Or.inl (Or.inr hf), fun h =>
          disjoint_left.1 hFr hf ((W.openPart_union_rim.symm ▸ h :
            f ∈ W.openPart ∪ W.rim).resolve_left (hAo f hfA))⟩
  have hmeet : ∀ x ∈ G, (connectedComponentIn G x ∩ V).Nonempty := fun x hx =>
    (hFm x hx).mono (inter_subset_inter_right _ fun f hf => Or.inl (Or.inr hf))
  have hmeet' : ∀ x ∈ G', (connectedComponentIn G' x ∩ V').Nonempty := by
    have key : ∀ x ∈ G', x ∉ W.openPart → (connectedComponentIn G' x ∩ V').Nonempty := by
      intro x hx hxo
      obtain ⟨S, -, hSp, hxS, hSG, v, hvS, hv⟩ := hreach x ((hout x hxo).2 hx) hxo
      exact ⟨v, hSp.subset_connectedComponentIn hxS
        (fun y hy => (hout y (hSG hy).2).1 (hSG hy).1) hvS, Or.inl hv⟩
    intro x hx
    by_cases hxo : x ∈ W.openPart
    · obtain ⟨p, hp, hxp⟩ := hlink' x ⟨hx, W.openPart_subset_carrier hxo⟩
      rw [connectedComponentIn_eq (connectedComponentIn_mono _ inter_subset_left hxp)]
      exact key p hp.1 fun h => (mem_ball.1 h.2).ne (mem_sphere.1 hp.2.2)
    · exact key x hx hxo
  have hcirc : ∀ x ∈ (𝓡∂ 2).boundary X,
      (connectedComponentIn ((𝓡∂ 2).boundary X) x ∩ V).Nonempty := fun x hx =>
    (hFb x hx).mono (inter_subset_inter_right _ fun f hf => Or.inl (Or.inr hf))
  have hcirc' : ∀ x ∈ (𝓡∂ 2).boundary X,
      (connectedComponentIn ((𝓡∂ 2).boundary X) x ∩ V').Nonempty := fun x hx => by
    obtain ⟨v, hv, hvV⟩ := hcirc x hx
    refine ⟨v, hv, ?_⟩
    by_cases hvW : v ∈ W.carrier
    · exact Or.inr (Or.inr ⟨⟨hvV, hvW⟩, connectedComponentIn_subset _ _ hv⟩)
    · exact (hVV' v hvW).1 hvV
  -- segments which meet the disc meet its open part
  have hopen : ∀ (H P : Set X), P.Finite → Disjoint P W.rim → CutsCleanly M H W →
      (∀ x ∈ H \ P, ∃ (U : Disc X) (t : ℝ), U.centrePt = x ∧
        IsStar H U ![fun _ => t, fun _ => t + π]) →
      ∀ x ∈ H \ P, (connectedComponentIn (H \ P) x ∩ W.carrier).Nonempty →
        (connectedComponentIn (H \ P) x ∩ W.openPart).Nonempty := by
    rintro H P hP hPr hc hs x hx ⟨p, hp, hpW⟩
    rcases (W.openPart_union_rim.symm ▸ hpW : p ∈ W.openPart ∪ W.rim) with ho | hr
    · exact ⟨p, hp, ho⟩
    have hpH := connectedComponentIn_subset _ _ hp
    obtain ⟨U, t, hUc, hU, hUP⟩ := exists_line_avoiding hP hs hpH
    obtain ⟨y, ⟨hyH, hyo⟩, hyU⟩ := ((hc.frequently_mem_openPart ⟨hpH.1, hr⟩).and_eventually
      (U.isOpen_openPart.mem_nhds (hUc ▸ U.centrePt_mem_openPart))).exists
    refine ⟨y, ?_, hyo⟩
    rw [connectedComponentIn_eq hp]
    exact hU.isConnected_inter_carrier.isPreconnected.subset_connectedComponentIn (F := H \ P)
      (show p ∈ H ∩ U.carrier from
        ⟨hpH.1, hUc ▸ U.openPart_subset_carrier U.centrePt_mem_openPart⟩)
      (fun v hv => ⟨hv.1, fun hvP => disjoint_left.1 hUP hv.2 hvP⟩)
      ⟨hyH, U.openPart_subset_carrier hyU⟩
  -- the edges of the first net
  set 𝒞 : Set (Set X) := {C | ∃ x ∈ G \ V, x ∈ (𝓡∂ 2).interior X ∧
    connectedComponentIn (G \ V) x = C}
  have hpick : ∀ C : 𝒞, ∃ e ∈ (C : Set X),
      ((C : Set X) ∩ W.carrier).Nonempty → e ∈ W.openPart := by
    rintro ⟨C, x, hx, hxi, rfl⟩
    by_cases h : (connectedComponentIn (G \ V) x ∩ W.carrier).Nonempty
    · obtain ⟨e, he, heo⟩ := hopen G V hV hVrim hcut hsV x hx h
      exact ⟨e, he, fun _ => heo⟩
    · exact ⟨x, mem_connectedComponentIn hx, fun h' => absurd h' h⟩
  choose f hf hfo using hpick
  have : Finite 𝒞 := ((finite_segments hG hV hVG hsV hmeet).subset (t := 𝒞) (by
    rintro C ⟨x, hx, -, rfl⟩
    exact mem_image_of_mem _ hx)).to_subtype
  have hfC : ∀ C : 𝒞, connectedComponentIn (G \ V) (f C) = C ∧
      f C ∈ (G \ V) ∩ (𝓡∂ 2).interior X := by
    rintro ⟨C, x, hx, hxi, rfl⟩
    have h := hf ⟨_, x, hx, hxi, rfl⟩
    exact ⟨(connectedComponentIn_eq h).symm, connectedComponentIn_subset _ _ h,
      segment_subset_interior hsV hxi h⟩
  have hdiv : IsDivision M G V (range f) := by
    refine IsDivision.of_choice hG (fun m hm => Or.inl (Or.inl hm)) hV hVG hsV hcirc hmeet
      (finite_range f) (range_subset_iff.2 fun C => (hfC C).2) (fun x hx => ?_)
      fun x hx hxi => ?_
    · rintro _ ⟨⟨C, rfl⟩, hC⟩ _ ⟨⟨C', rfl⟩, hC'⟩
      exact congrArg f (Subtype.ext ((hfC C).1.symm.trans
        (((connectedComponentIn_eq hC).symm.trans (connectedComponentIn_eq hC')).trans (hfC C').1)))
    · exact ⟨_, mem_range_self ⟨_, x, hx, hxi, rfl⟩, hf ⟨_, x, hx, hxi, rfl⟩⟩
  have hfrim : ∀ C, f C ∉ W.rim := fun C hr => (mem_ball.1
    (hfo C ⟨f C, hf C, W.rim_subset_carrier hr⟩).2).ne (mem_sphere.1 hr.2)
  have hsegeq : ∀ x ∈ G' \ V', Disjoint (connectedComponentIn (G' \ V') x) W.carrier →
      connectedComponentIn (G \ V) x = connectedComponentIn (G' \ V') x := fun x hx h =>
    component_eq_of_disjoint hV (fun y hy => (hGG' y hy).mono fun _ hz => hz.symm)
      (fun q hq => (hVV' q hq).symm) hV'rim hsV hx h
  have hne : ∀ e ∈ range f, e ∉ W.carrier → e ∈ G' \ V' ∧
      connectedComponentIn (G' \ V') e = connectedComponentIn (G \ V) e := by
    rintro _ ⟨C, rfl⟩ he
    have hd : Disjoint (connectedComponentIn (G \ V) (f C)) W.carrier :=
      disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun h => he
        (W.openPart_subset_carrier (hfo C ((hfC C).1 ▸ h))))
    exact ⟨⟨(hout _ fun h => he (W.openPart_subset_carrier h)).1 (hfC C).2.1.1,
      fun h => (hfC C).2.1.2 ((hVV' _ he).2 h)⟩,
      component_eq_of_disjoint hV' hGG' hVV' hVrim hsV' (hfC C).2.1 hd⟩
  -- the edges of the second: those outside, and one inside on each further segment
  set E₀ := range f \ W.carrier
  set 𝒟 : Set (Set X) := {C | ∃ x ∈ G' \ V', x ∈ (𝓡∂ 2).interior X ∧
    connectedComponentIn (G' \ V') x = C ∧ (C ∩ W.carrier).Nonempty}
  have hpick' : ∀ C : 𝒟, ∃ e, e ∈ (C : Set X) ∧ e ∈ W.openPart := by
    rintro ⟨C, x, hx, hxi, rfl, h⟩
    exact hopen G' V' hV' hV'rim hcut' hsV' x hx h
  choose g hg hgo using hpick'
  have : Finite 𝒟 := ((finite_segments hG' hV' hV'G hsV' hmeet').subset (t := 𝒟) (by
    rintro C ⟨x, hx, -, rfl, -⟩
    exact mem_image_of_mem _ hx)).to_subtype
  have hgC : ∀ C : 𝒟, connectedComponentIn (G' \ V') (g C) = C ∧
      g C ∈ (G' \ V') ∩ (𝓡∂ 2).interior X ∧ ((C : Set X) ∩ W.carrier).Nonempty := by
    rintro ⟨C, x, hx, hxi, rfl, h⟩
    have h' := hg ⟨_, x, hx, hxi, rfl, h⟩
    exact ⟨(connectedComponentIn_eq h').symm, ⟨connectedComponentIn_subset _ _ h',
      segment_subset_interior hsV' hxi h'⟩, h⟩
  -- an outer edge is on a segment off the disc
  have hE₀ : ∀ e ∈ E₀, Disjoint (connectedComponentIn (G' \ V') e) W.carrier := by
    rintro _ ⟨⟨C, rfl⟩, he⟩
    rw [(hne _ (mem_range_self C) he).2, (hfC C).1]
    exact disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun h =>
      he (W.openPart_subset_carrier (hfo C h)))
  have hdiv' : IsDivision M G' V' (E₀ ∪ range g) := by
    refine IsDivision.of_choice hG' (fun m hm => ?_) hV' hV'G hsV' hcirc' hmeet'
      ((finite_range f).sdiff.union (finite_range g)) ?_ (fun x hx => ?_) fun x hx hxi => ?_
    · by_cases h : m ∈ W.carrier
      · exact Or.inr (Or.inl (Or.inr ⟨hm, h⟩))
      · exact Or.inl ⟨Or.inl (Or.inl hm), h⟩
    · refine union_subset (fun e he => ⟨(hne e he.1 he.2).1, ?_⟩)
        (range_subset_iff.2 fun C => (hgC C).2.1)
      obtain ⟨C, rfl⟩ := he.1
      exact (hfC C).2.2
    · rintro a ⟨ha, hax⟩ b ⟨hb, hbx⟩
      have hab := (connectedComponentIn_eq hax).symm.trans (connectedComponentIn_eq hbx)
      rcases ha with ha | ⟨C, rfl⟩ <;> rcases hb with hb | ⟨C', rfl⟩
      · rw [(hne a ha.1 ha.2).2, (hne b hb.1 hb.2).2] at hab
        obtain ⟨C, rfl⟩ := ha.1
        obtain ⟨C', rfl⟩ := hb.1
        exact congrArg f (Subtype.ext ((hfC C).1.symm.trans (hab.trans (hfC C').1)))
      · obtain ⟨z, hz⟩ := (hgC C').2.2
        exact absurd hz.2 (disjoint_left.1 (hE₀ a ha) (by rw [hab, (hgC C').1]; exact hz.1))
      · obtain ⟨z, hz⟩ := (hgC C).2.2
        exact absurd hz.2 (disjoint_left.1 (hE₀ b hb) (by rw [← hab, (hgC C).1]; exact hz.1))
      · exact congrArg g (Subtype.ext ((hgC C).1.symm.trans (hab.trans (hgC C').1)))
    · by_cases h : (connectedComponentIn (G' \ V') x ∩ W.carrier).Nonempty
      · exact ⟨_, Or.inr (mem_range_self ⟨_, x, hx, hxi, rfl, h⟩),
          hg ⟨_, x, hx, hxi, rfl, h⟩⟩
      have hd := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h)
      have heq := hsegeq x hx hd
      have hxV : x ∈ G \ V := connectedComponentIn_nonempty_iff.1
        ⟨x, heq.symm ▸ mem_connectedComponentIn hx⟩
      obtain ⟨e, he⟩ := hdiv.exists_edge hG hxV hxi
      have hee : e ∈ range f ∩ connectedComponentIn (G \ V) x := he ▸ rfl
      exact ⟨e, Or.inl ⟨hee.1, disjoint_left.1 hd (heq ▸ hee.2)⟩, heq ▸ hee.2⟩
  refine ⟨V, range f, V', E₀ ∪ range g, hdiv, hdiv', ?_, ?_,
    fun q hq => ⟨hVV' q hq, fun h => Or.inl ⟨h, hq⟩, fun h => ?_⟩, fun x hx hxo => ?_⟩
  · exact disjoint_union_left.2 ⟨hVrim,
      disjoint_left.2 fun e ⟨C, hC⟩ => hC ▸ hfrim C⟩
  · refine disjoint_union_left.2 ⟨hV'rim, disjoint_left.2 fun e he her => ?_⟩
    rcases he with he | ⟨C, rfl⟩
    · exact he.2 (W.rim_subset_carrier her)
    · exact (mem_ball.1 (hgo C).2).ne (mem_sphere.1 her.2)
  · rcases h with h | ⟨C, rfl⟩
    exacts [h.1, absurd (W.openPart_subset_carrier (hgo C)) hq]
  · obtain ⟨S, h1, h2, h3, h4, h5⟩ := hreach x hx hxo
    exact ⟨S, h1, h2, h3, h4, h5.mono (inter_subset_inter_right _ sdiff_subset)⟩

end FRS

end DefectTQFT

end
