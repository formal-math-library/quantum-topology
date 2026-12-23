/-
The corner at a vertex is cut into the pairs of balls of its blocks.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.BlockCutParts
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.CutData
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.Labels
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.Tree
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.VertexPair
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.VertexPair.Graph
import Canon.Bridge.Proofs.ShadowStateSum.Rows.UpFinger

/-!
# Cutting the corner at a vertex

The pair of balls at a vertex, with the edges as nodes and the triangles as bands, is cut into
the tree of the blocks there.  With the figure of each block put back on its ball, this is a cut
of the corner.

## Main results

* `Canon.ShadowRow.exists_cornerCut`: the cut.
-/

open Set Metric Function Geometry Geometry.SimplicialComplex
open Canon Canon.Ends Canon.GluingSpines Canon.CraneYetter

noncomputable section

namespace Canon.ShadowRow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A pair read with the figure whose charts another figure changed. -/
private theorem BallPair.exists_chartsBack {Y : Type*} [TopologicalSpace Y] {N B : Type*}
    (P : BallPair Y N B) {F : RibbonFigure TwoSphere N B} {c : N → ℂ → TwoSphere}
    (hc : ∀ n, IsDiscMap (c n))
    (hci : ∀ n, c n '' closedBall 0 1 = F.node n '' closedBall 0 1) (hF : IsClosed F.free)
    (hP : P.figure = fun _ => F.withCharts hc hci) :
    ∃ P' : BallPair Y N B, P'.figure = (fun _ => F) ∧ P'.side = P.side ∧ P'.toBall = P.toBall :=
  ⟨{ side := P.side
     toBall := P.toBall
     figure := fun _ => F
     isCompact_side := P.isCompact_side
     continuousOn_toBall := P.continuousOn_toBall
     bijOn_toBall := P.bijOn_toBall
     free_eq := rfl
     isClosed_free := hF
     ends_eq := rfl
     band_side := fun _ _ _ _ => rfl
     mem_other_iff := fun b y hy => by
       rw [P.mem_other_iff b y hy, hP, RibbonFigure.free_withCharts]
     toBall_eq := P.toBall_eq }, rfl, rfl, rfl⟩

/-- The place of a point on both sides is the same seen from each. -/
private theorem BallPair.toBall_eq_bool {Y : Type*} [TopologicalSpace Y] {N B : Type*}
    (P : BallPair Y N B) {b c : Bool} {y : Y} (hb : y ∈ P.side b) (hc : y ∈ P.side c) :
    P.toBall b y = P.toBall c y := by
  cases b <;> cases c
  exacts [rfl, (P.toBall_eq y ⟨hc, hb⟩).symm, P.toBall_eq y ⟨hb, hc⟩, rfl]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {X : Set E}
  [Nonempty (Triangle (restrict K X))] {ε : (restrict K X).RegionOrientation}
  {F : (restrict K X).GermFrame} {v : E} {A : Bool → Set E}
  {ends : facesAt K X v 3 → Bool → facesAt K X v 2} {θ : facesAt K X v 3 → Bool → E → ℝ}
  {g : RowBlock ε F → Fin 5 → ℝ × ℝ → ℝ × ℝ}

omit [FiniteDimensional ℝ E] [Nonempty (Triangle (restrict K X))] in
/-- The other side of a pair within a vertex is its own key as well. -/
private theorem sideKey_not {c : RowJoint ε F} {b : Bool} (h : sideKey ε F (c, b) = .inl (c, b)) :
    sideKey ε F (c, !b) = .inl (c, !b) := by
  rcases c with (e | _ | _) | (e | _ | _) <;> simp [sideKey] at h ⊢

omit [FiniteDimensional ℝ E] in
/-- A block that reaches a band of another is reached at the end of one of its own bands, over
the same triangle. -/
private theorem exists_band_at_node (hK : IsSpineComplex (restrict K X)) (t : VertexTree ε F v)
    {Q : ∀ i : VertexBlock ε F v, BallPair E (BlockNode ε F i.1) (BlockBand ε F i.1)}
    (hQf : ∀ i, (Q i).figure = fun _ => rowFigure ε F i.1)
    (hmeet : ∀ i j, i ≠ j → ∀ y ∈ (Q i).support ∩ (Q j).support,
      ∃ (k : BlockNode ε F i.1) (l : BlockNode ε F j.1) (c : RowJoint ε F) (b : Bool),
        fingerKey ε F i.1 k.1 = .inl (c, b) ∧ fingerKey ε F j.1 l.1 = .inl (c, !b) ∧
          y ∈ (Q i).nodePart k ∧ y ∈ (Q j).nodePart l)
    (hjoinBand : ∀ i (hi : i ≠ t.root) e b,
      bandEnd ε F (t.parent i).1 e b = t.upNode i hi → ∀ a ∈ Icc (-1 : ℝ) 1, ∀ s y,
        (y ∈ (Q (t.parent i)).side s ∧ (Q (t.parent i)).toBall s y =
            (rowFigure ε F (t.parent i).1).band e (endTime b, a)) ↔
          (y ∈ (Q i).side (xor s (isCrossFinger ε F (t.parent i).1 (t.upNode i hi).1)) ∧
            (Q i).toBall (xor s (isCrossFinger ε F (t.parent i).1 (t.upNode i hi).1)) y =
              (rowFigure ε F i.1).band (t.partner i hi e)
                (bandFlip (isCrossFinger ε F (t.parent i).1 (t.upNode i hi).1)
                  (endTime (!b), a))))
    {i k : VertexBlock ε F v} {e : BlockBand ε F k.1} {y : E} (hye : y ∈ (Q k).bandPart e)
    (hy : y ∈ (Q i).support) :
    ∃ j : BlockBand ε F i.1,
      bandTriangle ε F i.1 j = bandTriangle ε F k.1 e ∧ y ∈ (Q i).bandPart j := by
  by_cases hki : k = i
  · subst hki
    exact ⟨e, rfl, hye⟩
  -- the point is on the node between two blocks, at an end of the band
  obtain ⟨a, hya, p, hp, hep⟩ := hye
  obtain ⟨nk, ni, c₀, b₀, h₁, h₂, ⟨a', hya', z, hz, hez⟩, -⟩ :=
    hmeet k i hki y ⟨BallPair.mem_support_iff.2 ⟨a, hya⟩, hy⟩
  rw [(Q k).toBall_eq_bool hya' hya, hep, congrFun (hQf k) a, congrFun (hQf k) a'] at hez
  obtain ⟨b, hb, hbn⟩ := (rowFigure ε F k.1).band_node e nk p hp
    ⟨z, hz, (Subtype.ext hez).symm⟩
  rw [ends_rowFigure] at hbn
  rw [congrFun (hQf k) a] at hep
  obtain ⟨p₁, p₂⟩ := p
  obtain rfl : p₁ = endTime b := hb
  rcases upFinger_or hK nk.2 ni.2 h₁ h₂ with hu | hu
  · obtain ⟨hk₀, rfl, e'⟩ := t.eq_parent_of_upFinger hK h₂ (by rw [Bool.not_not]; exact h₁) hu
    obtain ⟨rfl, -⟩ := Sigma.mk.inj e'
    obtain ⟨e₀, ⟨b', hb'⟩, rfl⟩ := (t.bijOn_partner hK k hk₀).surjOn ⟨b, hbn⟩
    obtain rfl : b = !b' := by
      by_contra hne
      rw [Bool.eq_not_of_ne hne, Bool.not_not] at hbn
      exact bandEnd_not_ne ε F _ _ b' ((t.bandEnd_partner hK k hk₀ hb').1.trans hbn.symm)
    set cr := isCrossFinger ε F (t.parent k).1 (t.upNode k hk₀).1
    have hfl : (endTime (!b'), p₂) = bandFlip cr (endTime (!b'), cond cr (-p₂) p₂) := by
      cases cr <;> simp [bandFlip]
    have ha : cond cr (-p₂) p₂ ∈ Icc (-1 : ℝ) 1 := (bandFlip_mem (s := cr) hp).2
    rw [hfl] at hep
    obtain ⟨hy₁, he₁⟩ := (hjoinBand k hk₀ e₀ b' hb' _ ha (xor a cr) y).2
      (by rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]; exact ⟨hya, hep⟩)
    rw [← congrFun (hQf (t.parent k)) (xor a cr)] at he₁
    exact ⟨e₀, (t.bandTriangle_partner hK k hk₀ hb').symm, xor a cr, hy₁,
      (endTime b', cond cr (-p₂) p₂), ⟨endTime_mem b', ha⟩, he₁⟩
  · obtain ⟨hi₀, rfl, e'⟩ := t.eq_parent_of_upFinger hK h₁ h₂ hu
    obtain ⟨rfl, e''⟩ := Sigma.mk.inj e'
    obtain rfl := eq_of_heq e''
    obtain ⟨hy₁, he₁⟩ := (hjoinBand i hi₀ e b hbn p₂ hp.2 a y).1 ⟨hya, hep⟩
    rw [← congrFun (hQf i) (xor a (isCrossFinger ε F (t.parent i).1 (t.upNode i hi₀).1))] at he₁
    exact ⟨t.partner i hi₀ e, t.bandTriangle_partner hK i hi₀ hbn,
      xor a (isCrossFinger ε F (t.parent i).1 (t.upNode i hi₀).1), hy₁,
      bandFlip (isCrossFinger ε F (t.parent i).1 (t.upNode i hi₀).1) (endTime (!b), p₂),
      bandFlip_mem (x := (endTime (!b), p₂)) ⟨endTime_mem _, hp.2⟩, he₁⟩

/-- **The corner at a vertex is cut into the pairs of its blocks.** -/
theorem exists_cornerCut (hK : IsSpineComplex (restrict K X)) (hcut : IsVertexCut K X v A)
    (hθ : IsVertexAngles A ends θ)
    (hg : ∀ ξ, ∀ k ∈ blockFingers ε F ξ, ∃ turns H H', IsUntwist (fingerTwist ε F ξ k)
      (planarSlots ε F ξ k) (fingerPerm ε F ξ k) (isCrossFinger ε F ξ k) turns (g ξ k) H H') :
    ∃ exchanged Q, IsCornerCut K X ε F A ends θ g exchanged Q := by
  classical
  obtain ⟨t₀, ht₀, hvt₀, hc₀⟩ := hK.exists_triangle _ hcut.mem
  obtain ⟨y₀, -, hyv, hy₀⟩ : ∃ y, y ∈ t₀ ∧ y ≠ v ∧
      ({v, y} : Finset E) ∈ (restrict K X).faces := by
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < (t₀.erase v).card by
      rw [Finset.card_erase_of_mem (Finset.singleton_subset_iff.1 hvt₀), hc₀]
      norm_num)
    obtain ⟨hyv, hyt⟩ := Finset.mem_erase.1 hy
    refine ⟨y, hyt, hyv, (restrict K X).down_closed ht₀ ?_ (Finset.insert_nonempty _ _)⟩
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Finset.singleton_subset_iff.1 hvt₀, hyt⟩
  obtain ⟨t⟩ := exists_vertexTree ε F hK (v := v) (y := y₀)
    ((em _).imp id fun h => ⟨hyv.symm, hy₀, h⟩)
  have := finite_rowBlock ε F hK
  have := Fintype.ofFinite (VertexBlock ε F v)
  have : Finite (facesAt K X v 2) := (hcut.finite_facesAt 2).to_subtype
  have : Finite (facesAt K X v 3) := (hcut.finite_facesAt 3).to_subtype
  obtain ⟨c, hc, hci, S, hroot, hpar, hex, hnode, hoff, htop, hout, hpath⟩ :=
    t.exists_cornerTree hK hg
  obtain ⟨outer, label, hN, hkey, hlab, hB, hpartner, hinc⟩ := t.exists_labels hK
  obtain ⟨P, hside, hfig, hends, hsupp, hPsupp, hPnode, hPband, hcoord⟩ := exists_vertexPair hcut hθ
  obtain ⟨hconn, hval, hlink, -, -⟩ := vertexFigure_rigidity_hyps hK hcut.mem (P.figure true)
    (fun s => by rw [hends]; exact hθ.union_ends s)
  have hfig' : ∀ b, P.figure b = P.figure true := fun b => by cases b; exacts [hfig.symm, rfl]
  have hloop : ∀ s, (P.figure true).ends s false ≠ (P.figure true).ends s true := fun s e => by
    rw [hends] at e
    have h := congrArg Finset.card (hθ.union_ends s)
    rw [← e, Finset.union_self, (ends s false).2.2.2, s.2.2.2] at h
    omega
  obtain ⟨Q₀, place, h⟩ := BlockTree.exists_blockCut (T := S) (S := Finset.univ) (outer := outer)
    (label := label) ⟨Finset.mem_univ _, fun _ _ _ => Finset.mem_univ _⟩ (hout.symm ▸ hN)
    (htop.symm ▸ hB) (hpath label hpartner)
    (by rw [RibbonFigure.support_withCharts]; exact support_rowFigure_ne_univ ε F _) P hloop
    (fun n β => by
      rw [hends, hinc ends hθ.union_ends n β]
      simp only [RibbonFigure.withCharts, ends_rowFigure])
    hconn (hsupp true) (fun n x _ => by rw [hfig]) hval hlink
  -- the figures of the blocks put back
  choose Q hQf hQs hQt using fun i : VertexBlock ε F v =>
    (Q₀ ⟨i, Finset.mem_univ i⟩).exists_chartsBack (hc i) (hci i)
      (isClosed_free_rowFigure ε F i.1) (h.figure_eq ⟨i, Finset.mem_univ i⟩)
  have hQsupp : ∀ i, (Q i).support = (Q₀ ⟨i, Finset.mem_univ i⟩).support := fun i => by
    simp only [BallPair.support, hQs]
  have hQnode : ∀ i k, (Q i).nodePart k = (Q₀ ⟨i, Finset.mem_univ i⟩).nodePart k := fun i k => by
    ext y
    rw [h.mem_nodePart_iff]
    simp only [BallPair.nodePart, mem_ofPred_eq, hQs, hQt, hQf]
    refine exists_congr fun b => and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨z, hz, e⟩
      obtain ⟨w, hw, e'⟩ := (hci i k).superset (mem_image_of_mem _ hz)
      exact ⟨w, hw, e.trans (congrArg Subtype.val e'.symm)⟩
    · rintro ⟨z, hz, e⟩
      obtain ⟨w, hw, e'⟩ := (hci i k).subset (mem_image_of_mem _ hz)
      exact ⟨w, hw, e.trans (congrArg Subtype.val e'.symm)⟩
  have hQband : ∀ i j, (Q i).bandPart j = (Q₀ ⟨i, Finset.mem_univ i⟩).bandPart j := fun i j => by
    ext y
    simp only [BallPair.bandPart, mem_ofPred_eq, hQs, hQt, hQf, h.figure_eq]
    rfl
  have hxor : ∀ a b : Bool, xor a (xor a b) = b := by decide
  -- the join at a joint of the tree
  have hjoin : ∀ i (hi : i ≠ t.root), t.exchanged i =
        xor (t.exchanged (t.parent i)) (isCrossFinger ε F (t.parent i).1 (t.upNode i hi).1) ∧
      ∀ s y, ∀ p ∈ nodePatch (planarSlots ε F (t.parent i).1 (t.upNode i hi).1),
        (y ∈ (Q (t.parent i)).side s ∧ (Q (t.parent i)).toBall s y =
            planeToSphere (fingerPlace (t.upNode i hi).1 p)) ↔
          (y ∈ (Q i).side (xor s (isCrossFinger ε F (t.parent i).1 (t.upNode i hi).1)) ∧
            (Q i).toBall (xor s (isCrossFinger ε F (t.parent i).1 (t.upNode i hi).1)) y =
              planeToSphere (fingerPlace (t.ownNode i hi).1
                (-(g (t.parent i).1 (t.upNode i hi).1 p).1,
                  (g (t.parent i).1 (t.upNode i hi).1 p).2))) := by
    intro i hi
    have hexi : t.exchanged i =
        xor (t.exchanged (t.parent i)) (isCrossFinger ε F (t.parent i).1 (t.upNode i hi).1) := by
      rw [t.exchanged_of_ne i hi,
        (fingerPerm_upFinger ε F (t.upFinger_ownNode i hi)).2, Bool.xor_false]
    refine ⟨hexi, fun s y p hp => ?_⟩
    obtain ⟨w, hw, rfl⟩ :=
      (bijOn_nodeChart (planarSlots ε F (t.parent i).1 (t.upNode i hi).1)).surjOn hp
    have hi' : i ≠ S.root := hroot.symm ▸ hi
    obtain ⟨hu, ho, hch⟩ := hnode i hi hi'
    have hj := h.join ⟨i, Finset.mem_univ _⟩ ⟨t.parent i, Finset.mem_univ _⟩ hi'
      (by rw [hpar]) s y w hw
    rw [hu, ho, hex] at hj
    simp only [BlockTree.nodeMap, RibbonFigure.withCharts] at hj
    rw [hexi, hoff (t.parent i) (t.upNode i hi) (fun hp' e =>
      t.upNode_ne hK i (t.parent i) hi hp' (congrArg (Sigma.mk _) e)), hch w hw, node_rowFigure,
      hxor] at hj
    rw [hQs, hQt, hQs, hQt]
    exact hj
  have hmeet : ∀ i j, i ≠ j → ∀ y ∈ (Q i).support ∩ (Q j).support,
      ∃ (k : BlockNode ε F i.1) (l : BlockNode ε F j.1) (c : RowJoint ε F) (b : Bool),
        fingerKey ε F i.1 k.1 = .inl (c, b) ∧ fingerKey ε F j.1 l.1 = .inl (c, !b) ∧
          y ∈ (Q i).nodePart k ∧ y ∈ (Q j).nodePart l := by
    intro i j hij y hy
    rw [hQsupp, hQsupp] at hy
    obtain ⟨⟨k, hk⟩, hk', hcase, b, hb, w, hw, e⟩ :=
      h.meet ⟨i, Finset.mem_univ _⟩ ⟨j, Finset.mem_univ _⟩
        (fun e => hij (congrArg Subtype.val e)) y hy.1 hy.2
    have hk₀ : k ≠ t.root := hroot ▸ hk'
    obtain ⟨hu, ho, -⟩ := hnode k hk₀ hk'
    obtain ⟨⟨c₀, b₀⟩, hx⟩ := t.fingerKey_ownNode k hk₀
    have hx' : fingerKey ε F (t.parent k).1 (t.upNode k hk₀).1 = .inl (c₀, !b₀) := by
      have h' := sideKey_blockSide ε F hK (t.upNode k hk₀).2
      rw [t.side_upNode, blockSide_of_fingerKey ε F hx] at h'
      rw [← h']
      have h'' := sideKey_blockSide ε F hK (t.ownNode k hk₀).2
      rw [blockSide_of_fingerKey ε F hx, hx] at h''
      exact sideKey_not h''
    have hy₁ : y ∈ (Q k).nodePart (t.ownNode k hk₀) := by
      rw [hQnode, h.mem_nodePart_iff]
      exact ⟨b, hb, w, hw, by rw [e, ho]⟩
    have hy₂ : y ∈ (Q (t.parent k)).nodePart (t.upNode k hk₀) := by
      rw [hQnode, h.nodePart_up (i := ⟨k, Finset.mem_univ _⟩) hk' (by rw [hpar]) hu.symm]
      rw [h.mem_nodePart_iff]
      exact ⟨b, hb, w, hw, e⟩
    rcases hcase with ⟨hi', hj'⟩ | ⟨hj', hi'⟩
    · obtain rfl : i = t.parent k := by rw [← hpar]; exact hi'
      obtain rfl : j = k := congrArg Subtype.val hj'
      exact ⟨_, _, c₀, !b₀, hx', by rw [Bool.not_not]; exact hx, hy₂, hy₁⟩
    · obtain rfl : j = t.parent k := by rw [← hpar]; exact hj'
      obtain rfl : i = k := congrArg Subtype.val hi'
      exact ⟨_, _, c₀, b₀, hx, hx', hy₁, hy₂⟩
  -- ends of bands at a joint
  have hjoinBand : ∀ i (hi : i ≠ t.root) e b,
      bandEnd ε F (t.parent i).1 e b = t.upNode i hi → ∀ a ∈ Icc (-1 : ℝ) 1, ∀ s y,
        (y ∈ (Q (t.parent i)).side s ∧ (Q (t.parent i)).toBall s y =
            (rowFigure ε F (t.parent i).1).band e (endTime b, a)) ↔
          (y ∈ (Q i).side (xor s (isCrossFinger ε F (t.parent i).1 (t.upNode i hi).1)) ∧
            (Q i).toBall (xor s (isCrossFinger ε F (t.parent i).1 (t.upNode i hi).1)) y =
              (rowFigure ε F i.1).band (t.partner i hi e)
                (bandFlip (isCrossFinger ε F (t.parent i).1 (t.upNode i hi).1)
                  (endTime (!b), a))) := by
    intro i hi e b he a ha s y
    obtain ⟨_, _, _, hu⟩ := hg _ _ (t.upNode i hi).2
    obtain ⟨z, hz, hze⟩ := (rowFigure ε F (t.parent i).1).band_end e b a ha
    rw [ends_rowFigure, he, node_rowFigure] at hze
    have hp := (bijOn_nodeChart (planarSlots ε F (t.parent i).1 (t.upNode i hi).1)).mapsTo
      (sphere_subset_closedBall hz)
    have hm := (t.jointMap_spec hK i hi (fingerPerm_upFinger ε F (t.upFinger_ownNode i hi)).1
      hu).2.2 e b he a ha
    rw [← hze, nodeMap_apply hp] at hm
    rw [← hm, ← hze]
    exact (hjoin i hi).2 s y _ hp
  -- a band of the pair over a triangle
  have hPb : ∀ b (s : facesAt K X v 3) y, ∀ q ∈ bandDomain,
      (y ∈ P.side b ∧ P.toBall b y = (P.figure b).band s q) ↔
        (y ∈ bandSet K X v A s b ∧ pathCoord ends θ s b y = q) := by
    intro b s y q hq
    constructor
    · rintro ⟨hy, e⟩
      have hy' : y ∈ P.bandPart s := ⟨b, hy, q, hq, e⟩
      rw [hPband] at hy'
      have hb : y ∈ bandSet K X v A s b := ⟨hy', ((hside b).subset hy).2⟩
      exact ⟨hb, by rw [← hcoord b s y hb, P.bandCoord_eq hq e]⟩
    · rintro ⟨hy, rfl⟩
      have hy' : y ∈ P.side b := (hside b).superset ⟨hy.1.1, hy.2⟩
      obtain ⟨b', hb', q', hq', e⟩ := (hPband s).superset hy.1
      rw [hfig' b', ← hfig' b] at e
      rw [← P.toBall_eq_bool hy' hb'] at e
      refine ⟨hy', ?_⟩
      rw [← hcoord b s y hy, P.bandCoord_eq hq' e]
      exact e
  refine ⟨t.exchanged, Q, ⟨fun i c => congrFun (hQf i) c, fun i c => ?_, fun i => ?_,
    fun y hy => ?_, fun i j hij y hy => ?_, fun i k y hy => ?_,
    fun i j k l c b h₁ h₂ => ?_, fun i j k l c b h₁ h₂ h₃ => ?_, fun i j s e => ?_,
    fun i s hs hs3 y hy => ?_⟩⟩
  · rw [hQsupp, hQs, h.side_eq, hex, hside]
    refine Subset.antisymm (fun y hy => ⟨hy.1, hy.2.2⟩) fun y hy => ⟨hy.1, ?_, hy.2⟩
    rw [← hPsupp, ← h.cover]
    exact mem_iUnion.2 ⟨_, hy.1⟩
  · rw [hQsupp, ← hPsupp, ← h.cover]
    exact subset_iUnion (fun i => (Q₀ i).support) _
  · rw [← hPsupp, ← h.cover] at hy
    obtain ⟨⟨i, hi⟩, hy⟩ := mem_iUnion.1 hy
    exact ⟨i, (hQsupp i).symm ▸ hy⟩
  · exact hmeet i j hij y hy
  · have hk : (⟨i, k⟩ : Σ i : VertexBlock ε F v, BlockNode ε F i.1) ∈ {x | ¬t.IsJoined x} :=
      (t.not_isJoined_iff hK i k).2 ⟨y, (blockSide_eq_edgeSide ε F hK k.2 hy).1, hy⟩
    obtain ⟨n, -, hn⟩ := hN.surjOn hk
    obtain ⟨y', hn', hy'⟩ := hkey n
    have key : ∀ x, outer n = x → (Q x.1).nodePart x.2 = P.nodePart n := by
      rintro _ rfl
      rw [hQnode]
      exact h.nodePart_outer n
    rw [key ⟨i, k⟩ hn, hPnode, hn']
    rw [hn, hy] at hy'
    rw [(Prod.mk.inj (Sum.inr.inj hy')).2]
  · have key : ∀ i j (k : BlockNode ε F i.1) (l : BlockNode ε F j.1) b,
        fingerKey ε F i.1 k.1 = .inl (c, b) → fingerKey ε F j.1 l.1 = .inl (c, !b) →
        upFinger ε F j.1 = some l.1 → (Q i).nodePart k = (Q j).nodePart l := by
      intro i j k l b h₁ h₂ h₃
      obtain ⟨hj, rfl, e⟩ := t.eq_parent_of_upFinger hK h₁ h₂ h₃
      obtain ⟨rfl, e'⟩ := Sigma.mk.inj e
      obtain rfl := eq_of_heq e'
      have hj' : j ≠ S.root := hroot.symm ▸ hj
      obtain ⟨hu, ho, -⟩ := hnode j hj hj'
      rw [hQnode, hQnode, h.nodePart_up (i := ⟨j, Finset.mem_univ _⟩) hj' (by rw [hpar]) hu.symm]
      congr 1
      exact eq_of_heq (Sigma.mk.inj ho).2
    rcases upFinger_or hK k.2 l.2 h₁ h₂ with hu | hu
    · exact (key j i l k (!b) h₂ (by rw [Bool.not_not]; exact h₁) hu).symm
    · exact key i j k l b h₁ h₂ hu
  · obtain ⟨hj, rfl, e⟩ := t.eq_parent_of_upFinger hK h₁ h₂ h₃
    obtain ⟨rfl, e'⟩ := Sigma.mk.inj e
    obtain rfl := eq_of_heq e'
    exact hjoin j hj
  · have hl : label ⟨i, j⟩ = s := Subtype.ext ((hlab ⟨i, j⟩).trans e.symm)
    obtain ⟨lo, hi, σ, hne, hlo, hhi, hp⟩ := h.band_eq ⟨i, j⟩ (Finset.mem_univ _)
    refine ⟨lo, hi, σ, hne, hlo, hhi, fun b y p hp' => ?_⟩
    have := h.mem_band_iff (i := ⟨i, Finset.mem_univ _⟩) (e := j) (c := b) (y := y) (hp b) hp'
    rw [hl, hex] at this
    rw [hQs, hQt, ← hPb _ _ _ _ (bandPlace_mem hlo hhi hp'), ← this]
    rfl
  -- a block over a triangle has a band there
  have hvs : v ∈ s := by
    have hyc : y ∈ cornerPiece K X v := by
      rw [← hPsupp, ← h.cover]
      exact mem_iUnion.2 ⟨_, (hQsupp i) ▸ hy.1⟩
    exact mem_of_lt_bary hy.2 hcut.vertex_mem
      (lt_bary_of_mem_cornerPiece hK.card_le hcut.mem hyc)
  let β : facesAt K X v 3 := ⟨s, hs, hvs, hs3⟩
  have hyβ : y ∈ P.bandPart β := by
    rw [hPband]
    refine ⟨?_, hy.2⟩
    rw [← hPsupp, ← h.cover]
    exact mem_iUnion.2 ⟨_, (hQsupp i) ▸ hy.1⟩
  rw [h.bandPart_eq] at hyβ
  obtain ⟨⟨k, hk⟩, e, hl, hye⟩ := hyβ
  have htri : (bandTriangle ε F k.1 e).1 = s := by
    rw [← hlab ⟨k, e⟩, hl]
  rw [← hQband k e] at hye
  obtain ⟨j, hj, hyj⟩ := exists_band_at_node hK t (fun i => hQf i) hmeet hjoinBand hye hy.1
  exact ⟨j, (congrArg Subtype.val hj).trans htri, hyj⟩

end Canon.ShadowRow

end
