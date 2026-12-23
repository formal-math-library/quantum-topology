/-
Exact mirror images at all pairs of a row.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeSymmetry.Edge
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeTurn
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.VertexPair.Meet
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.Comap
import Canon.Bridge.Proofs.ShadowStateSum.Rows.Finite

/-!
# Turning the pictures at the edges

Corner pictures that preserve orientation are turned, at each edge at the finger of its first end,
to pictures whose coordinates are exact mirror images at every pair of the row.

Route: near a point of the fibre of an edge off the rims the level set is the union of the two
blocks there, so `UsedPicture.exists_edgeTurn` applies to the symmetry of the edge, read on the
manifold.

## Main results

* `Canon.ShadowRow.IsCornerPictures.exists_edgePictures`: the turned pictures.
-/

open Set Metric Function Geometry Geometry.SimplicialComplex Topology
open Canon Canon.Ends Canon.GluingSpines Canon.CraneYetter
open scoped Manifold

noncomputable section

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E} [Nonempty (Triangle (restrict K X))]
  {ε : (restrict K X).RegionOrientation} {F : (restrict K X).GermFrame}

omit [DecidableEq E] [Nonempty (Triangle (restrict K X))] in
/-- A corner lies in the level set. -/
theorem cornerPiece_subset_levelSet (v : E) : cornerPiece K X v ⊆ levelSet K X :=
  fun _ hx => hx.2.elim (fun h => h.1) fun ⟨_, _, h⟩ => h.1

omit [Nonempty (Triangle (restrict K X))] in
/-- The points of an edge are vertices. -/
theorem singleton_mem_of_isNode {v y : E} (h : IsNode (restrict K X) v y) :
    {v} ∈ (restrict K X).faces := by
  obtain ⟨s, hs, hv⟩ : ∃ s ∈ (restrict K X).faces, v ∈ s := h.elim
    (fun h => let ⟨s, hs, hv, _⟩ := exists_face_of_isSingularEdge h; ⟨s, hs, hv⟩)
    fun h => ⟨_, h.2.1, by simp⟩
  exact (restrict K X).down_closed hs (Finset.singleton_subset_iff.2 hv)
    (Finset.singleton_nonempty v)

variable {A : E → Bool → Set E} {ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2}
  {reg : RowBlock ε F → Set E} {face : RowJoint ε F → Set E}
  {coord : RowBlock ε F → Fin 5 → E → ℂ × ℝ} {rim : RowBlock ε F → Fin 10 → Set E}
  {angle : RowBlock ε F → Fin 10 → E → Circle}
  {P : ∀ ξ, UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ)
    (reg ξ) (fun k => face (blockSide ε F ξ k).1) (coord ξ) (rim ξ) (angle ξ)}
  (h : IsCornerPictures K X ε F A ends reg face coord rim angle P)
  (hK : IsSpineComplex (restrict K X))
include h hK

/-- The blocks at the two ends of an edge meet in the face of the edge. -/
theorem IsCornerPictures.mem_face_of_mem_inter {ξ η : RowBlock ε F} {k : Fin 5}
    (hk : k ∈ blockFingers ε F ξ) {v y : E} (e : fingerKey ε F ξ k = .inr (v, y))
    (hη : blockVertex ε F η = y) {z : E} (hz : z ∈ reg ξ ∩ reg η) :
    z ∈ face (blockSide ε F ξ k).1 := by
  have hn := isNode_of_fingerKey ε F hK hk e
  rw [h.face_eq_levelFibre hk e]
  refine (mem_facesAt_of_mem_inter hK.card_le (singleton_mem_of_isNode hn)
    (singleton_mem_of_isNode (hn.elim (fun h => .inl (isSingularEdge_swap h)) fun h => .inr h.swap))
    hn.ne ⟨?_, hη ▸ h.reg_subset η hz.2⟩).2
  exact fst_eq_blockVertex ε F hk e ▸ h.reg_subset ξ hz.1

/-- Near a point of the fibre of an edge off the rims there are only the two blocks of the edge. -/
theorem IsCornerPictures.union_mem_nhdsWithin [FiniteDimensional ℝ E] (hKfin : K.faces.Finite)
    {ξ η : RowBlock ε F} {k l : Fin 5} (hk : k ∈ blockFingers ε F ξ)
    (hl : l ∈ blockFingers ε F η) {v y : E} (e : fingerKey ε F ξ k = .inr (v, y))
    (e' : fingerKey ε F η l = .inr (y, v))
    (hs : blockSide ε F η l = ((blockSide ε F ξ k).1, !(blockSide ε F ξ k).2)) {z : E}
    (hz : z ∈ face (blockSide ε F ξ k).1) (hrim : ∀ j ∈ blockArcSet ε F ξ, z ∉ rim ξ j) :
    reg ξ ∪ reg η ∈ 𝓝[levelSet K X] z := by
  have := finite_rowBlock ε F hK
  set C : Set E := (⋃ ζ ∈ {ζ | ζ ≠ ξ ∧ ζ ≠ η}, reg ζ) ∪
    ⋃ t ∈ {t | t ∈ (restrict K X).faces ∧ t.card = 3}, levelPiece K X t with hC
  have hclosed : IsClosed C := (((toFinite _).isClosed_biUnion fun ζ _ =>
    (h.isCompact_reg ζ).isClosed)).union ((hK.finite.subset fun t ht => ht.1).isClosed_biUnion
      fun t _ => (isCompact_levelPiece hKfin t).isClosed)
  have hzξ := h.face_subset ξ k hk hz
  have hzη : z ∈ reg η := h.face_subset η l hl (by rw [hs]; exact hz)
  have hside : ∀ {θ : RowBlock ε F} {i : Fin 5}, i ∈ blockFingers ε F θ →
      (blockSide ε F θ i).1 = (blockSide ε F ξ k).1 → θ = ξ ∨ θ = η := fun {θ i} hi hc => by
    have huniq := fun x => existsUnique_blockSide ε F hK x
    by_cases hb : (blockSide ε F θ i).2 = (blockSide ε F ξ k).2
    · exact .inl (congrArg Prod.fst ((huniq _).unique (y₁ := (θ, i)) (y₂ := (ξ, k))
        ⟨hi, Prod.ext hc hb⟩ ⟨hk, rfl⟩))
    · refine .inr (congrArg Prod.fst
        ((huniq ((blockSide ε F ξ k).1, !(blockSide ε F ξ k).2)).unique (y₁ := (θ, i)) (y₂ := (η, l))
        ⟨hi, Prod.ext hc ?_⟩ ⟨hl, hs⟩))
      cases hθ : (blockSide ε F θ i).2 <;> cases hξ : (blockSide ε F ξ k).2 <;> simp_all
  have hzC : z ∉ C := by
    rintro (hζ | ht)
    · obtain ⟨ζ, ⟨hne, hne'⟩, hζ⟩ := mem_iUnion₂.1 hζ
      have hfib := h.face_eq_levelFibre hk e ▸ hz
      have hedge : ∀ {θ : RowBlock ε F} {i : Fin 5}, i ∈ blockFingers ε F θ →
          (blockSide ε F θ i).1 = (blockSide ε F ξ k).1 → z ∈ reg θ → ζ ≠ θ →
          blockVertex ε F ζ = blockVertex ε F θ → False := fun {θ i} hi hc hzθ hne₀ hv => by
        obtain ⟨c, hzc, ⟨i', hi', hic⟩, i'', hi'', hic'⟩ :=
          h.meet θ ζ hne₀.symm hv.symm z ⟨hzθ, hζ⟩
        have hii := (P θ).eq_of_mem_faces hi hi' hzθ
          (show z ∈ face (blockSide ε F θ i).1 by rw [hc]; exact hz)
          (show z ∈ face (blockSide ε F θ i').1 by rw [hic]; exact hzc)
        exact (hside hi'' (hic'.trans (hic.symm.trans (hii ▸ hc)))).elim hne hne'
      have hv := fst_eq_blockVertex ε F hk e
      have hy := fst_eq_blockVertex ε F hl e'
      have hn := isNode_of_fingerKey ε F hK hk e
      by_cases huv : blockVertex ε F ζ = v
      · exact hedge hk rfl hzξ hne (huv.trans hv)
      by_cases huy : blockVertex ε F ζ = y
      · exact hedge hl (by rw [hs]) hzη hne' (huy.trans hy)
      -- the fibre of the edge is in no corner of a third vertex
      set u := blockVertex ε F ζ
      have hvX : v ∈ X := (singleton_mem_of_isNode hn).2 (Finset.mem_singleton_self v)
      have hyX : y ∈ X := (singleton_mem_of_isNode (K := K) (y := v)
        (isNode_of_fingerKey ε F hK hl e')).2 (Finset.mem_singleton_self y)
      have hsub : (({v, y} : Finset E) : Set E) ⊆ X := by
        simp [insert_subset_iff, hvX, hyX]
      have h8 := fun {p : E} (hp : p ∈ ({v, y} : Finset E)) =>
        lt_bary_of_mem_levelFibre hK.card_le hsub hfib hp
      obtain ⟨-, hp | ⟨p, hp, hzp⟩⟩ := h.reg_subset ζ hζ
      · exact (hp.2.2 v hvX (by simpa using Ne.symm huv)).not_gt (h8 (by simp))
      · have h1 := mem_of_lt_bary hzp hvX (h8 (by simp : v ∈ _))
        have h2 := mem_of_lt_bary hzp hyX (h8 (by simp : y ∈ _))
        have := Finset.card_le_card (show ({u, v, y} : Finset E) ⊆ p by
          simp [Finset.insert_subset_iff, h1, h2, show u ∈ p from hp.2.1])
        rw [hp.2.2, Finset.card_insert_of_notMem (by simp [huv, huy]),
          Finset.card_pair hn.ne] at this
        omega
    · obtain ⟨t, ⟨ht, htc⟩, hzt⟩ := mem_iUnion₂.1 ht
      obtain ⟨j, -, hj⟩ := h.exists_rim ξ t ht htc z ⟨hzξ, hzt⟩
      exact hrim j ((mem_blockArcSet ε F ξ).2 j.2) hj
  refine mem_nhdsWithin.2 ⟨Cᶜ, hclosed.isOpen_compl, hzC, fun w ⟨hwC, hw⟩ => ?_⟩
  rw [levelSet_eq_corners hK.card_le] at hw
  rcases hw with hw | hw
  · obtain ⟨u, hu, hwu⟩ := mem_iUnion₂.1 hw
    obtain ⟨ζ, -, hζ⟩ := h.cover u hu w hwu
    by_cases h1 : ζ = ξ
    · exact .inl (h1 ▸ hζ)
    by_cases h2 : ζ = η
    · exact .inr (h2 ▸ hζ)
    exact absurd (.inl (mem_biUnion (show ζ ∈ {ζ | ζ ≠ ξ ∧ ζ ≠ η} from ⟨h1, h2⟩) hζ)) hwC
  · exact absurd (.inr hw) hwC

variable [FiniteDimensional ℝ E] (hKfin : K.faces.Finite) {Y : ClosedOrientedManifold 3}
  (e : Y.carrier ≃ₜ levelSet K X)
  (hpos : ∀ ξ, ∀ y ∈ interior ((fun y => (e y : E)) ⁻¹' reg ξ),
    IsTopologicallyOrientationPreservingAt Y.orientation orientedSphereThree.orientation
      (fun y => (P ξ).picture (e y)) y)
include hKfin hpos

/-- At an edge an isotopy keeping the slots ends at the mirrored coordinates of the other end. -/
theorem IsCornerPictures.exists_edgeIsotopy {ξ : RowBlock ε F} {k : Fin 5}
    (hk : k ∈ blockFingers ε F ξ) {v y : E} (he : fingerKey ε F ξ k = .inr (v, y)) :
    ∃ H H' : ℝ → ℂ × ℝ → ℂ × ℝ,
      (∀ t, IsSlotSymmetry (trueSlots K X ε F ξ k) (H t) (H' t)) ∧
      ContinuousOn (fun p : ℝ × ℂ × ℝ => H p.1 p.2) (univ ×ˢ coneBoundaryModel false) ∧
      ContinuousOn (fun p : ℝ × ℂ × ℝ => H' p.1 p.2) (univ ×ˢ coneBoundaryModel false) ∧
      (∀ x ∈ coneBoundaryModel false, H 0 x = x) ∧
      ∀ η, ∀ l ∈ blockFingers ε F η,
        blockSide ε F η l = ((blockSide ε F ξ k).1, !(blockSide ε F ξ k).2) →
          ∀ z ∈ face (blockSide ε F ξ k).1,
            H 1 (coord ξ k z) = fingerMirror (coord η l z) := by
  obtain ⟨-, η, l, hl, he', hη, -, hs⟩ := exists_edge_opposite ε F hK hk he
  obtain ⟨g, g', hg, hdiff⟩ := h.exists_edgeSymmetry hK hk hl he he' hs
  set f : Y.carrier → E := fun y => (e y : E) with hfdef
  have hf : Continuous f := continuous_subtype_val.comp e.continuous
  have hfi : Injective f := Subtype.val_injective.comp e.injective
  have hlev : ∀ θ, reg θ ⊆ range f := fun θ x hx =>
    ⟨e.symm ⟨x, cornerPiece_subset_levelSet _ (h.reg_subset θ hx)⟩, by simp [hfdef]⟩
  have hcpt : ∀ θ, IsCompact (f ⁻¹' reg θ) := fun θ =>
    ((h.isCompact_reg θ).isClosed.preimage hf).isCompact
  obtain ⟨H, H', hsym, hc, hc', h0, hend, -⟩ :=
    ((P ξ).comap hf hfi (hlev ξ)).exists_edgeTurn ((P η).comap hf hfi (hlev η))
      (k := k) (l := l) (hcpt ξ) (hcpt η) hk hl (by rw [hs])
      (fun w hw => ⟨h.face_subset ξ k hk hw, h.face_subset η l hl (by rw [hs]; exact hw)⟩)
      (fun w hw => ⟨k, hk, h.mem_face_of_mem_inter hK hk he hη hw⟩)
      (fun w hw hrim => by
        have := h.union_mem_nhdsWithin hK hKfin hk hl he he' hs (z := f w) hw hrim
        rw [← preimage_union]
        exact (tendsto_nhdsWithin_iff.2
          ⟨hf.continuousAt, Filter.Eventually.of_forall fun w => (e w).2⟩) this)
      (hpos ξ) (hpos η) (card_trueSlots hK hk he) hg
      (fun j hj up hjk => hjk ▸ endAt_mem_trueSlots hj up)
      (fun w hw => hdiff (f w) hw)
  refine ⟨H, H', hsym, hc, hc', h0, fun η₁ l₁ hl₁ hs₁ z hz => ?_⟩
  have hsame := (existsUnique_blockSide ε F hK _).unique (y₁ := (η₁, l₁)) (y₂ := (η, l))
    ⟨hl₁, hs₁⟩ ⟨hl, hs⟩
  obtain ⟨w, rfl⟩ := hlev ξ (h.face_subset ξ k hk hz)
  rw [Prod.mk.injEq] at hsame
  rw [hsame.1, hsame.2]
  exact hend w hz

/-- **Exact mirror images at every pair.** Turned at the first end of each edge, the pictures have
mirrored coordinates at all pairs; their angles are those of the turns and they still preserve
orientation. -/
theorem IsCornerPictures.exists_edgePictures :
    ∃ H H' : RowBlock ε F → Fin 5 → ℝ → ℂ × ℝ → ℂ × ℝ,
      (∀ ξ k, IsFaceIsotopy (blockPattern ε F ξ).arcs (blockArcSet ε F ξ) k (H ξ k) (H' ξ k)) ∧
      (∀ ξ k t, IsSlotSymmetry (trueSlots K X ε F ξ k) (H ξ k t) (H' ξ k t)) ∧
      (∀ ξ k, (∀ v y, k ∈ blockFingers ε F ξ → fingerKey ε F ξ k = .inr (v, y) →
        ¬WellOrderingRel v y) → H ξ k = fun _ => id) ∧
      ∃ (angle₁ : RowBlock ε F → Fin 10 → E → Circle)
        (P₁ : ∀ ξ, UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ)
          (reg ξ) (fun k => face (blockSide ε F ξ k).1) (fun k z => H ξ k 1 (coord ξ k z)) (rim ξ)
          (angle₁ ξ)),
        (∀ ξ η, ∀ k ∈ blockFingers ε F ξ, ∀ l ∈ blockFingers ε F η, ∀ c b,
          blockSide ε F ξ k = (c, b) → blockSide ε F η l = (c, !b) → ∀ z ∈ face c,
            H ξ k 1 (coord ξ k z) = fingerMirror (H η l 1 (coord η l z))) ∧
        (∀ ξ, ∀ j ∈ blockArcSet ε F ξ, ∀ z ∈ reg ξ ∩ rim ξ j, ∀ s,
          (P ξ).picture z = toSphereThree
              (ribbonTube ((blockPattern ε F ξ).arcs.arc j) (s, (angle ξ j z : ℂ))) →
            (angle₁ ξ j z : ℂ) =
                blockTurn (blockPattern ε F ξ).arcs (H ξ) j s (angle ξ j z : ℂ) ∧
              (P₁ ξ).picture z = toSphereThree
                (ribbonTube ((blockPattern ε F ξ).arcs.arc j) (s, (angle₁ ξ j z : ℂ)))) ∧
        ∀ ξ, ∀ y ∈ interior ((fun y => (e y : E)) ⁻¹' reg ξ),
          IsTopologicallyOrientationPreservingAt Y.orientation orientedSphereThree.orientation
            (fun y => (P₁ ξ).picture (e y)) y := by
  classical
  have key : ∀ ξ k, ∃ H H' : ℝ → ℂ × ℝ → ℂ × ℝ,
      (∀ t, IsSlotSymmetry (trueSlots K X ε F ξ k) (H t) (H' t)) ∧
      ContinuousOn (fun p : ℝ × ℂ × ℝ => H p.1 p.2) (univ ×ˢ coneBoundaryModel false) ∧
      ContinuousOn (fun p : ℝ × ℂ × ℝ => H' p.1 p.2) (univ ×ˢ coneBoundaryModel false) ∧
      (∀ x ∈ coneBoundaryModel false, H 0 x = x) ∧
      ((∀ v y, k ∈ blockFingers ε F ξ → fingerKey ε F ξ k = .inr (v, y) →
        ¬WellOrderingRel v y) → H = fun _ => id) ∧
      ∀ v y, k ∈ blockFingers ε F ξ → fingerKey ε F ξ k = .inr (v, y) → WellOrderingRel v y →
        ∀ η, ∀ l ∈ blockFingers ε F η,
          blockSide ε F η l = ((blockSide ε F ξ k).1, !(blockSide ε F ξ k).2) →
            ∀ z ∈ face (blockSide ε F ξ k).1,
              H 1 (coord ξ k z) = fingerMirror (coord η l z) := by
    intro ξ k
    by_cases hex : ∃ v y, k ∈ blockFingers ε F ξ ∧ fingerKey ε F ξ k = .inr (v, y) ∧
        WellOrderingRel v y
    · obtain ⟨v, y, hk, he, hlt⟩ := hex
      obtain ⟨H, H', hsym, hc, hc', h0, hend⟩ := h.exists_edgeIsotopy hK hKfin e hpos hk he
      exact ⟨H, H', hsym, hc, hc', h0, fun hno => absurd hlt (hno v y hk he),
        fun _ _ _ _ _ => hend⟩
    · exact ⟨fun _ => id, fun _ => id, fun _ => isSlotSymmetry_id _, continuous_snd.continuousOn,
        continuous_snd.continuousOn, fun _ _ => rfl, fun _ => rfl,
        fun v y hk he hlt => absurd ⟨v, y, hk, he, hlt⟩ hex⟩
  choose H H' hsym hc hc' h0 hid hend using key
  have hiso : ∀ ξ k,
      IsFaceIsotopy (blockPattern ε F ξ).arcs (blockArcSet ε F ξ) k (H ξ k) (H' ξ k) := fun ξ k =>
    ⟨fun t => (hsym ξ k t).mapsTo, fun t => (hsym ξ k t).mapsTo_inv,
      fun t => (hsym ξ k t).leftInvOn, fun t => (hsym ξ k t).rightInvOn, hc ξ k, hc' ξ k, h0 ξ k,
      fun j hj up hjk t => (hsym ξ k t).keeps _ (hjk ▸ endAt_mem_trueSlots hj up)⟩
  choose angle₁ P₁ T hT hn hlow hang using fun ξ => (P ξ).exists_turns (hiso ξ)
  refine ⟨H, H', hiso, hsym, hid, angle₁, P₁, ?_, hang, fun ξ y hy => ?_⟩
  · intro ξ η k hk l hl c b hc₁ hc₂ z hz
    have hk' : sideKey ε F (c, b) = fingerKey ε F ξ k := hc₁ ▸ sideKey_blockSide ε F hK hk
    have hl' : sideKey ε F (c, !b) = fingerKey ε F η l := hc₂ ▸ sideKey_blockSide ε F hK hl
    rcases sideKey_cases ε F (c, b) with hin | ⟨v, y, hout, hn'⟩
    · rcases sideKey_cases ε F (c, !b) with hin' | ⟨v', y', hout', -⟩
      · rw [hid ξ k fun v y _ hv => by rw [← hk', hin] at hv; simp at hv,
          hid η l fun v y _ hv => by rw [← hl', hin'] at hv; simp at hv]
        exact h.mirror ξ η k hk l hl c b (hk'.symm.trans hin) (hl'.symm.trans hin') z hz
      · have := sideKey_other ε F hout'
        rw [Bool.not_not, hin] at this
        simp at this
    · have hout' : sideKey ε F (c, !b) = .inr (y, v) := sideKey_other ε F hout
      have eξ := hk'.symm.trans hout
      have eη := hl'.symm.trans hout'
      have hs : blockSide ε F η l = ((blockSide ε F ξ k).1, !(blockSide ε F ξ k).2) := by
        rw [hc₁, hc₂]
      have hzξ : z ∈ face (blockSide ε F ξ k).1 := by rw [hc₁]; exact hz
      rcases trichotomous_of WellOrderingRel v y with hlt | heq | hlt
      · rw [hid η l fun v' y' _ hv => by
          rw [eη, Sum.inr.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          exact asymm (r := WellOrderingRel) hlt]
        exact hend ξ k v y hk eξ hlt η l hl hs z hzξ
      · exact absurd heq hn'.ne
      · rw [hid ξ k fun v' y' _ hv => by
          rw [eξ, Sum.inr.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          exact asymm (r := WellOrderingRel) hlt]
        have hs' : blockSide ε F ξ k = ((blockSide ε F η l).1, !(blockSide ε F η l).2) := by
          rw [hc₁, hc₂]; simp
        rw [hend η l y v hl eη hlt ξ k hk hs' z (by rw [hc₂]; exact hz),
          fingerMirror_fingerMirror]
        rfl
  · have hTor := isTopologicallyOrientationPreserving_of_fixed_low (T ξ)
      fun q hq => hlow ξ q (.inl hq)
    have hy' : IsTopologicallyOrientationPreservingAt Y.orientation
        (ManifoldOrientation.sphere 3) (fun y => (P ξ).picture (e y)) y := hpos ξ y hy
    have hf : Continuous fun y => (e y : E) := continuous_subtype_val.comp e.continuous
    rw [show (fun y => (P₁ ξ).picture (e y)) = T ξ ∘ fun y => (P ξ).picture (e y) from
      funext fun y => hT ξ _]
    exact (isTopologicallyOrientationPreservingAt_comp_iff isOpen_interior hy
      (((P ξ).continuousOn_picture.comp hf.continuousOn (mapsTo_preimage _ _)).mono
        interior_subset)
      (fun a ha b hb hab => e.injective (Subtype.ext
        ((P ξ).injOn_picture (show (e a : E) ∈ reg ξ from interior_subset (s := (fun y => (e y : E)) ⁻¹' reg ξ) ha)
          (show (e b : E) ∈ reg ξ from interior_subset (s := (fun y => (e y : E)) ⁻¹' reg ξ) hb) hab)))
      isOpen_univ (mem_univ _) (T ξ).continuous.continuousOn (T ξ).injective.injOn hy').2
      (hTor.at _)

end Canon.ShadowRow

end
