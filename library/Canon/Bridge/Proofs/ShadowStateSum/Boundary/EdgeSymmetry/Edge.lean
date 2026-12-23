/-
The symmetry of the slots at an edge.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.Basic
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeSymmetry.Holes
import Canon.Bridge.Proofs.ShadowStateSum.Rows.VertexTreeTriangles
import Canon.Bridge.Proofs.ShadowStateSum.Rows.EdgeSlots

/-!
# The symmetry at an edge

The two fingers at an edge of a shadow have one face, the fibre of the edge, and slots that the
mirror carries into each other triangle by triangle.  So the coordinates of corner pictures at the
two fingers differ by the mirror and by a symmetry of the boundary of the cone that keeps each
slot.

## Main results

* `Canon.ShadowRow.exists_edge_opposite`: the finger at the other end of an edge.
* `Canon.ShadowRow.mem_trueSlots_iff`, `Canon.ShadowRow.mem_trueSlots_rev`: the slots.
* `Canon.ShadowRow.IsCornerPictures.exists_edgeSymmetry`: the symmetry.
-/

open Set Metric Geometry Geometry.SimplicialComplex
open Canon Canon.Ends Canon.GluingSpines Canon.CraneYetter
open Geometry.SimplicialComplex.ShadowPicture (BlockPattern)

noncomputable section

namespace Canon.ShadowRow

section Rows

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]

omit [Nonempty (Triangle T)] in
/-- The other side of an edge has the edge turned round as key. -/
theorem sideKey_other {x : RowJoint ε F × Bool} {v y : E} (h : sideKey ε F x = .inr (v, y)) :
    sideKey ε F (x.1, !x.2) = .inr (y, v) := by
  obtain ⟨(e | _ | _) | (e | _ | _), b⟩ := x <;> simp only [sideKey] at h <;>
    first
    | (cases b <;> simp only [cond_true, cond_false, Sum.inr.injEq, Prod.ext_iff] at h <;>
        obtain ⟨rfl, rfl⟩ := h <;> rfl)
    | exact absurd h (by simp)

variable {ε F} in
omit [Nonempty (Triangle T)] in
theorem IsNode.ne {v y : E} (h : IsNode T v y) : v ≠ y :=
  h.elim (fun h => h.1) fun h => h.1

variable (hK : IsSpineComplex T)
include hK

omit [Nonempty (Triangle T)] in
/-- The key of a finger at an edge is a node. -/
theorem isNode_of_fingerKey {ξ : RowBlock ε F} {k : Fin 5} (hk : k ∈ blockFingers ε F ξ) {v y : E}
    (e : fingerKey ε F ξ k = .inr (v, y)) : IsNode T v y := by
  rw [← sideKey_blockSide ε F hK hk] at e
  rcases sideKey_cases ε F (blockSide ε F ξ k) with h | ⟨v', y', h, hn⟩
  · rw [h] at e; simp at e
  · rw [h, Sum.inr.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact hn

omit [Nonempty (Triangle T)] in
/-- **The other end of an edge** is one finger of a block at the other vertex. -/
theorem exists_edge_opposite {ξ : RowBlock ε F} {k : Fin 5} (hk : k ∈ blockFingers ε F ξ) {v y : E}
    (e : fingerKey ε F ξ k = .inr (v, y)) :
    v ≠ y ∧ ∃ η, ∃ l ∈ blockFingers ε F η, fingerKey ε F η l = .inr (y, v) ∧
      blockVertex ε F η = y ∧ η ≠ ξ ∧
      blockSide ε F η l = ((blockSide ε F ξ k).1, !(blockSide ε F ξ k).2) := by
  have hne := (isNode_of_fingerKey ε F hK hk e).ne
  obtain ⟨⟨η, l⟩, ⟨hl, hs⟩, -⟩ := existsUnique_blockSide ε F hK
    ((blockSide ε F ξ k).1, !(blockSide ε F ξ k).2)
  have e' : fingerKey ε F η l = .inr (y, v) := by
    rw [← sideKey_blockSide ε F hK hl, hs]
    exact sideKey_other ε F ((sideKey_blockSide ε F hK hk).trans e)
  have hy := (fst_eq_blockVertex ε F hl e').symm
  refine ⟨hne, η, l, hl, e', hy, fun h => hne ?_, hs⟩
  rw [fst_eq_blockVertex ε F hk e, ← h, hy]

/-- The strands of a side at a used finger are the ends of the bands there. -/
theorem isSideSlot_iff_exists_band {ξ : RowBlock ε F} {k : Fin 5} (hk : k ∈ blockFingers ε F ξ)
    (m : Fin 4) : IsSideSlot ε F (blockSide ε F ξ k) m ↔
      ∃ (j : BlockBand ε F ξ) (up : Bool), (blockPattern ε F ξ).endAt j up = (k, m) := by
  refine ⟨fun h => ?_, fun ⟨j, up, he⟩ => ?_⟩
  · obtain ⟨j, up, h1, h2⟩ := exists_bandSlot ε F hK ⟨k, hk⟩ h
    exact ⟨j, up, Prod.ext (congrArg Subtype.val h1) h2⟩
  · have h := isSideSlot_bandSlot ε F hK ξ j up
    rwa [show (bandEnd ε F ξ j up : Fin 5) = k from congrArg Prod.fst he,
      show bandSlot ε F ξ j up = m from congrArg Prod.snd he] at h

omit hK in
/-- The strands at a finger of the planar pattern, moved by the twist, are those of the block. -/
theorem mem_image_planarSlots_iff (ξ : RowBlock ε F) (k : Fin 5) (m : Fin 4) :
    m ∈ (planarSlots ε F ξ k).image (fingerPerm ε F ξ k) ↔
      ∃ (j : BlockBand ε F ξ) (up : Bool), (blockPattern ε F ξ).endAt j up = (k, m) := by
  simp only [planarSlots, usedSlots, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨n, ⟨j, hj, up, h⟩, rfl⟩
    let j' : BlockBand ε F ξ := ⟨j, (mem_blockArcSet ε F ξ).1 hj⟩
    obtain ⟨h1, h2⟩ := endAt_planarPattern ε F ξ j' up
    rw [BlockPattern.arcs_endAt] at h
    have hk : bandEnd ε F ξ j' up = k := h1.trans (congrArg Prod.fst h)
    refine ⟨j', up, Prod.ext hk ?_⟩
    refine h2.trans ?_
    rw [hk]
    exact congrArg _ (congrArg Prod.snd h)
  · rintro ⟨j, up, h⟩
    obtain ⟨h1, h2⟩ := endAt_planarPattern ε F ξ j up
    have hk : (bandEnd ε F ξ j up : Fin 5) = k := congrArg Prod.fst h
    refine ⟨((planarPattern ε F ξ).endAt j up).2, ⟨j, (mem_blockArcSet ε F ξ).2 j.2, up, ?_⟩, ?_⟩
    · rw [BlockPattern.arcs_endAt]
      exact Prod.ext (h1.symm.trans hk) rfl
    · rw [← hk, ← h2]
      exact congrArg Prod.snd h

end Rows

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E} [Nonempty (Triangle (restrict K X))]
  {ε : (restrict K X).RegionOrientation} {F : (restrict K X).GermFrame}

/-- The slots of a block at a finger, by its bands. -/
theorem exists_band_of_mem_trueSlots {ξ : RowBlock ε F} {k : Fin 5} {m : Fin 4}
    (hm : m ∈ trueSlots K X ε F ξ k) :
    ∃ (j : BlockBand ε F ξ) (up : Bool), (blockPattern ε F ξ).arcs.endAt j up = (k, m) :=
  (mem_image_planarSlots_iff ε F ξ k m).1 hm

/-- An arc ends in the slots of its fingers. -/
theorem endAt_mem_trueSlots {ξ : RowBlock ε F} {j : Fin 10} (hj : j ∈ blockArcSet ε F ξ) (up : Bool) :
    ((blockPattern ε F ξ).arcs.endAt j up).2 ∈
      trueSlots K X ε F ξ ((blockPattern ε F ξ).arcs.endAt j up).1 :=
  (mem_image_planarSlots_iff ε F ξ _ _).2 ⟨⟨j, (mem_blockArcSet ε F ξ).1 hj⟩, up, rfl⟩

variable (hK : IsSpineComplex (restrict K X))
include hK

/-- The slots at a finger are the strands of its side. -/
theorem mem_trueSlots_iff {ξ : RowBlock ε F} {k : Fin 5} (hk : k ∈ blockFingers ε F ξ)
    (m : Fin 4) : m ∈ trueSlots K X ε F ξ k ↔ IsSideSlot ε F (blockSide ε F ξ k) m :=
  (mem_image_planarSlots_iff ε F ξ k m).trans (isSideSlot_iff_exists_band ε F hK hk m).symm

/-- The slots at the two sides of a pair are mirrored. -/
theorem mem_trueSlots_rev {ξ η : RowBlock ε F} {k l : Fin 5} (hk : k ∈ blockFingers ε F ξ)
    (hl : l ∈ blockFingers ε F η)
    (h : blockSide ε F η l = ((blockSide ε F ξ k).1, !(blockSide ε F ξ k).2)) (n : Fin 4) :
    n ∈ trueSlots K X ε F η l ↔ n.rev ∈ trueSlots K X ε F ξ k := by
  rw [mem_trueSlots_iff hK hl, mem_trueSlots_iff hK hk, h]
  obtain ⟨c, b⟩ := blockSide ε F ξ k
  cases b <;> simp [IsSideSlot, pairSlot]

/-- At an edge there are two or three slots. -/
theorem card_trueSlots {ξ : RowBlock ε F} {k : Fin 5} (hk : k ∈ blockFingers ε F ξ) {v y : E}
    (e : fingerKey ε F ξ k = .inr (v, y)) :
    (trueSlots K X ε F ξ k).card = 2 ∨ (trueSlots K X ε F ξ k).card = 3 := by
  classical
  have hx : blockSide ε F ξ k = edgeSide ε F v y (someSide ε F ξ) := by
    rw [blockSide, e, Sum.elim_inr]
  rcases isNode_of_fingerKey ε F hK hk e with hs | hr
  · have hS := (sideStrand_edgeSide_singular ε F ⟨(v, y), hs⟩ (someSide ε F ξ)).1
    have : trueSlots K X ε F ξ k = threeSlots (decide (F.isFirst v y)) :=
      Finset.ext fun m => (mem_trueSlots_iff hK hk m).trans (by rw [hx]; exact hS m)
    rw [this]
    cases decide (F.isFirst v y) <;> exact .inr rfl
  · have hS := (sideStrand_edgeSide_regular ε F hK hr (someSide ε F ξ)).1
    have : trueSlots K X ε F ξ k = {1, 2} :=
      Finset.ext fun m => (mem_trueSlots_iff hK hk m).trans (by rw [hx]; exact hS m)
    rw [this]
    exact .inl rfl

variable {A : E → Bool → Set E} {ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2}
  {reg : RowBlock ε F → Set E} {face : RowJoint ε F → Set E}
  {coord : RowBlock ε F → Fin 5 → E → ℂ × ℝ} {rim : RowBlock ε F → Fin 10 → Set E}
  {angle : RowBlock ε F → Fin 10 → E → Circle}
  {P : ∀ ξ, UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ)
    (reg ξ) (fun k => face (blockSide ε F ξ k).1) (coord ξ) (rim ξ) (angle ξ)}
  (h : IsCornerPictures K X ε F A ends reg face coord rim angle P)
include h

/-- The circle of a slot at one end of an edge is at the other end the circle of the mirrored
slot. -/
theorem IsCornerPictures.mem_slotCircle_rev {ξ η : RowBlock ε F} {k l : Fin 5}
    (hk : k ∈ blockFingers ε F ξ) (hl : l ∈ blockFingers ε F η) {v y : E}
    (e : fingerKey ε F ξ k = .inr (v, y)) (e' : fingerKey ε F η l = .inr (y, v))
    (hs : blockSide ε F η l = ((blockSide ε F ξ k).1, !(blockSide ε F ξ k).2))
    {z : E} (hz : z ∈ face (blockSide ε F ξ k).1) {m : Fin 4} (hm : m ∈ trueSlots K X ε F ξ k)
    (hc : coord ξ k z ∈ slotCircle m) : coord η l z ∈ slotCircle m.rev := by
  obtain ⟨j, up, hj⟩ := exists_band_of_mem_trueSlots hm
  have hzr := h.face_subset ξ k hk hz
  have hrim : z ∈ rim ξ j := (P ξ).mem_rim_of_slotCircle hk ((mem_blockArcSet ε F ξ).2 j.2) hj
    ⟨hzr, hz⟩ hc
  -- the triangle of the band is at the vertex, so its rim is over it
  set t := bandTriangle ε F ξ j with htdef
  obtain ⟨tree⟩ := exists_vertexTree ε F hK (isNode_of_fingerKey ε F hK hk e)
  have hv := fst_eq_blockVertex ε F hk e
  have hvt : blockVertex ε F ξ ∈ t.1 := hv ▸ tree.mem_bandTriangle hK ⟨ξ, hv.symm⟩ j
  obtain ⟨lo, hi, place, β, -, -, -, -, -, -, -, -, hiff, -⟩ :=
    h.segment ξ j ⟨t.1, t.2.1, hvt, t.2.2⟩ rfl
  have hzt : z ∈ levelPiece K X t.1 := ((hiff z).1 hrim).1.2
  -- so it is in the rim of the band of this triangle at the other end
  have hzη : z ∈ reg η := h.face_subset η l hl (by rw [hs]; exact hz)
  obtain ⟨j', hjt, hrim'⟩ := h.exists_rim η t.1 t.2.1 t.2.2 z ⟨hzη, hzt⟩
  have hjt' : bandTriangle ε F η j' = t := Subtype.ext hjt
  obtain ⟨up', m', hend', hc'⟩ := (P η).exists_slot hl ((mem_blockArcSet ε F η).2 j'.2) hzη hrim'
    (show z ∈ face (blockSide ε F η l).1 by rw [hs]; exact hz)
  have hm' : IsSideSlot ε F (blockSide ε F η l) m' :=
    (isSideSlot_iff_exists_band ε F hK hl m').2 ⟨j', up', hend'⟩
  have htri : (sideStrand ε F (blockSide ε F η l) m').1 = t := by
    rw [← hjt', ← fst_sideStrand_band ε F hK η j' up',
      show (bandEnd ε F η j' up' : Fin 5) = l from congrArg Prod.fst hend',
      show bandSlot ε F η j' up' = m' from congrArg Prod.snd hend']
  have hrev : IsSideSlot ε F (blockSide ε F η l) m.rev :=
    (mem_trueSlots_iff hK hl _).1 ((mem_trueSlots_rev hK hk hl hs _).2 (by simpa using hm))
  have htri' : (sideStrand ε F (blockSide ε F η l) m.rev).1 = t := by
    rw [htdef, ← fst_sideStrand_band ε F hK ξ j up,
      show (bandEnd ε F ξ j up : Fin 5) = k from congrArg Prod.fst hj,
      show bandSlot ε F ξ j up = m from congrArg Prod.snd hj, fst_sideStrand, fst_sideStrand, hs]
    obtain ⟨c, b⟩ := blockSide ε F ξ k
    cases b <;> simp [pairSlot]
  have hx : blockSide ε F η l = edgeSide ε F y v (someSide ε F η) := by
    rw [blockSide, e', Sum.elim_inr]
  rw [hx] at hm' hrev htri htri'
  obtain ⟨w, hw, hwt⟩ := exists_triangle_of_edgeSlot ε F hK
    (isNode_of_fingerKey ε F hK hl e') _ hm'
  have hmm : m' = m.rev := (existsUnique_edgeSlot ε F hK hw _).unique ⟨hm', hwt⟩
    ⟨hrev, htri'.trans (htri.symm.trans hwt)⟩
  rw [← hmm, hc']
  exact mem_slotCircle_iff.2 ⟨_, (norm_slotFlip _ _).trans (Circle.norm_coe _), rfl⟩

omit hK in
/-- The face at a finger of an edge is the fibre of the edge. -/
theorem IsCornerPictures.face_eq_levelFibre {ξ : RowBlock ε F} {k : Fin 5}
    (hk : k ∈ blockFingers ε F ξ) {v y : E} (e : fingerKey ε F ξ k = .inr (v, y)) :
    face (blockSide ε F ξ k).1 = levelFibre K X {v, y} := by
  obtain rfl := fst_eq_blockVertex ε F hk e
  exact h.face_edge ξ k hk y e

omit hK in
/-- The coordinates at an edge reach the whole boundary less the open discs of the slots. -/
theorem IsCornerPictures.slotHoles_subset_image {ξ : RowBlock ε F} {k : Fin 5}
    (hk : k ∈ blockFingers ε F ξ) {v y : E} (e : fingerKey ε F ξ k = .inr (v, y)) :
    slotHoles (trueSlots K X ε F ξ k) ⊆ coord ξ k '' face (blockSide ε F ξ k).1 := by
  obtain rfl := fst_eq_blockVertex ε F hk e
  obtain ⟨flip, hflip⟩ := h.halves ξ k hk y e
  have h1 := hflip (!flip)
  have h2 := hflip flip
  rw [show xor (!flip) flip = true by cases flip <;> rfl] at h1
  rw [show xor flip flip = false by cases flip <;> rfl] at h2
  rw [← sideHoles_union]
  exact union_subset (h1.superset.trans (image_mono inter_subset_left))
    (h2.superset.trans (image_mono inter_subset_left))

/-- **The symmetry at an edge**: mirrored, the coordinates at one end are those at the other
followed by a homeomorphism of the boundary of the cone that keeps each slot. -/
theorem IsCornerPictures.exists_edgeSymmetry {ξ η : RowBlock ε F} {k l : Fin 5}
    (hk : k ∈ blockFingers ε F ξ) (hl : l ∈ blockFingers ε F η) {v y : E}
    (e : fingerKey ε F ξ k = .inr (v, y)) (e' : fingerKey ε F η l = .inr (y, v))
    (hs : blockSide ε F η l = ((blockSide ε F ξ k).1, !(blockSide ε F ξ k).2)) :
    ∃ g g', IsSlotSymmetry (trueSlots K X ε F ξ k) g g' ∧
      ∀ z ∈ face (blockSide ε F ξ k).1, fingerMirror (coord η l z) = g (coord ξ k z) := by
  have hs' : blockSide ε F ξ k = ((blockSide ε F η l).1, !(blockSide ε F η l).2) := by
    rw [hs]; simp
  have hslot : ∀ {θ : RowBlock ε F} {i : Fin 5}, ∀ m ∈ trueSlots K X ε F θ i,
      ∃ j ∈ (blockArcSet ε F θ : Set (Fin 10)), ∃ up,
        (blockPattern ε F θ).arcs.endAt j up = (i, m) := fun m hm => by
    obtain ⟨j, up, hj⟩ := exists_band_of_mem_trueSlots hm
    exact ⟨j, (mem_blockArcSet ε F _).2 j.2, up, hj⟩
  obtain ⟨a, ha⟩ := (P ξ).exists_faceHomeomorph (h.isCompact_reg ξ) hk (h.face_subset ξ k hk)
    hslot (h.slotHoles_subset_image hk e)
  obtain ⟨a', ha'⟩ := (P η).exists_faceHomeomorph (h.isCompact_reg η) hl (h.face_subset η l hl)
    hslot (h.slotHoles_subset_image hl e')
  have hface : face (blockSide ε F ξ k).1 = face (blockSide ε F η l).1 := by rw [hs]
  have hT := mem_trueSlots_rev hK hk hl hs
  let φ := a.symm.trans ((Homeomorph.setCongr hface).trans (a'.trans (mirrorHoles hT)))
  have hφ : ∀ z : face (blockSide ε F ξ k).1,
      (φ (a z) : ℂ × ℝ) = fingerMirror (coord η l z) := fun z => by
    simp [φ, ha', Homeomorph.setCongr]
  obtain ⟨g, g', hg, hgφ⟩ := exists_isSlotSymmetry_of_holes φ fun m hm x => by
    obtain ⟨z, rfl⟩ := a.surjective x
    rw [hφ, fingerMirror_mem_slotCircle_iff, ha]
    refine ⟨fun hc => ?_, fun hc => h.mem_slotCircle_rev hK hk hl e e' hs z.2 hm hc⟩
    simpa using h.mem_slotCircle_rev hK hl hk e' e hs' (hface ▸ z.2)
      ((hT _).2 (by simpa using hm)) hc
  exact ⟨g, g', hg, fun z hz => by rw [← ha ⟨z, hz⟩, hgφ, hφ]⟩

end Canon.ShadowRow

end
