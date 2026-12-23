/-
The ends of the bands at the faces they share and at the edges.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.Basic
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Tori.Agree
import Canon.Bridge.Proofs.ShadowStateSum.Rows.VertexTreeTriangles

/-!
# The ends of the bands

Where the rim of a band is on a face its place is that of an end of the arc.  Two bands of one
vertex that share a point there have opposite ends, as the strands of a pair run through.  At the
edge from a vertex the arcs run positively round the vertex.

## Main results

* `Canon.CraneYetter.UsedPicture.exists_slot_place`: the place on a face;
* `Canon.ShadowRow.IsCornerPictures.exists_meet_ends`: two bands at a shared point;
* `Canon.ShadowRow.toFun_of_edgeBand`: the direction at an edge.
-/

open Set Geometry Geometry.SimplicialComplex Canon Canon.GluingSpines

noncomputable section

namespace Canon.CraneYetter

variable {B : BlockArcs} {K : Set (Fin 5)} {J : Set (Fin 10)} {X : Type*} [TopologicalSpace X]
  {A : Set X} {face : Fin 5 → Set X} {coord : Fin 5 → X → ℂ × ℝ} {rim : Fin 10 → Set X}
  {angle : Fin 10 → X → Circle}

/-- The height of the bottoms of the cones. -/
abbrev faceHeight : ℝ := 383 / 16

/-- A point of a rim on a face has the place of an end of the arc. -/
theorem UsedPicture.exists_slot_place (P : UsedPicture B K J A face coord rim angle) {k : Fin 5}
    (hk : k ∈ K) {j : Fin 10} (hj : j ∈ J) {y : X} (hy : y ∈ A) (hr : y ∈ rim j)
    (hf : y ∈ face k) {s : ℝ}
    (hs : P.picture y = toSphereThree (ribbonTube (B.arc j) (s, (angle j y : ℂ)))) :
    ∃ up m, B.endAt j up = (k, m) ∧
      coord k y = (slotPoint m (slotFlip up (angle j y : ℂ)), -1) ∧
      s = uprightParam up faceHeight := by
  obtain ⟨up, m, hend, hc⟩ := P.exists_slot hk hj hy hr hf
  refine ⟨up, m, hend, hc, ?_⟩
  have e := toSphereThree_injective (hs.symm.trans (P.picture_face k hk y ⟨hy, hf⟩))
  have e' : ribbonTube (B.arc j) (uprightParam up faceHeight, (angle j y : ℂ)) =
      ribbonTube (B.arc j) (s, (angle j y : ℂ)) := by
    rw [e, ribbonTube_upright B j up (by norm_num), hend, hc]
    ext i
    fin_cases i <;> cases up <;> simp [fingerPoint, slotPoint, slotFlip, strandShift] <;> ring
  exact ((Prod.ext_iff.1 (B.ribbonTube_inj j j _ _ (by rw [Circle.norm_coe]; norm_num)
    (by rw [Circle.norm_coe]; norm_num) e').2).1).symm

end Canon.CraneYetter

namespace Canon.ShadowRow

open CraneYetter
open Geometry.SimplicialComplex.ShadowPicture (BlockPattern)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

section Directions

variable {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame)
  [Nonempty (Triangle T)] (hT : IsSpineComplex T)
include hT

/-- A band runs down at its first end and up at its second. -/
theorem snd_sideStrand_band (ξ : RowBlock ε F) (j : BlockBand ε F ξ) (b : Bool) :
    (sideStrand ε F (blockSide ε F ξ (bandEnd ε F ξ j b).1) (bandSlot ε F ξ j b)).2 = b :=
  (pairDir_arcEnd ε F hT ξ j.1 b ⟨(bandEnd ε F ξ j b).2, isSideSlot_bandSlot ε F hT ξ j b⟩).2

/-- At the edge from a vertex a band runs away from it exactly if it is then positive round the
vertex. -/
theorem toFun_of_edgeBand {ξ : RowBlock ε F} {j : BlockBand ε F ξ} {b : Bool} {v y z : E}
    (e : fingerKey ε F ξ (bandEnd ε F ξ j b).1 = .inr (v, y))
    (hj : (bandTriangle ε F ξ j).1 = {v, y, z}) :
    ε.toFun ![v, y, z] = if b then -1 else 1 := by
  classical
  obtain ⟨hn, hd⟩ := blockSide_eq_edgeSide ε F hT (bandEnd ε F ξ j b).2 e
  have hm := isSideSlot_bandSlot ε F hT ξ j b
  have h1 := fst_sideStrand_band ε F hT ξ j b
  have h2 := snd_sideStrand_band ε F hT ξ j b
  rw [hd (someSide ε F ξ)] at hm h1 h2
  obtain ⟨hcard, hface⟩ : ({v, y, z} : Finset E).card = 3 ∧ ({v, y, z} : Finset E) ∈ T.faces :=
    hj ▸ ⟨(bandTriangle ε F ξ j).2.2, (bandTriangle ε F ξ j).2.1⟩
  have hz : T.IsOrderedFace ![v, y, z] := by
    have h23 : ∀ p q : E, ({v, y, z} : Finset E) ≠ {p, q} := fun p q h => by
      have := (h ▸ hcard).symm.trans_le Finset.card_le_two
      omega
    refine isOrderedFace_triple.2 ⟨?_, ?_, ?_, hface⟩ <;> rintro rfl
    · exact h23 v z (by simp)
    · exact h23 v y (by ext; simp; tauto)
    · exact h23 v y (by simp)
  have h1' : (sideStrand ε F (edgeSide ε F v y (someSide ε F ξ)) (bandSlot ε F ξ j b)).1 =
      toTriangle {v, y, z} := h1.trans (Subtype.ext (hj.trans (val_toTriangle hz).symm))
  generalize bandSlot ε F ξ j b = m at hm h1' h2
  rcases hn with hs | hr
  · obtain ⟨hS, hf⟩ := sideStrand_edgeSide_singular ε F ⟨(v, y), hs⟩ (someSide ε F ξ)
    dsimp only at hS hf
    obtain ⟨l, rfl⟩ := mem_threeSlots_spread _ _ ((hS m).1 hm)
    rw [hf, spreadThree_place] at h1' h2
    simp only [flipStrand, legStrand, Bool.false_eq_true, if_false, chainTriangle, chainPoint,
      Function.iterate_zero, id_eq] at h1' h2
    have hs' := toTriangle_inj (F.isOrderedFace_side hs _) hz h1'
    rw [hs'] at h2
    rcases ε.toFun_eq_one_or _ hz with h | h <;> rw [← h2] <;> simp [h]
  · obtain ⟨hS, hf⟩ := sideStrand_edgeSide_regular ε F hT hr (someSide ε F ξ)
    have := (hS m).1 hm
    rw [hf] at h1' h2
    have hp := toFun_prevPoint ε hT hr
    have hnx := toFun_nextPoint ε hT hr
    have hp' : T.IsOrderedFace ![v, y, prevPoint ε v y] := by
      obtain ⟨a₁, a₂, a₃, hf'⟩ := isOrderedFace_triple.1 (isOrderedFace_of_eq_one ε hp)
      exact isOrderedFace_triple.2 ⟨a₂, a₁, a₃.symm, by rwa [Finset.pair_comm y]⟩
    fin_cases m <;> simp at this
    · rw [← toTriangle_inj hp' hz
        (by rw [Finset.pair_comm y (prevPoint ε v y)]; exact h1'), ← h2,
        ε.toFun_swap_last v (prevPoint ε v y) y, hp]
      simp [doubleStrand]
    · rw [← toTriangle_inj (isOrderedFace_of_eq_one ε hnx) hz h1', ← h2, hnx]
      simp [doubleStrand]

end Directions

namespace IsCornerPictures

variable {K : SimplicialComplex ℝ E} {X : Set E} [Nonempty (Triangle (restrict K X))]
  {ε : (restrict K X).RegionOrientation} {F : (restrict K X).GermFrame} {A : E → Bool → Set E}
  {ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2} {reg : RowBlock ε F → Set E}
  {face : RowJoint ε F → Set E} {coord : RowBlock ε F → Fin 5 → E → ℂ × ℝ}
  {rim : RowBlock ε F → Fin 10 → Set E} {angle : RowBlock ε F → Fin 10 → E → Circle}
  {P : ∀ ξ, UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ)
    (reg ξ) (fun k => face (blockSide ε F ξ k).1) (coord ξ) (rim ξ) (angle ξ)}

/-- Where bands of two blocks at one vertex share a point their places are those of opposite
ends. -/
theorem exists_meet_ends (h : IsCornerPictures K X ε F A ends reg face coord rim angle P)
    (hT : IsSpineComplex (restrict K X)) {ξ η : RowBlock ε F} (hne : ξ ≠ η)
    (hv : blockVertex ε F ξ = blockVertex ε F η) (a : BlockBand ε F ξ) (a' : BlockBand ε F η)
    {y : E} (hr : y ∈ rim ξ a) (hr' : y ∈ rim η a') {s s' : ℝ}
    (hs : (P ξ).picture y = toSphereThree (ribbonTube ((blockPattern ε F ξ).arcs.arc a)
      (s, (angle ξ a y : ℂ))))
    (hs' : (P η).picture y = toSphereThree (ribbonTube ((blockPattern ε F η).arcs.arc a')
      (s', (angle η a' y : ℂ)))) :
    ∃ up, s = uprightParam up faceHeight ∧ s' = uprightParam (!up) faceHeight := by
  have ha : (a : Fin 10) ∈ blockArcSet ε F ξ := (mem_blockArcSet ε F ξ).2 a.2
  have ha' : (a' : Fin 10) ∈ blockArcSet ε F η := (mem_blockArcSet ε F η).2 a'.2
  have hy := h.rim_subset ξ a ha hr
  have hy' := h.rim_subset η a' ha' hr'
  obtain ⟨c, hf, ⟨k, hk, hkc⟩, l, hl, hlc⟩ := h.meet ξ η hne hv y ⟨hy, hy'⟩
  obtain ⟨⟨c₁, b⟩, hb⟩ : ∃ x, x = blockSide ε F ξ k := ⟨_, rfl⟩
  obtain rfl : c₁ = c := (congrArg Prod.fst hb).trans hkc
  have hb' : blockSide ε F η l = (c₁, !b) := by
    refine Prod.ext hlc (Bool.eq_not_of_ne fun e => hne ?_)
    exact congrArg Prod.fst ((existsUnique_blockSide ε F hT (c₁, b)).unique (y₁ := (ξ, k))
      (y₂ := (η, l)) ⟨hk, hb.symm⟩ ⟨hl, Prod.ext hlc e⟩)
  -- the pair is within the vertex
  have hkey : fingerKey ε F ξ k = .inl (c₁, b) ∧ fingerKey ε F η l = .inl (c₁, !b) := by
    rw [← sideKey_blockSide ε F hT hk, ← sideKey_blockSide ε F hT hl, ← hb, hb']
    have hno : ∀ v w, sideKey ε F (c₁, b) ≠ .inr (v, w) := fun v w e => by
      have e' := sideKey_opposite ε F e
      have h₁ := fst_eq_blockVertex ε F hk (by rw [← sideKey_blockSide ε F hT hk, ← hb]; exact e)
      have h₂ := fst_eq_blockVertex ε F hl (by rw [← sideKey_blockSide ε F hT hl, hb']; exact e')
      have hvw : v ≠ w := by
        rcases isNode_of_sideKey ε F e with hn | hn <;> exact hn.1
      exact hvw (h₁.trans (hv.trans h₂.symm))
    refine ⟨(sideKey_cases ε F (c₁, b)).resolve_right fun ⟨v, w, e, _⟩ => hno v w e,
      (sideKey_cases ε F (c₁, !b)).resolve_right fun ⟨v, w, e, _⟩ => hno w v ?_⟩
    simpa using sideKey_opposite ε F e
  obtain ⟨up, m, hend, hc, hp⟩ :=
    (P ξ).exists_slot_place hk ha hy hr (hkc.symm ▸ hf) hs
  obtain ⟨up', m', hend', hc', hp'⟩ :=
    (P η).exists_slot_place hl ha' hy' hr' (hlc.symm ▸ hf) hs'
  have hmir := h.mirror ξ η k hk l hl c₁ b hkey.1 hkey.2 y hf
  rw [hc, hc', fingerMirror_slotPoint] at hmir
  have hcircle : ∀ (u : Bool) (z : Circle), ‖slotFlip u (z : ℂ)‖ ≤ 1 := fun u z => by
    rw [norm_slotFlip, Circle.norm_coe]
  obtain rfl : m = m'.rev := eq_of_mem_slotDisc
    (mem_slotDisc_iff.2 ⟨_, hcircle up (angle ξ a y), rfl⟩)
    (mem_slotDisc_iff.2 ⟨-(starRingEnd ℂ) (slotFlip up' (angle η a' y : ℂ)),
      by rw [norm_neg, Complex.norm_conj]; exact hcircle _ _, hmir⟩)
  rw [BlockPattern.arcs_endAt] at hend hend'
  have hd := snd_sideStrand_band ε F hT ξ a up
  have hd' := snd_sideStrand_band ε F hT η a' up'
  simp only [bandEnd, bandSlot, hend, hend', ← hb, hb'] at hd hd'
  have hup : up' = !up := by
    rw [← hd, ← hd']
    cases b <;> simp [sideStrand, pairDir]
  exact ⟨up, hp, hup ▸ hp'⟩

end IsCornerPictures

end Canon.ShadowRow

end
