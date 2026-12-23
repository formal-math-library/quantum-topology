/-
The maps of nodes at the joints of the blocks of a vertex.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.NodeMap

/-!
# The maps of nodes at the joints of a vertex

At a joint the slots of the two fingers are mirror images and partner bands end there with
opposite ends.  So where the finger of the child is untwisted, an untwisting at the finger of the
parent carries the node of the parent onto that of the child, ends of bands to the ends of their
partners.

## Main results

* `Canon.ShadowRow.mem_image_planarSlots`: the slots after the twist are those of the side;
* `Canon.ShadowRow.VertexTree.image_planarSlots`: at a joint they are mirror images;
* `Canon.ShadowRow.VertexTree.jointMap_spec`: the map at a joint.
-/

open Set Metric Geometry Geometry.SimplicialComplex
open Canon Canon.GluingSpines Canon.CraneYetter

noncomputable section

namespace Canon.ShadowRow

open Geometry.SimplicialComplex.ShadowPicture (BlockPattern)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {ε : T.RegionOrientation} {F : T.GermFrame} [Nonempty (Triangle T)]
  (hK : IsSpineComplex T)

include hK

/-- The slots of a finger after its twist are those of its side. -/
theorem mem_image_planarSlots (ξ : RowBlock ε F) (k : BlockNode ε F ξ) (m : Fin 4) :
    m ∈ (planarSlots ε F ξ k).image (fingerPerm ε F ξ k) ↔
      IsSideSlot ε F (blockSide ε F ξ k.1) m := by
  constructor
  · intro hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨j, hj, e, he⟩ := (Finset.mem_filter.1 hn).2
    rw [BlockPattern.arcs_endAt] at he
    obtain ⟨h₁, h₂⟩ := endAt_planarPattern ε F ξ ⟨j, (mem_blockArcSet ε F ξ).1 hj⟩ e
    have := isSideSlot_bandSlot ε F hK ξ ⟨j, (mem_blockArcSet ε F ξ).1 hj⟩ e
    simp only [he] at h₁ h₂
    rw [h₂, h₁] at this
    exact this
  · intro hm
    obtain ⟨j, b, rfl, rfl⟩ := exists_bandSlot ε F hK k hm
    obtain ⟨h₁, h₂⟩ := endAt_planarPattern ε F ξ j b
    refine Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, j,
      (mem_blockArcSet ε F ξ).2 j.2, b, ?_⟩, h₂.symm⟩
    rw [BlockPattern.arcs_endAt, h₁]

/-- An end of a band points as the band runs. -/
theorem pairDir_bandSlot (ξ : RowBlock ε F) (j : BlockBand ε F ξ) (b : Bool) :
    pairDir (fun c m ↦ (jointStrand ε F c m).2) (blockSide ε F ξ (bandEnd ε F ξ j b).1)
      (bandSlot ε F ξ j b) = b :=
  (pairDir_arcEnd ε F hK ξ j b ⟨(bandEnd ε F ξ j b).2, isSideSlot_bandSlot ε F hK ξ j b⟩).2

namespace VertexTree

variable {v : E} (t : VertexTree ε F v) (i : VertexBlock ε F v) (h : i ≠ t.root)

/-- At a joint the slots are mirror images. -/
theorem image_planarSlots :
    (planarSlots ε F i.1 (t.ownNode i h)).image (fingerPerm ε F i.1 (t.ownNode i h)) =
      ((planarSlots ε F (t.parent i).1 (t.upNode i h)).image
        (fingerPerm ε F (t.parent i).1 (t.upNode i h))).image Fin.rev := by
  ext m
  rw [mem_image_planarSlots hK, Finset.mem_image, t.side_ownNode]
  simp only [mem_image_planarSlots hK]
  refine ⟨fun hm => ⟨m.rev, ?_, Fin.rev_rev m⟩, ?_⟩
  · simpa using (opposite_spec ε F hm).1
  · rintro ⟨n, hn, rfl⟩
    exact (opposite_spec ε F hn).1

/-- At a joint a band and its partner have opposite ends. -/
theorem bandEnd_partner {e : BlockBand ε F (t.parent i).1} {b : Bool}
    (he : bandEnd ε F (t.parent i).1 e b = t.upNode i h) :
    bandEnd ε F i.1 (t.partner i h e) (!b) = t.ownNode i h ∧
      bandSlot ε F i.1 (t.partner i h e) (!b) = (bandSlot ε F (t.parent i).1 e b).rev := by
  obtain ⟨b', h₁, h₂⟩ := t.partner_spec hK i h he
  have hp := pairDir_bandSlot hK (t.parent i).1 e b
  have hp' := pairDir_bandSlot hK i.1 (t.partner i h e) b'
  rw [he] at hp
  rw [h₁, h₂, t.side_ownNode] at hp'
  generalize blockSide ε F (t.parent i).1 (t.upNode i h).1 = x at hp hp'
  obtain ⟨c, s⟩ := x
  obtain rfl : b' = !b := by
    rw [← hp, ← hp']
    cases s <;> simp [pairDir]
  exact ⟨h₁, h₂⟩

/-- **The map at a joint**, where the finger of the child is untwisted. -/
theorem jointMap_spec (hown : fingerPerm ε F i.1 (t.ownNode i h) = 1) {swap : Bool}
    {turns : Fin 4 → ℤ} {g : ℝ × ℝ → ℝ × ℝ} {H H' : ℝ → ℂ × ℝ → ℂ × ℝ}
    (hu : IsUntwist (fingerTwist ε F (t.parent i).1 (t.upNode i h))
      (planarSlots ε F (t.parent i).1 (t.upNode i h))
      (fingerPerm ε F (t.parent i).1 (t.upNode i h)) swap turns g H H') :
    let m := nodeMap (planarSlots ε F (t.parent i).1 (t.upNode i h)) (t.upNode i h) (t.ownNode i h) g
    ContinuousOn m ((rowFigure ε F (t.parent i).1).node (t.upNode i h) '' closedBall 0 1) ∧
      BijOn m ((rowFigure ε F (t.parent i).1).node (t.upNode i h) '' closedBall 0 1)
        ((rowFigure ε F i.1).node (t.ownNode i h) '' closedBall 0 1) ∧
      ∀ e b, bandEnd ε F (t.parent i).1 e b = t.upNode i h → ∀ a ∈ Icc (-1 : ℝ) 1,
        m ((rowFigure ε F (t.parent i).1).band e (endTime b, a)) =
          (rowFigure ε F i.1).band (t.partner i h e) (bandFlip swap (endTime (!b), a)) := by
  have hS : planarSlots ε F i.1 (t.ownNode i h) =
      ((planarSlots ε F (t.parent i).1 (t.upNode i h)).image
        (fingerPerm ε F (t.parent i).1 (t.upNode i h))).image Fin.rev := by
    simpa [hown] using t.image_planarSlots hK i h
  refine ⟨?_, ?_, fun e b he a ha => ?_⟩
  · rw [image_node_rowFigure]
    exact hu.continuousOn_nodeMap _ _
  · rw [image_node_rowFigure, image_node_rowFigure, hS]
    exact hu.bijOn_nodeMap _ _
  obtain ⟨h₁, h₂⟩ := t.bandEnd_partner hK i h he
  obtain ⟨p₁, p₂⟩ := endAt_planarPattern ε F (t.parent i).1 e b
  obtain ⟨q₁, q₂⟩ := endAt_planarPattern ε F i.1 (t.partner i h e) (!b)
  rw [he] at p₁ p₂
  rw [h₁] at q₁ q₂
  rw [h₂, p₂, hown, Equiv.Perm.one_apply] at q₂
  rw [band_rowFigure, band_rowFigure]
  have hend : (planarPattern ε F (t.parent i).1).arcs.endAt e.1 b =
      (((t.upNode i h).1), ((planarPattern ε F (t.parent i).1).endAt e.1 b).2) := by
    rw [BlockPattern.arcs_endAt, p₁]
  have hend' : (planarPattern ε F i.1).arcs.endAt (t.partner i h e).1 (!b) =
      ((t.ownNode i h).1, (fingerPerm ε F (t.parent i).1 (t.upNode i h)
        ((planarPattern ε F (t.parent i).1).endAt e.1 b).2).rev) := by
    rw [BlockPattern.arcs_endAt, q₂, q₁]
  have hτ : ∀ n ∈ planarSlots ε F (t.parent i).1 (t.upNode i h), ∀ w : ℂ, ‖w‖ = 1 →
      fingerTwist ε F (t.parent i).1 (t.upNode i h) (slotPoint n w, -1) =
        (slotPoint (fingerPerm ε F (t.parent i).1 (t.upNode i h) n) w, -1) :=
    fun n _ w hw => (blockShape ε F (t.parent i).1).twist_slot _ n hw.le
  exact hu.nodeMap_band hτ ((mem_blockArcSet ε F _).2 e.2)
    ((mem_blockArcSet ε F _).2 (t.partner i h e).2) hend hend' rfl hS ha

end VertexTree

end Canon.ShadowRow

end
