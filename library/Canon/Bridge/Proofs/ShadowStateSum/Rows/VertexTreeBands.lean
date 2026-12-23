import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.Join
import Canon.Bridge.Proofs.ShadowStateSum.Rows.Components
import Canon.Bridge.Proofs.ShadowStateSum.Rows.VertexTree

/-!
# The bands of the blocks of a vertex

The bands of a block are its used arcs.  At a joint of a tree of blocks the band that goes on from
one is the arc at the same strand of the pair, with the same triangle.  The two sides see the
sheets exchanged at a joint where an odd number of its fingers are the finger `1` of a cross.

## Main definitions

* `Canon.ShadowRow.BlockBand`, `Canon.ShadowRow.bandEnd`, `Canon.ShadowRow.bandTriangle`: the
  bands, their fingers and triangles.
* `Canon.ShadowRow.VertexTree.partner`: the band that goes on at a joint.
* `Canon.ShadowRow.VertexTree.exchanged`: the parity of the crosses.

## Main results

* `Canon.ShadowRow.VertexTree.bijOn_partner`, `Canon.ShadowRow.VertexTree.bandTriangle_partner`.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines Set

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]

/-- The used arcs of a block, as a type. -/
abbrev BlockBand (ξ : RowBlock ε F) : Type :=
  {j : Fin 10 // (j : ℕ) < (blockShape ε F ξ).arcCount}

omit [Nonempty (Triangle T)] in
instance (ξ : RowBlock ε F) : Nonempty (BlockBand ε F ξ) :=
  ⟨⟨0, by rcases blockShape ε F ξ with _ | _ | _ | _ | _ | _ <;> simp [RowShape.arcCount]⟩⟩

/-- The finger at an end of a band. -/
def bandEnd (ξ : RowBlock ε F) (j : BlockBand ε F ξ) (b : Bool) : BlockNode ε F ξ :=
  ⟨((blockPattern ε F ξ).endAt j.1 b).1, (((blockShape ε F ξ).mem_strands_iff j.1 _).2 j.2).1⟩

/-- The strand at an end of a band. -/
def bandSlot (ξ : RowBlock ε F) (j : BlockBand ε F ξ) (b : Bool) : Fin 4 :=
  ((blockPattern ε F ξ).endAt j.1 b).2

/-- The triangle of a band. -/
def bandTriangle (ξ : RowBlock ε F) (j : BlockBand ε F ξ) : Triangle T :=
  (arcStrand ε F ξ j.1).1

/-- No band has both ends at one finger. -/
theorem bandEnd_not_ne (ξ : RowBlock ε F) (j : BlockBand ε F ξ) (b : Bool) :
    bandEnd ε F ξ j (!b) ≠ bandEnd ε F ξ j b := by
  intro h
  have h' := congrArg Subtype.val h
  cases b
  · exact (blockPattern ε F ξ).finger_ne j.1 h'.symm
  · exact (blockPattern ε F ξ).finger_ne j.1 h'

/-- An end is known by its finger and its strand. -/
theorem band_ext {ξ : RowBlock ε F} {j j' : BlockBand ε F ξ} {b b' : Bool}
    (h : bandEnd ε F ξ j b = bandEnd ε F ξ j' b')
    (h' : bandSlot ε F ξ j b = bandSlot ε F ξ j' b') : j = j' ∧ b = b' := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj ((blockPattern ε F ξ).bijective_endAt.1 (a₁ := (j.1, b))
    (a₂ := (j'.1, b')) (Prod.ext (congrArg Subtype.val h) h'))
  exact ⟨Subtype.ext h₁, h₂⟩

/-- The finger `1` of a cross. -/
def isCrossFinger (ξ : RowBlock ε F) (k : Fin 5) : Bool :=
  match blockShape ε F ξ with
  | .cross _ _ _ => decide (k = 1)
  | _ => false

variable (hK : IsSpineComplex T)
include hK

/-- The strand at an end of a band is used. -/
theorem isSideSlot_bandSlot (ξ : RowBlock ε F) (j : BlockBand ε F ξ) (b : Bool) :
    IsSideSlot ε F (blockSide ε F ξ (bandEnd ε F ξ j b).1) (bandSlot ε F ξ j b) :=
  (isSideSlot_blockSide ε F hK (bandEnd ε F ξ j b).2 _).2
    ((blockShape ε F ξ).mem_strands_iff j.1 _ |>.2 j.2).2

/-- Every used strand at a finger ends a band. -/
theorem exists_bandSlot {ξ : RowBlock ε F} (k : BlockNode ε F ξ) {m : Fin 4}
    (hm : IsSideSlot ε F (blockSide ε F ξ k.1) m) :
    ∃ j b, bandEnd ε F ξ j b = k ∧ bandSlot ε F ξ j b = m := by
  obtain ⟨⟨j, b⟩, e⟩ := (blockPattern ε F ξ).bijective_endAt.2 (k.1, m)
  dsimp only at e
  have e' : (blockShape ε F ξ).pattern.endAt j (xor b (arcStrand ε F ξ j).2) = (k.1, m) := e
  have hj := ((blockShape ε F ξ).mem_strands_iff j (xor b (arcStrand ε F ξ j).2)).1 (by
    rw [e']
    exact ⟨k.2, (isSideSlot_blockSide ε F hK k.2 m).1 hm⟩)
  exact ⟨⟨j, hj⟩, b, Subtype.ext (congrArg Prod.fst e), congrArg Prod.snd e⟩

/-- The triangle of a band is that of the strands at its ends. -/
theorem fst_sideStrand_band (ξ : RowBlock ε F) (j : BlockBand ε F ξ) (b : Bool) :
    (sideStrand ε F (blockSide ε F ξ (bandEnd ε F ξ j b).1) (bandSlot ε F ξ j b)).1 =
      bandTriangle ε F ξ j := by
  have h := congrArg Prod.fst (sideStrand_endAt ε F hK ξ j.2 (xor b (arcStrand ε F ξ j.1).2))
  refine h.trans ?_
  split <;> rfl

namespace VertexTree

variable {ε F} {v : E} (t : VertexTree ε F v) (i : VertexBlock ε F v) (h : i ≠ t.root)

omit hK in
/-- The band that goes on at the joint of a block from a band of its parent. -/
def partner (e : BlockBand ε F (t.parent i).1) : BlockBand ε F i.1 :=
  Classical.epsilon fun f ↦ ∃ b b', bandEnd ε F (t.parent i).1 e b = t.upNode i h ∧
    bandEnd ε F i.1 f b' = t.ownNode i h ∧
      bandSlot ε F i.1 f b' = (bandSlot ε F (t.parent i).1 e b).rev

/-- The partner of a band at the joint. -/
theorem partner_spec {e : BlockBand ε F (t.parent i).1} {b : Bool}
    (he : bandEnd ε F (t.parent i).1 e b = t.upNode i h) :
    ∃ b', bandEnd ε F i.1 (t.partner i h e) b' = t.ownNode i h ∧
      bandSlot ε F i.1 (t.partner i h e) b' = (bandSlot ε F (t.parent i).1 e b).rev := by
  have hm := isSideSlot_bandSlot ε F hK (t.parent i).1 e b
  rw [he] at hm
  have hs := (opposite_spec ε F hm).1
  rw [← t.side_ownNode i h] at hs
  obtain ⟨f, b', hf, hf'⟩ := exists_bandSlot ε F hK (t.ownNode i h) hs
  obtain ⟨c, c', hc, hc₁, hc₂⟩ := Classical.epsilon_spec
    (p := fun f ↦ ∃ b b', bandEnd ε F (t.parent i).1 e b = t.upNode i h ∧
      bandEnd ε F i.1 f b' = t.ownNode i h ∧
        bandSlot ε F i.1 f b' = (bandSlot ε F (t.parent i).1 e b).rev) ⟨f, b, b', he, hf, hf'⟩
  obtain rfl : c = b := by
    by_contra hne
    rw [(Bool.eq_not_of_ne hne : c = !b)] at hc
    exact bandEnd_not_ne ε F _ e b (hc.trans he.symm)
  exact ⟨c', hc₁, hc₂⟩

/-- Partners have one triangle. -/
theorem bandTriangle_partner {e : BlockBand ε F (t.parent i).1} {b : Bool}
    (he : bandEnd ε F (t.parent i).1 e b = t.upNode i h) :
    bandTriangle ε F i.1 (t.partner i h e) = bandTriangle ε F (t.parent i).1 e := by
  obtain ⟨b', h₁, h₂⟩ := t.partner_spec hK i h he
  rw [← fst_sideStrand_band ε F hK (t.parent i).1 e b, ← fst_sideStrand_band ε F hK i.1 _ b', h₁,
    h₂, he, t.side_ownNode i h]
  refine (opposite_spec ε F ?_).2.2
  rw [← he]
  exact isSideSlot_bandSlot ε F hK _ _ _

/-- The partners are the bands at the other finger. -/
theorem bijOn_partner : BijOn (t.partner i h)
    {e | ∃ b, bandEnd ε F (t.parent i).1 e b = t.upNode i h}
    {f | ∃ b, bandEnd ε F i.1 f b = t.ownNode i h} := by
  refine ⟨fun e ⟨b, he⟩ ↦ ?_, fun e ⟨b, he⟩ e' ⟨c, he'⟩ heq ↦ ?_, fun f ⟨b', hf⟩ ↦ ?_⟩
  · obtain ⟨b', h₁, -⟩ := t.partner_spec hK i h he
    exact ⟨b', h₁⟩
  · obtain ⟨b', h₁, h₂⟩ := t.partner_spec hK i h he
    obtain ⟨c', h₁', h₂'⟩ := t.partner_spec hK i h he'
    rw [← heq] at h₁' h₂'
    obtain rfl : b' = c' := by
      by_contra hne
      rw [(Bool.eq_not_of_ne hne : b' = !c')] at h₁
      exact bandEnd_not_ne ε F _ _ c' (h₁.trans h₁'.symm)
    exact (band_ext ε F (he.trans he'.symm) (Fin.rev_injective (h₂.symm.trans h₂'))).1
  · have hm := isSideSlot_bandSlot ε F hK i.1 f b'
    rw [hf] at hm
    have hs := (opposite_spec ε F hm).1
    rw [← t.side_upNode i h] at hs
    obtain ⟨e, b, he, he'⟩ := exists_bandSlot ε F hK (t.upNode i h) hs
    obtain ⟨c, h₁, h₂⟩ := t.partner_spec hK i h he
    exact ⟨e, ⟨b, he⟩,
      (band_ext ε F (h₁.trans hf.symm) (by rw [h₂, he', Fin.rev_rev])).1⟩

omit hK in
open Classical in
/-- Whether a block sees the two sheets exchanged. -/
def exchanged (i : VertexBlock ε F v) : Bool :=
  if h : i = t.root then false
  else xor (exchanged (t.parent i))
    (xor (isCrossFinger ε F (t.parent i).1 (t.upNode i h).1)
      (isCrossFinger ε F i.1 (t.ownNode i h).1))
termination_by t.rank i
decreasing_by exact t.rank_parent i h

omit hK [Nonempty (Triangle T)] in
theorem exchanged_of_ne : t.exchanged i = xor (t.exchanged (t.parent i))
    (xor (isCrossFinger ε F (t.parent i).1 (t.upNode i h).1)
      (isCrossFinger ε F i.1 (t.ownNode i h).1)) := by
  rw [exchanged, dif_neg h]

end VertexTree

end Canon.ShadowRow
