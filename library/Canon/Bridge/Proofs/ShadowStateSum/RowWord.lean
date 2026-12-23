import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosureColours
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turning
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.WordColours

/-!
# The word of a row of blocks joined by bundles

A link is drawn as a sliced word from a finite family of blocks, each putting out bundles of
strands, and a finite family of joints, each with two sides. A joint takes any bundle on its first
side and the bundle turned half round on its second. The bundles of the blocks are sorted so that
the two sides of each joint meet; there a meridian goes round the first and nested caps close the
two. A shadow gives such a row: the blocks are the shapes of the links of its vertices, the joints
are the edges and the cuts of the links.

## Main definitions

* `Canon.ShadowRow.sideEnds`: the bundle at a side of a joint.
* `Canon.ShadowRow.word`: the word of the row.

## Main result

* `Canon.ShadowRow.colourStrands_word`: the word with new colours.
-/

noncomputable section

namespace Canon.ShadowRow

open SlicedTangle
open ChainMail (sortBundles meridian colourStrands_map_whisker colourStrands_sortBundles
  colourStrands_meridian)

universe u u' v z t

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {σ : Type z} [Fintype σ] [DecidableEq σ] {ν : Type t} [Fintype ν]
  (ends : σ → List (TangleEnd κ))

/-- The bundle at a side of a joint: the given one first, the bundle turned half round second. -/
def sideEnds : σ × Bool → List (TangleEnd κ)
  | (c, true) => ends c
  | (c, false) => dualEnds (ends c)

/-- The two sides of a joint. -/
def jointSides (c : σ) : List (σ × Bool) := [(c, true), (c, false)]

/-- The sides as they are capped. -/
def capRow (σ : Type z) [Fintype σ] : List (σ × Bool) :=
  Finset.univ.toList.flatMap jointSides

variable (blockSides : ν → List (σ × Bool))

/-- The sides as they leave the blocks. -/
def blockRow : List (σ × Bool) := Finset.univ.toList.flatMap blockSides

variable (block : ∀ w, SlicedTangle κ Coupon [] ((blockSides w).flatMap (sideEnds ends)))

/-- The blocks of a list side by side. -/
def blocks : ∀ ws : List ν,
    SlicedTangle κ Coupon [] ((ws.flatMap blockSides).flatMap (sideEnds ends))
  | [] => SlicedTangle.id []
  | w :: ws => ((block w).tensor (blocks ws)).copy rfl (by simp [List.flatMap_append])

/-- Nested maxima that close a bundle with the bundle turned half round. -/
def nestedCaps (s : List (TangleEnd κ)) : SlicedTangle κ Coupon (s ++ dualEnds s) [] :=
  ⟨capsWord s, isPath_capsWord s⟩

variable (dc : σ → κ)

/-- The two bundles of a joint closed, with a meridian round the first. -/
def jointCaps (c : σ) : SlicedTangle κ Coupon ((jointSides c).flatMap (sideEnds ends)) [] :=
  (((meridian (ends c) (dc c)).whiskerRight (dualEnds (ends c))).comp (nestedCaps (ends c))).copy
    (by simp [jointSides, sideEnds]) rfl

/-- The closed bundles of a list of joints side by side. -/
def caps : ∀ cs : List σ,
    SlicedTangle κ Coupon ((cs.flatMap jointSides).flatMap (sideEnds ends)) []
  | [] => SlicedTangle.id []
  | c :: cs => ((jointCaps ends dc c).tensor (caps cs)).copy (by simp [List.flatMap_append]) rfl

variable (hperm : (blockRow blockSides).Perm (capRow σ))

/-- The word of the row: the blocks, the bundles sorted, each joint closed round a meridian of
colour `dc`. -/
def word : SlicedTangle κ Coupon [] [] :=
  (blocks ends blockSides block Finset.univ.toList).comp
    ((sortBundles (sideEnds ends) (blockRow blockSides) (capRow σ) hperm).comp
      (caps ends dc Finset.univ.toList))

section Colours

variable {κ' : Type u'} {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v}
  (φ : κ → κ')

/-- The bundle of a joint with new colours. -/
abbrev newEnds (c : σ) : List (TangleEnd κ') := (ends c).map (Prod.map φ _root_.id)

omit [Fintype σ] [DecidableEq σ] in
/-- Turning a bundle half round commutes with new colours. -/
theorem map_dualEnds (s : List (TangleEnd κ)) :
    (dualEnds s).map (Prod.map φ _root_.id) = dualEnds (s.map (Prod.map φ _root_.id)) := by
  simp [dualEnds, List.map_reverse, Function.comp_def, TangleEnd.flip]

omit [Fintype σ] [DecidableEq σ] in
/-- The bundle at a side with new colours. -/
theorem map_sideEnds : ∀ x : σ × Bool,
    (sideEnds ends x).map (Prod.map φ _root_.id) = sideEnds (newEnds ends φ) x
  | (_, true) => rfl
  | (c, false) => map_dualEnds φ (ends c)

omit [Fintype σ] [DecidableEq σ] in
/-- A row of sides with new colours. -/
theorem map_flatMap_sideEnds (L : List (σ × Bool)) :
    (L.flatMap (sideEnds ends)).map (Prod.map φ _root_.id) =
      L.flatMap (sideEnds (newEnds ends φ)) := by
  simp [List.map_flatMap, map_sideEnds]

variable (block₀ : ∀ w, SlicedTangle κ (NoCoupon κ) []
  ((blockSides w).flatMap (sideEnds ends)))

/-- A block with new colours. -/
def newBlock (w : ν) :
    SlicedTangle κ' Coupon' [] ((blockSides w).flatMap (sideEnds (newEnds ends φ))) :=
  ((block₀ w).colourStrands φ).copy rfl (map_flatMap_sideEnds ends φ _)

omit [Fintype σ] [DecidableEq σ] [Fintype ν] in
/-- The row of blocks with new colours. -/
theorem colourStrands_blocks : ∀ ws : List ν,
    (blocks ends blockSides block₀ ws).slices.map (Slice.colourStrands (Coupon := Coupon') φ) =
      (blocks (newEnds ends φ) blockSides (newBlock ends blockSides φ block₀) ws).slices
  | [] => rfl
  | w :: ws => by
    simp only [blocks, newBlock, SlicedTangle.colourStrands, SlicedTangle.tensor,
      SlicedTangle.comp, SlicedTangle.copy, SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight,
      List.map_append, colourStrands_map_whisker, List.map_nil, colourStrands_blocks ws,
      map_flatMap_sideEnds]

omit [Fintype σ] [DecidableEq σ] in
/-- The closed bundles of a joint with new colours. -/
theorem colourStrands_jointCaps (c : σ) :
    (jointCaps ends dc c : SlicedTangle κ (NoCoupon κ) _ _).slices.map
        (Slice.colourStrands (Coupon := Coupon') φ) =
      (jointCaps (newEnds ends φ) (φ ∘ dc) c : SlicedTangle κ' Coupon' _ _).slices := by
  simp only [jointCaps, nestedCaps, SlicedTangle.comp, SlicedTangle.copy,
    SlicedTangle.whiskerRight, List.map_append, colourStrands_map_whisker, List.map_nil,
    colourStrands_meridian, BraidWord.colourStrands_capsWord, map_dualEnds, Function.comp_apply]

omit [Fintype σ] [DecidableEq σ] in
/-- The row of caps with new colours. -/
theorem colourStrands_caps : ∀ cs : List σ,
    (caps ends dc cs : SlicedTangle κ (NoCoupon κ) _ _).slices.map
        (Slice.colourStrands (Coupon := Coupon') φ) =
      (caps (newEnds ends φ) (φ ∘ dc) cs : SlicedTangle κ' Coupon' _ _).slices
  | [] => rfl
  | c :: cs => by
    simp only [caps, SlicedTangle.tensor, SlicedTangle.comp, SlicedTangle.copy,
      SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, List.map_append,
      colourStrands_map_whisker, List.map_nil, colourStrands_jointCaps, colourStrands_caps cs,
      map_flatMap_sideEnds]

/-- **The word with new colours** is the word of the new bundles, blocks and meridians. -/
theorem colourStrands_word :
    ((word ends blockSides block₀ dc hperm).colourStrands φ : SlicedTangle κ' Coupon' [] []) =
      word (newEnds ends φ) blockSides (newBlock ends blockSides φ block₀) (φ ∘ dc) hperm := by
  apply SlicedTangle.ext
  simp [SlicedTangle.colourStrands, word, SlicedTangle.comp, colourStrands_blocks,
    colourStrands_sortBundles, colourStrands_caps]
  rw [funext (map_sideEnds ends φ)]

end Colours

end Canon.ShadowRow
