/-
Frames mirrored at a given set of vertices.
-/
import Canon.Topology.PiecewiseLinear.Shadow.GermFrame
import Mathlib.GroupTheory.Perm.Sign

/-!
# Frames mirrored at a set of vertices

The planar tetrahedral graph with its nodes `0` and `2` exchanged lists at every node the three
others in the opposite order.  So reversing all the listings at a vertex, and there exchanging
these two numbers, gives a frame again: at each vertex separately the side from which the planar
graph is seen may be chosen.

## Main definitions

* `Geometry.SimplicialComplex.GermFrame.mirror`: the frame mirrored at a set of vertices.

## Main results

* `Geometry.SimplicialComplex.GermFrame.mirror_side`: its listings.
-/

noncomputable section

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}

/-- Exchanging the nodes `0` and `2` of the planar tetrahedral graph reverses all its listings. -/
theorem planarTarget_swap (p : Fin 4) (i : Fin 3) :
    planarTarget (Equiv.swap 0 2 p) i = Equiv.swap 0 2 (planarTarget p i.rev) := by
  revert p i
  decide

namespace GermFrame

open scoped Classical in
/-- The frame `F` mirrored at the vertices of `S`: the listings there are reversed, and the
numbers `0` and `2` of a true vertex exchanged. -/
def mirror (F : T.GermFrame) (S : Set E) : T.GermFrame where
  side w x := if w ∈ S then F.side w x ∘ Fin.rev else F.side w x
  isFirst := F.isFirst
  pairNumbering := F.pairNumbering
  quadNumbering w := if w ∈ S then F.quadNumbering w ∘ Equiv.swap 0 2 else F.quadNumbering w
  side_spec w x h := by
    obtain ⟨hinj, hmem⟩ := F.side_spec w x h
    split_ifs
    · exact ⟨hinj.comp Fin.rev_injective, fun y ↦ by
        rw [Fin.rev_surjective.range_comp]; exact hmem y⟩
    · exact ⟨hinj, hmem⟩
  isFirst_spec := F.isFirst_spec
  pair_spec w h := by
    obtain ⟨hr, hc⟩ := F.pair_spec w h
    refine ⟨hr, fun j ↦ ?_⟩
    split_ifs
    · simpa using hc j.rev
    · exact hc j
  quad_spec w h := by
    obtain ⟨hr, hc⟩ := F.quad_spec w h
    split_ifs with hw
    · refine ⟨by rw [EquivLike.range_comp]; exact hr, fun p q i j hp hq ↦ ?_⟩
      refine hc _ _ i.rev j.rev ?_ ?_
      · rw [planarTarget_swap, Fin.rev_rev, hp]
      · rw [planarTarget_swap, Fin.rev_rev, hq]
    · exact ⟨hr, hc⟩

/-- The listings of the mirrored frame. -/
theorem mirror_side (F : T.GermFrame) (S : Set E) (w x : E) [Decidable (w ∈ S)] :
    (F.mirror S).side w x = if w ∈ S then F.side w x ∘ Fin.rev else F.side w x := by
  simp only [mirror]
  congr

end GermFrame

end Geometry.SimplicialComplex
