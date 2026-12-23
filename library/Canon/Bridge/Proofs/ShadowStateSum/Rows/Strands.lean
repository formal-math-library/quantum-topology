import Canon.Bridge.Proofs.ShadowStateSum.Rows.Corners
import Canon.Bridge.Proofs.ShadowStateSum.Rows.SideBijection

/-!
# The strands at the sides of the row of a triangulated shadow

A side shows the strands of its pair, those of the second side mirrored and turned.  At a germ
these are the legs of its bundle, at a node the triangles before and after it on the walk.

## Main definitions

* `Canon.ShadowRow.sideStrand`: the triangle and the direction of a strand at a side.

## Main results

* `Canon.ShadowRow.sideStrand_edgeSide_singular`, `Canon.ShadowRow.sideStrand_edgeSide_regular`:
  the strands at edges.
* `Canon.ShadowRow.sideStrand_node`: the strands at the node of a walk.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame)

/-- Whether a slot at a side is used. -/
def IsSideSlot (x : RowJoint ε F × Bool) (m : Fin 4) : Prop :=
  (pairSlot x m).2 ∈ jointSlots ε F x.1

theorem mem_doubleSlots_rev (m : Fin 4) : m.rev ∈ ({1, 2} : Finset (Fin 4)) ↔ m ∈ ({1, 2} : Finset _) := by
  revert m; decide

variable [Nonempty (Triangle T)]

/-- The triangle and the direction of a strand at a side. -/
def sideStrand (x : RowJoint ε F × Bool) (m : Fin 4) : Triangle T × Bool :=
  ((jointStrand ε F x.1 (pairSlot x m).2).1, pairDir (fun c m ↦ (jointStrand ε F c m).2) x m)

theorem sideStrand_true (c : RowJoint ε F) (m : Fin 4) :
    sideStrand ε F (c, true) m = jointStrand ε F c m :=
  rfl

theorem sideStrand_false (c : RowJoint ε F) (m : Fin 4) :
    sideStrand ε F (c, false) m = flipStrand (jointStrand ε F c m.rev) :=
  rfl

omit [Nonempty (Triangle T)] [DecidableEq E] in
theorem flipStrand_spreadThree (a : Bool) (f : Fin 3 → Triangle T × Bool) (m : Fin 4) :
    flipStrand (spreadThree a f m.rev) = spreadThree (!a) (fun k ↦ flipStrand (f k.rev)) m := by
  cases a <;> fin_cases m <;> rfl

omit [Nonempty (Triangle T)] [DecidableEq E] in
theorem flipStrand_doubleStrand (l r : Triangle T) (m : Fin 4) :
    flipStrand (doubleStrand l r m.rev) = doubleStrand r l m := by
  fin_cases m <;> rfl

/-- The bundle at the edge of a germ. -/
theorem sideStrand_edgeSide_singular (g : Germ T) (d : RowJoint ε F × Bool) :
    open Classical in
    (∀ m, IsSideSlot ε F (edgeSide ε F g.1.1 g.1.2 d) m ↔
      m ∈ threeSlots (decide (F.isFirst g.1.1 g.1.2))) ∧
    sideStrand ε F (edgeSide ε F g.1.1 g.1.2 d) =
      spreadThree (decide (F.isFirst g.1.1 g.1.2)) fun k ↦
        flipStrand (legStrand ε F g ⟨edgeOrder F g.1.1 g.1.2, fun _ ↦ false⟩ k.rev) := by
  classical
  obtain ⟨⟨v, x⟩, hg⟩ := g
  dsimp only
  unfold edgeSide
  by_cases hf : F.isFirst v x
  · rw [dif_pos ⟨hg, hf⟩, decide_eq_true hf]
    refine ⟨fun m ↦ mem_threeSlots_rev false m, funext fun m ↦ ?_⟩
    rw [sideStrand_false, jointStrand, flipStrand_spreadThree, edgeOrder, if_pos hf]
    rfl
  · have hf' : F.isFirst x v := not_not.1 fun c ↦ hf ((F.isFirst_spec v x hg).2 c)
    rw [dif_neg fun c ↦ hf c.2, dif_pos ⟨isSingularEdge_swap hg, hf'⟩, decide_eq_false hf]
    refine ⟨fun m ↦ Iff.rfl, funext fun m ↦ ?_⟩
    rw [sideStrand_true, jointStrand]
    refine congrFun (congrArg (spreadThree false) (funext fun k ↦ ?_)) m
    have hs := side_edgeOrder F ⟨(v, x), hg⟩ hf k.rev
    rw [Fin.rev_rev] at hs
    dsimp only at hs
    simp only [legStrand, flipStrand, id, hs, Bool.false_eq_true, if_false, Prod.mk.injEq]
    refine ⟨congrArg toTriangle ?_, ?_⟩
    · simp [chainPoint, Finset.insert_comm]
    · obtain ⟨h₁, h₂, h₃, hface⟩ :=
        isOrderedFace_triple.1 (F.isOrderedFace_side (isSingularEdge_swap hg) k)
      have := ε.toFun_swap x v (F.side x v k)
      rcases ε.toFun_eq_one_or _
        (isOrderedFace_triple.2 ⟨h₁.symm, h₃, h₂, by rwa [Finset.insert_comm]⟩ :
          T.IsOrderedFace ![v, x, F.side x v k]) with h | h <;>
        simp [h] at this ⊢ <;> omega

variable (hK : IsSpineComplex T)
include hK

/-- The bundle of two at a node. -/
theorem sideStrand_edgeSide_regular {v y : E} (h : IsRegularEdge T v y)
    (d : RowJoint ε F × Bool) :
    (∀ m, IsSideSlot ε F (edgeSide ε F v y d) m ↔ m ∈ ({1, 2} : Finset (Fin 4))) ∧
    sideStrand ε F (edgeSide ε F v y d) =
      doubleStrand (toTriangle {v, prevPoint ε v y, y})
        (toTriangle {v, y, nextPoint ε v y}) := by
  unfold edgeSide
  rw [dif_neg fun c ↦ h.2.2 c.1, dif_neg fun c ↦ h.swap.2.2 c.1]
  by_cases hlt : WellOrderingRel v y
  · rw [dif_pos ⟨h, hlt⟩]
    refine ⟨fun m ↦ Iff.rfl, funext fun m ↦ ?_⟩
    rw [sideStrand_true, jointStrand]
    dsimp only
    rw [Finset.pair_comm y (prevPoint ε v y)]
  · rw [dif_neg fun c ↦ hlt c.2, dif_pos ⟨h.swap,
      ((trichotomous_of WellOrderingRel v y).resolve_left hlt).resolve_left h.1⟩]
    refine ⟨fun m ↦ mem_doubleSlots_rev m, funext fun m ↦ ?_⟩
    rw [sideStrand_false, jointStrand, flipStrand_doubleStrand]
    have hn : nextPoint ε y v = prevPoint ε v y := (nextPoint_eq_iff ε hK h.swap).2 (by
      rw [toFun_cyclic ε, toFun_cyclic ε]
      exact toFun_prevPoint ε hK h)
    have hp : prevPoint ε y v = nextPoint ε v y := (prevPoint_eq_iff ε hK h.swap).2 (by
      rw [toFun_cyclic ε v y]
      exact toFun_nextPoint ε hK h)
    dsimp only
    rw [hn, hp, Finset.insert_comm y v, Finset.pair_comm y (prevPoint ε v y),
      Finset.insert_comm y v]

/-- The bundle of two at a node of a walk: the triangles before and after it. -/
theorem sideStrand_node {v x y : E} {n : ℕ}
    (hreg : IsRegularEdge T v (chainPoint ε v x y (n + 1)))
    (hstep : ε.toFun ![v, chainPoint ε v x y n, chainPoint ε v x y (n + 1)] = 1)
    (d : RowJoint ε F × Bool) :
    (∀ m, IsSideSlot ε F (edgeSide ε F v (chainPoint ε v x y (n + 1)) d) m ↔
      m ∈ ({1, 2} : Finset (Fin 4))) ∧
    sideStrand ε F (edgeSide ε F v (chainPoint ε v x y (n + 1)) d) =
      doubleStrand (chainTriangle ε v x y n) (chainTriangle ε v x y (n + 1)) := by
  obtain ⟨h₁, h₂⟩ := sideStrand_edgeSide_regular ε F hK hreg d
  refine ⟨h₁, h₂.trans ?_⟩
  rw [(prevPoint_eq_iff ε hK hreg).2 hstep]
  simp [chainTriangle, chainPoint, Function.iterate_succ_apply']

end Canon.ShadowRow
