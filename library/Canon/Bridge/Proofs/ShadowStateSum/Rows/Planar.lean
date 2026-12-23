/-
The planar patterns under the blocks of a row.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Rows.Data
import Canon.Bridge.Proofs.ShadowStateSum.Rows.VertexTreeBands
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.CrossPicture
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.ShiftPicture
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.PlanarShadows
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.FaceTurn

/-!
# The planar pattern of a block

A cross is a theta and a shift four nested arcs, twisted below the finger `1`.  So each block has a
planar pattern with the same fingers at the ends of its used arcs, and at each finger a twist of
the coordinates that carries the planar slots onto those of the block.

## Main definitions

* `Canon.ShadowRow.RowShape.planar`, `RowShape.twist`, `RowShape.slotPerm`: the planar pattern of
  a shape, the twists and what they do to the slots.
* `Canon.ShadowRow.planarPattern`, `Canon.ShadowRow.fingerTwist`, `Canon.ShadowRow.fingerPerm`:
  the same for a block.

## Main results

* `Canon.ShadowRow.RowShape.endAt_planar`: the ends of the used arcs.
* `Canon.ShadowRow.RowShape.twist_slot`: the twist translates the slots by the permutation.
* `Canon.ShadowRow.hasPlanarShadows_planarPattern`: the planar pattern has planar shadows.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex
open Geometry.SimplicialComplex.ShadowPicture
open Canon.CraneYetter Canon.GluingSpines

namespace Canon.ShadowRow

namespace RowShape

/-- The planar pattern under a shape. -/
def planar : RowShape → BlockPattern
  | cross high a c => uncrossedPattern high a c
  | shift => unshiftedPattern
  | s => s.pattern

/-- What the twist at a finger does to the slots. -/
def slotPerm : RowShape → Fin 5 → Equiv.Perm (Fin 4)
  | cross high _ c, k =>
    if k = 1 then Equiv.swap (crossColumn high c).castSucc (crossColumn high c).succ else 1
  | shift, k => if k = 1 then Equiv.addRight 1 else 1
  | _, _ => 1

/-- The twist of the coordinates at a finger. -/
def twist : RowShape → Fin 5 → ℂ × ℝ → ℂ × ℝ
  | cross high _ c, k => if k = 1 then crossTwist (crossColumn high c) else id
  | shift, k => if k = 1 then shiftTwist else id
  | _, _ => id

/-- The used arcs of the planar pattern end at the same fingers, in the slots before the twist. -/
theorem endAt_planar (s : RowShape) (j : Fin 10) (hj : (j : ℕ) < s.arcCount) (e : Bool) :
    s.pattern.endAt j e =
      ((s.planar.endAt j e).1, s.slotPerm (s.planar.endAt j e).1 (s.planar.endAt j e).2) := by
  revert hj
  cases s with
  | theta a c => exact fun _ => rfl
  | cross h a c => revert h a c j e; decide
  | mid => exact fun _ => rfl
  | circle => exact fun _ => rfl
  | bar => exact fun _ => rfl
  | shift => revert j e; decide

/-- The used arcs of the planar pattern are planar. -/
theorem isPlanarOn_planar (s : RowShape) :
    s.planar.IsPlanarOn {j : Fin 10 | (j : ℕ) < s.arcCount} := by
  cases s with
  | theta a c => exact isPlanarOn_thetaPattern a c
  | cross h a c => exact isPlanarOn_uncrossedPattern h a c
  | mid => exact isPlanarOn_thetaMidPattern
  | circle => exact isPlanarOn_circlePattern
  | bar => exact isPlanarOn_barPattern
  | shift => exact isPlanarOn_unshiftedPattern

/-- The twist translates the disc of a slot onto that of its image. -/
theorem twist_slot (s : RowShape) (k : Fin 5) (m : Fin 4) {e : ℂ} (he : ‖e‖ ≤ 1) :
    s.twist k (slotPoint m e, -1) = (slotPoint (s.slotPerm k m) e, -1) := by
  rcases s with ⟨a, c⟩ | ⟨h, a, c⟩ | _ | _ | _ | _
  case cross =>
    by_cases hk : k = 1
    · simpa [twist, slotPerm, hk, slotPoint] using crossTwist_slot (crossColumn h c) m he
    · simp [twist, slotPerm, hk]
  case shift =>
    by_cases hk : k = 1
    · simpa [twist, slotPerm, hk, slotPoint] using shiftTwist_slot m he
    · simp [twist, slotPerm, hk]
  all_goals rfl

end RowShape

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]
  (ξ : RowBlock ε F)

/-- The planar pattern under a block, its arcs running as those of the block. -/
def planarPattern : BlockPattern :=
  (blockShape ε F ξ).planar.turn fun j ↦ (arcStrand ε F ξ j).2

/-- The twist at a finger of a block. -/
def fingerTwist (k : Fin 5) : ℂ × ℝ → ℂ × ℝ :=
  (blockShape ε F ξ).twist k

/-- What it does to the slots. -/
def fingerPerm (k : Fin 5) : Equiv.Perm (Fin 4) :=
  (blockShape ε F ξ).slotPerm k

/-- The used arcs of a block. -/
def blockArcSet : Finset (Fin 10) :=
  Finset.univ.filter fun j ↦ (j : ℕ) < (blockShape ε F ξ).arcCount

omit [Nonempty (Triangle T)] in
theorem mem_blockArcSet {j : Fin 10} :
    j ∈ blockArcSet ε F ξ ↔ (j : ℕ) < (blockShape ε F ξ).arcCount := by
  simp [blockArcSet]

theorem usedArcs_rowData_eq_blockArcSet (hK : IsSpineComplex T) (n : Triangle T → ℤ) :
    (rowData ε F hK n).usedArcs ξ = blockArcSet ε F ξ :=
  usedArcs_rowData ε F hK n ξ

/-- The ends of a band in the planar pattern. -/
theorem endAt_planarPattern (j : BlockBand ε F ξ) (e : Bool) :
    bandEnd ε F ξ j e = ((planarPattern ε F ξ).endAt j e).1 ∧
      bandSlot ε F ξ j e = fingerPerm ε F ξ (bandEnd ε F ξ j e)
        ((planarPattern ε F ξ).endAt j e).2 := by
  have h := (blockShape ε F ξ).endAt_planar j j.2 (xor e (arcStrand ε F ξ j.1).2)
  refine ⟨(congrArg Prod.fst h :), (congrArg Prod.snd h).trans ?_⟩
  have h1 : ((blockPattern ε F ξ).endAt j e).1 = _ := congrArg Prod.fst h
  simp only [fingerPerm, bandEnd, h1]
  rfl

/-- The used arcs end at used fingers. -/
theorem endAt_planarPattern_mem {j : Fin 10} (hj : j ∈ blockArcSet ε F ξ) (e : Bool) :
    ((planarPattern ε F ξ).arcs.endAt j e).1 ∈ blockFingers ε F ξ := by
  rw [BlockPattern.arcs_endAt,
    ← (endAt_planarPattern ε F ξ ⟨j, (mem_blockArcSet ε F ξ).1 hj⟩ e).1]
  exact Subtype.prop _

/-- The planar pattern has planar shadows. -/
theorem hasPlanarShadows_planarPattern :
    HasPlanarShadows (planarPattern ε F ξ).arcs (blockArcSet ε F ξ) :=
  BlockPattern.IsPlanarOn.hasPlanarShadows (by
    rw [blockArcSet, Finset.coe_filter_univ]
    exact ((blockShape ε F ξ).isPlanarOn_planar).turn _)

/-- The slots at a finger of the planar pattern. -/
def planarSlots (k : Fin 5) : Finset (Fin 4) :=
  usedSlots (planarPattern ε F ξ).arcs (blockArcSet ε F ξ) k

end Canon.ShadowRow
