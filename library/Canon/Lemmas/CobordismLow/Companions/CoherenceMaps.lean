import Canon.Lemmas.CobordismLow.Companions.StructureRelabellings
import Canon.Lemmas.CobordismLow.Companions.Relabel

/-!
# Coherence of the structural relabellings

The relabellings that rebracket, remove an empty summand and exchange summands satisfy the
pentagon, the triangle and the hexagon equations as maps on the points of the bordisms, and the
exchange is its own inverse.

## Main results

* `CobordismLow.FramedBordism.Relabelling.eqOn_pentagon`, `eqOn_left_triangle`,
  `eqOn_middle_triangle`, `eqOn_right_triangle`, `eqOn_hexagon`, `eqOn_hexagon_symm`.
-/

open Set

noncomputable section

namespace CobordismLow

namespace FramedSurface

variable (p : SurfaceSpace)

/-- Rebracketing on the first summand. -/
theorem movePoint_assocPoint_left :
    movePoint assocPoint (surfaceTag 0 (surfaceTag 0 p)) = surfaceTag 0 p := by
  simp [movePoint_apply, surfaceTag, assocPoint]

/-- Rebracketing on the middle summand. -/
theorem movePoint_assocPoint_middle :
    movePoint assocPoint (surfaceTag 0 (surfaceTag 1 p)) = surfaceTag 1 (surfaceTag 0 p) := by
  simp [movePoint_apply, surfaceTag, assocPoint]

/-- Rebracketing on the last summand. -/
theorem movePoint_assocPoint_right :
    movePoint assocPoint (surfaceTag 1 p) = surfaceTag 1 (surfaceTag 1 p) := by
  simp [movePoint_apply, surfaceTag, assocPoint]

/-- Inverse rebracketing on the first summand. -/
theorem movePoint_assocInvPoint_left :
    movePoint assocInvPoint (surfaceTag 0 p) = surfaceTag 0 (surfaceTag 0 p) := by
  simp [movePoint_apply, surfaceTag, assocInvPoint]

/-- Inverse rebracketing on the middle summand. -/
theorem movePoint_assocInvPoint_middle :
    movePoint assocInvPoint (surfaceTag 1 (surfaceTag 0 p)) = surfaceTag 0 (surfaceTag 1 p) := by
  simp [movePoint_apply, surfaceTag, assocInvPoint]

/-- Inverse rebracketing on the last summand. -/
theorem movePoint_assocInvPoint_right :
    movePoint assocInvPoint (surfaceTag 1 (surfaceTag 1 p)) = surfaceTag 1 p := by
  simp [movePoint_apply, surfaceTag, assocInvPoint]

/-- Exchange on the first summand. -/
theorem movePoint_braidPoint_left : movePoint braidPoint (surfaceTag 0 p) = surfaceTag 1 p := by
  simp [movePoint_apply, surfaceTag, braidPoint]

/-- Exchange on the second summand. -/
theorem movePoint_braidPoint_right : movePoint braidPoint (surfaceTag 1 p) = surfaceTag 0 p := by
  simp [movePoint_apply, surfaceTag, braidPoint]

/-- Removing a tag. -/
theorem movePoint_unshiftCoords (b : ℝ) : movePoint unshiftCoords (surfaceTag b p) = p := by
  simp [movePoint_apply, surfaceTag, unshiftCoords_pointTag]

end FramedSurface

open FramedSurface

variable {X X' Y Y' Z Z' W W' : FramedPoints}

namespace FramedBordism.Relabelling

variable (M : FramedBordism X X') (N : FramedBordism Y Y') (P : FramedBordism Z Z')
  (Q : FramedBordism W W')

/-- The pentagon of rebracketings, on the points. -/
theorem eqOn_pentagon :
    EqOn (((assoc M N P).disjUnion (Relabelling.refl Q)).trans
        ((assoc M (N.disjUnion P) Q).trans ((Relabelling.refl M).disjUnion (assoc N P Q)))).toFun
      ((assoc (M.disjUnion N) P Q).trans (assoc M N (P.disjUnion Q))).toFun
      (((M.disjUnion N).disjUnion P).disjUnion Q).toSurface.carrier := by
  intro q hq
  simp only [toFun_trans, Function.comp_apply]
  rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, -, rfl⟩
  · rcases (mem_disjUnion _ _).1 hp with ⟨r, hr, rfl⟩ | ⟨r, -, rfl⟩
    · rcases (mem_disjUnion _ _).1 hr with ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩ <;>
        simp only [toFun_assoc, toFun_disjUnion_left, toFun_disjUnion_right, toFun_refl,
          movePoint_assocPoint_left, movePoint_assocPoint_middle]
    · simp only [toFun_assoc, toFun_disjUnion_left, toFun_disjUnion_right,
        movePoint_assocPoint_middle, movePoint_assocPoint_right]
  · simp only [toFun_assoc, toFun_disjUnion_right, toFun_refl, movePoint_assocPoint_right]

/-- The triangle of an empty first summand, on the points. -/
theorem eqOn_left_triangle :
    EqOn ((assoc (FramedBordism.id FramedPoints.empty) M N).trans
        (leftUnit (M.disjUnion N))).toFun
      ((leftUnit M).disjUnion (Relabelling.refl N)).toFun
      (((FramedBordism.id FramedPoints.empty).disjUnion M).disjUnion N).toSurface.carrier := by
  intro q hq
  simp only [toFun_trans, Function.comp_apply]
  rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, -, rfl⟩
  · rcases (mem_disjUnion _ _).1 hp with ⟨r, hr, rfl⟩ | ⟨r, -, rfl⟩
    · exact absurd (sheet_empty_carrier ▸ hr) (notMem_empty r)
    · simp only [toFun_assoc, toFun_leftUnit, toFun_disjUnion_left, movePoint_assocPoint_middle,
        movePoint_unshiftCoords]
  · simp only [toFun_assoc, toFun_leftUnit, toFun_disjUnion_right, toFun_refl,
      movePoint_assocPoint_right, movePoint_unshiftCoords]

/-- The triangle of an empty middle summand, on the points. -/
theorem eqOn_middle_triangle :
    EqOn ((assoc M (FramedBordism.id FramedPoints.empty) N).trans
        ((Relabelling.refl M).disjUnion (leftUnit N))).toFun
      ((rightUnit M).disjUnion (Relabelling.refl N)).toFun
      ((M.disjUnion (FramedBordism.id FramedPoints.empty)).disjUnion N).toSurface.carrier := by
  intro q hq
  simp only [toFun_trans, Function.comp_apply]
  rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, -, rfl⟩
  · rcases (mem_disjUnion _ _).1 hp with ⟨r, -, rfl⟩ | ⟨r, hr, rfl⟩
    · simp only [toFun_assoc, toFun_rightUnit, toFun_disjUnion_left, toFun_refl,
        movePoint_assocPoint_left, movePoint_unshiftCoords]
    · exact absurd (sheet_empty_carrier ▸ hr) (notMem_empty r)
  · simp only [toFun_assoc, toFun_leftUnit, toFun_disjUnion_right, toFun_refl,
      movePoint_assocPoint_right, movePoint_unshiftCoords]

/-- The triangle of an empty last summand, on the points. -/
theorem eqOn_right_triangle :
    EqOn ((assoc M N (FramedBordism.id FramedPoints.empty)).trans
        ((Relabelling.refl M).disjUnion (rightUnit N))).toFun
      (rightUnit (M.disjUnion N)).toFun
      ((M.disjUnion N).disjUnion (FramedBordism.id FramedPoints.empty)).toSurface.carrier := by
  intro q hq
  simp only [toFun_trans, Function.comp_apply]
  rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · rcases (mem_disjUnion _ _).1 hp with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩ <;>
      simp only [toFun_assoc, toFun_rightUnit, toFun_disjUnion_left, toFun_disjUnion_right,
        toFun_refl, movePoint_assocPoint_left, movePoint_assocPoint_middle,
        movePoint_unshiftCoords]
  · exact absurd (sheet_empty_carrier ▸ hp) (notMem_empty p)

/-- The hexagon of rebracketings and exchanges, on the points. -/
theorem eqOn_hexagon :
    EqOn ((assoc M N P).trans ((braid M (N.disjUnion P)).trans (assoc N P M))).toFun
      (((braid M N).disjUnion (Relabelling.refl P)).trans
        ((assoc N M P).trans ((Relabelling.refl N).disjUnion (braid M P)))).toFun
      ((M.disjUnion N).disjUnion P).toSurface.carrier := by
  intro q hq
  simp only [toFun_trans, Function.comp_apply]
  rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, -, rfl⟩
  · rcases (mem_disjUnion _ _).1 hp with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩ <;>
      simp only [toFun_assoc, toFun_braid, toFun_disjUnion_left, toFun_disjUnion_right, toFun_refl,
        movePoint_assocPoint_left, movePoint_assocPoint_middle, movePoint_assocPoint_right,
        movePoint_braidPoint_left, movePoint_braidPoint_right]
  · simp only [toFun_assoc, toFun_braid, toFun_disjUnion_right, toFun_refl,
      movePoint_assocPoint_middle, movePoint_assocPoint_right, movePoint_braidPoint_right]

/-- The hexagon of inverse rebracketings and exchanges, on the points. -/
theorem eqOn_hexagon_symm :
    EqOn ((assoc M N P).symm.trans ((braid (M.disjUnion N) P).trans (assoc P M N).symm)).toFun
      (((Relabelling.refl M).disjUnion (braid N P)).trans
        ((assoc M P N).symm.trans ((braid M P).disjUnion (Relabelling.refl N)))).toFun
      (M.disjUnion (N.disjUnion P)).toSurface.carrier := by
  intro q hq
  simp only [toFun_trans, Function.comp_apply]
  rcases (mem_disjUnion _ _).1 hq with ⟨p, -, rfl⟩ | ⟨p, hp, rfl⟩
  · simp only [toFun_assoc_symm, toFun_braid, toFun_disjUnion_left, toFun_refl,
      movePoint_assocInvPoint_left, movePoint_assocInvPoint_middle, movePoint_braidPoint_left]
  · rcases (mem_disjUnion _ _).1 hp with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩ <;>
      simp only [toFun_assoc_symm, toFun_braid, toFun_disjUnion_left, toFun_disjUnion_right,
        toFun_refl, movePoint_assocInvPoint_left, movePoint_assocInvPoint_middle,
        movePoint_assocInvPoint_right, movePoint_braidPoint_left, movePoint_braidPoint_right]

end FramedBordism.Relabelling

end CobordismLow
