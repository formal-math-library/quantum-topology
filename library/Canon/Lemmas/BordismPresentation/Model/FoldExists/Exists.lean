/-
Existence of folds.
-/
import Canon.Lemmas.BordismPresentation.Model.Fold.Basic
import Canon.Lemmas.BordismPresentation.Model.FoldExists.Fill
import Canon.Lemmas.BordismPresentation.Model.FoldExists.Map
import Canon.Lemmas.BordismPresentation.Model.FoldExists.TargetValues

/-!
# Folds exist

Every bordism `S` with a non-empty end has a fold over its reverse: the bordism on the space of a
fold, with the map of points given by two fillings of the square.

## Main results

* `BordismPresentation.Fold.foldMap_left`, `BordismPresentation.Fold.foldMap_right`: the two ends
  of the segment go to the two halves of the target.
* `BordismPresentation.Fold.exists_isFoldMap`: existence.
-/

open Set Function BordismB
open Manifold (halfLineMk halfLineCoord)
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Fold

variable {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N)
  [Nonempty (M.carrier ⊕ N.carrier)] {f g : ℝ × ℝ → ℝ × ℝ} (hf : IsEdgeFill f) (hg : IsMidFill g)

omit [Nonempty (M.carrier ⊕ N.carrier)] in
/-- The profile of a point of the incoming collar below `5/16`. -/
theorem collarProfile_edgeTime (t : Icc (0 : ℝ) 1) :
    collarProfile (halfLineCoord (halfLineMk (collarProfileInv (5 * (t : ℝ) / 16)))) =
      5 * t / 16 := by
  rw [Manifold.halfLineCoord_mk_of_nonneg (edgeTime_nonneg t),
    collarProfile_collarProfileInv (by linarith [t.2.2])]

omit [Nonempty (M.carrier ⊕ N.carrier)] in
/-- The arctangent of a point of the outgoing collar below `π/8`. -/
theorem arctan_midTime_div_pi (t : Icc (0 : ℝ) 1) :
    Real.arctan (halfLineCoord (halfLineMk (Real.tan (Real.pi * t / 8)))) / Real.pi = t / 8 := by
  rw [Manifold.halfLineCoord_mk_of_nonneg (midTime_nonneg t), arctan_midTime]
  field_simp

/-- The end `0` of the segment goes to the first half of the target. -/
theorem foldMap_left (p : S.carrier) :
    foldMap S hf hg (left, p) = foldTargetCollar S (halfLineMk 0, glueL S S.reverse p) := by
  have hπ := Real.pi_pos
  rcases exists_edgeCollar_or S p with ⟨⟨t, x⟩, rfl⟩ | ⟨⟨t, y⟩, rfl⟩ | hp
  · rw [foldMap_edgeCollar]
    refine (foldTargetCollar_zero_glueL_inCollar S
      (by rw [collarProfile_edgeTime]; linarith [t.2.2]) ?_ (squareBase_squarePoint _ x)).symm
    rw [collarProfile_edgeTime, ← hf.left t t.2]
    exact squarePos_squarePoint (hf.bijOn.mapsTo (coe_pair_mem_unitSquare (left, t))).1 x
  · rw [foldMap_midCollar]
    have h := arctan_midTime_div_pi t
    refine (foldTargetCollar_zero_glueL_outCollar S ?_ ?_ (squareBase_squarePoint _ y)).symm
    · rw [div_eq_iff hπ.ne'] at h
      rw [h]
      nlinarith [t.2.2]
    · rw [h, ← hg.left t t.2]
      exact squarePos_squarePoint (midFill_mem hg (left, t)).1 y
  · rw [foldMap_bulk S hf hg _ hp]
    exact (foldTargetCollar_zero_glueL_mid S (Prod.ext unitInterval.symm_zero rfl)).symm

/-- The end `1` of the segment goes to the second half of the target. -/
theorem foldMap_right (p : S.carrier) :
    foldMap S hf hg (right, p) = foldTargetCollar S (halfLineMk 0, glueR S S.reverse p) := by
  have hπ := Real.pi_pos
  rcases exists_edgeCollar_or S p with ⟨⟨t, x⟩, rfl⟩ | ⟨⟨t, y⟩, rfl⟩ | hp
  · rw [foldMap_edgeCollar]
    refine (foldTargetCollar_zero_glueR_inCollar S
      (by rw [collarProfile_edgeTime]; linarith [t.2.2]) ?_ (squareBase_squarePoint _ x)).symm
    rw [collarProfile_edgeTime, ← hf.right t t.2]
    exact squarePos_squarePoint (hf.bijOn.mapsTo (coe_pair_mem_unitSquare (right, t))).1 x
  · rw [foldMap_midCollar]
    have h := arctan_midTime_div_pi t
    refine (foldTargetCollar_zero_glueR_outCollar S ?_ ?_ (squareBase_squarePoint _ y)).symm
    · rw [div_eq_iff hπ.ne'] at h
      rw [h]
      nlinarith [t.2.2]
    · rw [h, ← hg.right t t.2]
      exact squarePos_squarePoint (midFill_mem hg (right, t)).1 y
  · rw [foldMap_bulk S hf hg _ hp]
    exact (foldTargetCollar_zero_glueR_mid S (Prod.ext unitInterval.symm_one rfl)).symm

/-- Every bordism with a non-empty end has a fold over its reverse. -/
theorem exists_isFoldMap :
    ∃ W q, IsFoldMap (fun p : S.carrier => (show (BordismB.reverse S).carrier from p)) W q := by
  obtain ⟨f, hf⟩ := exists_isEdgeFill
  obtain ⟨g, hg⟩ := exists_isMidFill
  exact ⟨foldBordism S, foldMap S hf hg,
    { continuous := continuous_foldMap S hf hg
      surjective := surjective_foldMap S hf hg
      eq_iff := foldMap_eq_iff S hf hg
      target_left := foldMap_left S hf hg
      target_right := foldMap_right S hf hg
      inSide := foldMap_downArm S hf hg
      source := foldMap_bottomArm S hf hg
      outSide := foldMap_upArm S hf hg }⟩

end BordismPresentation.Fold
