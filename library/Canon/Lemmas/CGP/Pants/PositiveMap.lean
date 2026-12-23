/-
Maps of space with positive determinant preserve the orientation.
-/
import Canon.Lemmas.CGP.UnitBall.Tube

/-!
# Maps of space with positive determinant preserve the orientation
-/

open scoped Manifold ContDiff Topology
open RibbonGraphB Set CategoryTheory MonoidalCategory

noncomputable section

namespace CGP.Pants

open CGP.UnitBall

/-! ### The four pieces of the chart -/

/-- A map of space whose derivative has positive determinant at a point preserves the
orientation of space there. -/
theorem preservesAt_of_det3_fderiv_pos {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ × ℝ}
    (h : 0 < det3 (fderiv ℝ f q (1, 0, 0)) (fderiv ℝ f q (0, 1, 0)) (fderiv ℝ f q (0, 0, 1))) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) f q := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_space finrank_space
    (Module.Basis.ofEquivFun spaceCoord) (Module.Basis.ofEquivFun spaceCoord) rfl rfl ?_
  have hfun : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) f q
      ((Module.Basis.ofEquivFun spaceCoord) i)) =
      fun i => fderiv ℝ f q ((Module.Basis.ofEquivFun spaceCoord) i) := by
    funext i
    rw [mfderiv_eq_fderiv]
    rfl
  have h' := det_spaceCoord_eq_det3 fun i =>
    fderiv ℝ f q ((Module.Basis.ofEquivFun spaceCoord) i)
  rw [ofEquivFun_spaceCoord_apply.1, ofEquivFun_spaceCoord_apply.2.1,
    ofEquivFun_spaceCoord_apply.2.2] at h'
  refine lt_of_lt_of_eq h ?_
  exact h'.symm.trans (congrArg (Module.Basis.ofEquivFun spaceCoord).det hfun.symm)

end CGP.Pants
