/-
Small copies of the plane inside the unit disc.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Squeezed translations

A translation of the plane followed by a squeeze into a small disc is the translation to first
order at the point that it moves.

## Main definitions and results

* `FoamCat.KirbyColour.StatementNotions.shift`: the map, with its smoothness, its injectivity, its
  image and its derivative at the point that is moved.
-/

open scoped ContDiff
open Metric OpenPartialHomeomorph

noncomputable section

namespace FoamCat.KirbyColour.StatementNotions

/-- The radius of the small discs. -/
def discRadius : ℝ := 1 / 12

theorem discRadius_pos : 0 < discRadius := by norm_num [discRadius]

theorem discRadius_ne_zero : discRadius ≠ 0 := discRadius_pos.ne'

/-- The plane squeezed into the disc of radius `discRadius` about `q`, the point `p` going to
`q`. -/
def shift (q p w : ℂ) : ℂ :=
  q + discRadius • univUnitBall (discRadius⁻¹ • (w - p))

theorem shift_self (q p : ℂ) : shift q p p = q := by
  simp [shift, univUnitBall_apply_zero]

theorem norm_shift_sub_lt (q p w : ℂ) : ‖shift q p w - q‖ < discRadius := by
  have h : univUnitBall (discRadius⁻¹ • (w - p)) ∈ ball (0 : ℂ) 1 :=
    univUnitBall.map_source (Set.mem_univ _)
  rw [mem_ball_zero_iff] at h
  rw [shift, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg discRadius_pos.le]
  exact mul_lt_of_lt_one_right discRadius_pos h

theorem shift_injective (q p : ℂ) : Function.Injective (shift q p) := fun w w' h => by
  have h' := univUnitBall.injOn (Set.mem_univ _) (Set.mem_univ _)
    (smul_right_injective ℂ discRadius_ne_zero (add_left_cancel h))
  exact sub_left_injective (smul_right_injective ℂ (inv_ne_zero discRadius_ne_zero) h')

theorem contDiff_shift (q p : ℂ) : ContDiff ℝ ∞ (shift q p) :=
  contDiff_const.add ((contDiff_univUnitBall.comp
    ((contDiff_id.sub contDiff_const).const_smul _)).const_smul _)

/-- The squeeze has injective differential, as it has a smooth inverse on the disc. -/
theorem fderiv_shift_injective (q p w : ℂ) : Function.Injective (fderiv ℝ (shift q p) w) := by
  set g : ℂ → ℂ := fun z =>
    p + discRadius • univUnitBall.symm (discRadius⁻¹ • (z - q)) with hg
  have hz : discRadius⁻¹ • (shift q p w - q) ∈ ball (0 : ℂ) 1 := by
    rw [shift, add_sub_cancel_left, inv_smul_smul₀ discRadius_ne_zero]
    exact univUnitBall.map_source (Set.mem_univ _)
  have hd : DifferentiableAt ℝ g (shift q p w) := by
    show DifferentiableAt ℝ (fun z : ℂ =>
      p + discRadius • univUnitBall.symm (discRadius⁻¹ • (z - q))) (shift q p w)
    refine ((DifferentiableAt.const_smul ?_ discRadius).const_add p)
    refine DifferentiableAt.comp (g := univUnitBall.symm) (shift q p w) ?_ (by fun_prop)
    exact ((contDiffOn_univUnitBall_symm (E := ℂ) (n := 1)).differentiableOn
      (by simp)).differentiableAt (isOpen_ball.mem_nhds hz)
  have hcomp : g ∘ shift q p = id := funext fun z => by
    show p + discRadius • univUnitBall.symm (discRadius⁻¹ • (shift q p z - q)) = z
    rw [shift, add_sub_cancel_left, inv_smul_smul₀ discRadius_ne_zero,
      univUnitBall.left_inv (Set.mem_univ _), smul_inv_smul₀ discRadius_ne_zero,
      add_sub_cancel]
  have h := fderiv_comp w hd ((contDiff_shift q p).differentiable (by simp) w)
  rw [hcomp, fderiv_id] at h
  intro u v huv
  simpa using congrArg (fun T : ℂ →L[ℝ] ℂ => T u) h |>.trans
    ((congrArg (fderiv ℝ g (shift q p w)) huv).trans (congrArg (fun T : ℂ →L[ℝ] ℂ => T v) h).symm)

/-- At the point that is moved the squeeze is the translation to first order. -/
theorem hasFDerivAt_shift_self (q p : ℂ) :
    HasFDerivAt (shift q p) (ContinuousLinearMap.id ℝ ℂ) p := by
  have h0 : HasFDerivAt (univUnitBall : ℂ → ℂ) (ContinuousLinearMap.id ℝ ℂ) 0 := by
    have hd : DifferentiableAt ℝ (fun x : ℂ => (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹) 0 :=
      (((differentiable_id.norm_sq ℂ).const_add 1).differentiableAt.sqrt (by simp)).inv (by simp)
    have h := hd.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))
    have he : (univUnitBall : ℂ → ℂ) = fun x => (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x :=
      funext fun x => univUnitBall_apply x
    rw [he]
    simpa [Pi.smul_def'] using h
  have h1 : HasFDerivAt (fun w : ℂ => discRadius⁻¹ • (w - p))
      (discRadius⁻¹ • ContinuousLinearMap.id ℝ ℂ) p :=
    ((hasFDerivAt_id p).sub_const p).fun_const_smul discRadius⁻¹
  have h2 := ((HasFDerivAt.comp p (f := fun w : ℂ => discRadius⁻¹ • (w - p)) (g := univUnitBall)
    (by simpa using h0) h1).fun_const_smul discRadius).const_add q
  refine h2.congr_fderiv ?_
  simp [smul_smul, discRadius_ne_zero]

end FoamCat.KirbyColour.StatementNotions

end
