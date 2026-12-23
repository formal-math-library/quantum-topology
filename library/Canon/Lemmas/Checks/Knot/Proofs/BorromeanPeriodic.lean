/-
The Borromean rings have period three.
-/
import Canon.Lemmas.Checks.Knot.Proofs.PeriodicRotation
import Canon.Lemmas.Knot.BorromeanEllipses

/-!
# The Borromean rings are 3-periodic

The source's picture of a periodic link: three rings permuted by the rotation through a third of a
full turn about an axis away from them. A linear map of positive determinant carries the diagonal,
about which the cyclic exchange of the coordinates turns the three ellipses, to the vertical axis.

## Main results

* `Checks.isPeriodic_borromeanEllipses`.
-/

open scoped Manifold ContDiff
open Real Knot

namespace Checks

/-- The coordinates in which the cyclic exchange of the coordinates of space is a rotation about the
vertical axis. -/
noncomputable def diagonalFrame : Matrix (Fin 3) (Fin 3) ℝ :=
  !![√3, -√3, 0; 1, 1, -2; 1, 1, 1]

/-- The frame is positive. -/
theorem det_diagonalFrame_pos : 0 < diagonalFrame.det := by
  have h := sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)
  rw [diagonalFrame, Matrix.det_fin_three]
  simp
  linarith

/-- **The Borromean rings are 3-periodic.** -/
theorem isPeriodic_borromeanEllipses : borromeanEllipses.toSphere.IsPeriodic 3 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  obtain ⟨e, he⟩ := Link.exists_continuousLinearEquiv_toLin b det_diagonalFrame_pos.ne'
  have hcoe (x : EuclideanSpace ℝ (Fin 3)) :
      e x = !₂[√3 * (x 0 - x 1), x 0 + x 1 - 2 * x 2, x 0 + x 1 + x 2] := by
    rw [he]
    ext k
    fin_cases k <;>
      simp [b, diagonalFrame, Matrix.toLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      ring
  have hiso : (borromeanEllipses.mapEquiv e).IsotopicB borromeanEllipses :=
    Link.fixesIsotopyClasses_toLin_of_det_pos b det_diagonalFrame_pos _ _ fun i t => he _
  have hc : cos (2 * π / (3 : ℕ)) = -1 / 2 := by
    rw [show 2 * π / (3 : ℕ) = π - π / 3 by push_cast; ring, cos_pi_sub, cos_pi_div_three]
    norm_num
  have hs : sin (2 * π / (3 : ℕ)) = √3 / 2 := by
    rw [show 2 * π / (3 : ℕ) = π - π / 3 by push_cast; ring, sin_pi_sub, sin_pi_div_three]
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hcyc (x : EuclideanSpace ℝ (Fin 3)) : axisTurnBy 3 (e x) = e !₂[x 2, x 0, x 1] := by
    rw [hcoe, hcoe, axisTurnBy, hc, hs]
    ext k
    fin_cases k <;> simp
    · ring
    · linear_combination ((x 0 - x 1) / 2) * h3
    · ring
  have hturn (i : Fin 3) (t : ℝ) :
      axisTurnBy 3 (borromeanEllipses.mapEquiv e i t) =
        borromeanEllipses.mapEquiv e (i + 1) t := by
    refine (hcyc (borromeanEllipse i t)).trans (congrArg e ?_)
    show _ = borromeanEllipse (i + 1) t
    ext k
    fin_cases i <;> fin_cases k <;> simp [borromeanEllipse]
  refine (isPeriodic_iff_exists_rotation _).2 ⟨by norm_num, borromeanEllipses.mapEquiv e,
    hiso.symm.toSphere, ?_, ?_⟩
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
      exact Set.mem_iUnion.2 ⟨i + 1, t, (hturn i t).symm⟩
    · intro x hx
      obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
      refine ⟨borromeanEllipses.mapEquiv e (i - 1) t, Set.mem_iUnion.2 ⟨i - 1, t, rfl⟩, ?_⟩
      rw [hturn, sub_add_cancel]
  · intro x hx hax
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
    have h0 : (e (borromeanEllipse i t)) 0 = 0 := hax.1
    have h1 : (e (borromeanEllipse i t)) 1 = 0 := hax.2
    have ht := sin_sq_add_cos_sq t
    rw [hcoe] at h0 h1
    have h3' : √3 ≠ 0 := by positivity
    fin_cases i <;> simp [borromeanEllipse, h3'] at h0 h1 <;> nlinarith

end Checks
