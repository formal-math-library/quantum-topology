/-
Values of the class of a decorated surface on the circles of the discs around its marked points.
-/
import Canon.Lemmas.CGP.MarkDiscs
import Canon.Lemmas.AlgebraicTopology.RelativePath

/-!
# The class of a decorated surface on small circles around the marked points

Let `D` be a system of discs around the marked points of a decorated surface `S`
(`CGP.MarkDiscs`).  The class of `S` takes, on the image of the unit circle of the `i`-th disc,
the value of the meridian condition.  The circle of any radius `0 < s ≤ 1` is freely homotopic to
the unit circle in the complement of the marked points, so the class takes the same value on it,
and the opposite value on the circle run in the other direction.

## Main results

* `CGP.MarkDiscs.evalLoop_circle`: the value on the circle of radius `s`.
* `CGP.MarkDiscs.evalLoop_circle_neg`: the value on the reversed circle of radius `s`.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB Set Metric

noncomputable section

namespace CGP

namespace MarkDiscs

variable {r : ℕ} {S : DecoratedSurface r} {n : ℕ} (D : MarkDiscs S n)

/-- The point of the Euclidean plane with coordinates `cos 2πt`, `sin 2πt` has norm one. -/
theorem norm_circlePoint (t : ℝ) :
    ‖(!₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] : EuclideanSpace ℝ (Fin 2))‖
      = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp

/-- The circles of radius between `s` and `1` in the `i`-th disc, as a family of loops in the
complement of the marked points. -/
def circleHomotopy (i : Fin n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    C(unitInterval × unitInterval, ↥(MarkedPoint.pt '' S.marks)ᶜ) where
  toFun q := ⟨D.disc i (((s : ℝ) + (q.1 : ℝ) * (1 - s)) •
      !₂[Real.cos (2 * Real.pi * (q.2 : ℝ)), Real.sin (2 * Real.pi * (q.2 : ℝ))]), by
    intro hmem
    have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := q.1.2.1
    have hq1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
    have hpos : 0 < s + (q.1 : ℝ) * (1 - s) := by nlinarith
    have hle : s + (q.1 : ℝ) * (1 - s) ≤ 1 := by nlinarith
    have hnorm : ‖(s + (q.1 : ℝ) * (1 - s)) •
        (!₂[Real.cos (2 * Real.pi * (q.2 : ℝ)), Real.sin (2 * Real.pi * (q.2 : ℝ))] :
          EuclideanSpace ℝ (Fin 2))‖ = s + (q.1 : ℝ) * (1 - s) := by
      rw [norm_smul, norm_circlePoint, mul_one, Real.norm_of_nonneg hpos.le]
    have h0 := D.eq_zero_of_disc_mem (hnorm.le.trans hle) hmem
    rw [h0, norm_zero] at hnorm
    exact hpos.ne hnorm⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (D.isOpenEmbedding_disc i).continuous.comp ?_
    have h1 : Continuous fun q : unitInterval × unitInterval => s + (q.1 : ℝ) * (1 - s) := by
      fun_prop
    have h2 : Continuous fun q : unitInterval × unitInterval =>
        (!₂[Real.cos (2 * Real.pi * (q.2 : ℝ)), Real.sin (2 * Real.pi * (q.2 : ℝ))] :
          EuclideanSpace ℝ (Fin 2)) := by
      refine (PiLp.continuous_toLp 2 _).comp ?_
      refine continuous_pi fun j => ?_
      fin_cases j
      · exact Real.continuous_cos.comp (by fun_prop)
      · exact Real.continuous_sin.comp (by fun_prop)
    exact h1.smul h2

/-- The class of a decorated surface takes the value of the meridian condition on the circle of
any radius `0 < s ≤ 1` of the disc around a marked point. -/
theorem evalLoop_circle (i : Fin n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {y : ↥(MarkedPoint.pt '' S.marks)ᶜ} (γ : Path y y)
    (hγ : ∀ t : unitInterval, (γ t : S.surface.carrier) =
      D.disc i (s • !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)])) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ S.cohomologyClass =
      if (D.mark i).positive then -(D.mark i).degree else (D.mark i).degree := by
  rw [← D.evalLoop_loop i]
  refine relativeCohomology.evalLoop_eq_of_freeHomotopy _ (D.circleHomotopy i hs0 hs1) ?_ γ
    (D.loop i) ?_ ?_ S.cohomologyClass
  · intro q
    refine Subtype.ext ?_
    simp [circleHomotopy]
  · intro t
    refine Subtype.ext ?_
    rw [hγ t]
    simp [circleHomotopy]
  · intro t
    refine Subtype.ext ?_
    rw [D.loop_apply i t]
    simp [circleHomotopy]

/-- The class of a decorated surface takes the opposite of the value of the meridian condition
on the circle of any radius `0 < s ≤ 1` of the disc around a marked point, run in the negative
direction. -/
theorem evalLoop_circle_neg (i : Fin n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {y : ↥(MarkedPoint.pt '' S.marks)ᶜ} (γ : Path y y)
    (hγ : ∀ t : unitInterval, (γ t : S.surface.carrier) =
      D.disc i (s • !₂[Real.cos (2 * Real.pi * t), -Real.sin (2 * Real.pi * t)])) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ S.cohomologyClass =
      -(if (D.mark i).positive then -(D.mark i).degree else (D.mark i).degree) := by
  have h := D.evalLoop_circle i hs0 hs1 γ.symm (fun t => by
    show (γ (unitInterval.symm t) : S.surface.carrier) = _
    rw [hγ]
    have hc : Real.cos (2 * Real.pi * ((unitInterval.symm t : unitInterval) : ℝ)) =
        Real.cos (2 * Real.pi * (t : ℝ)) := by
      rw [unitInterval.coe_symm_eq, mul_sub, mul_one, Real.cos_two_pi_sub]
    have hsn : -Real.sin (2 * Real.pi * ((unitInterval.symm t : unitInterval) : ℝ)) =
        Real.sin (2 * Real.pi * (t : ℝ)) := by
      rw [unitInterval.coe_symm_eq, mul_sub, mul_one, Real.sin_two_pi_sub, neg_neg]
    rw [hc, hsn])
  rw [relativeCohomology.evalLoop_symm] at h
  rw [← h, neg_neg]

end MarkDiscs

end CGP
