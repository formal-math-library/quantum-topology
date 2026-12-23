/-
The double saddle occurs: an ellipsoid slides through a sphere that it touches.
-/
import Canon.Lemmas.Checks.Roseman.Ellipsoids

/-!
# The double saddle

The ellipsoid `4x² + y² + (z + m)² = 4` touches the unit sphere from inside and outside at once in
the point `(0, 0, 1)` when `m = 1`.  Sliding it along its axis is the move at which two double
curves meet in a saddle.

## Main results

* `Checks.Roseman.isRosemanMove_doubleSaddle`
-/

noncomputable section

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter SurfaceKnot Module

namespace Checks.Roseman

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The semi-axes of the sphere and the ellipsoid. -/
def saddleAxes : Fin 2 → Fin 3 → ℝ := ![![1, 1, 1], ![1, 2, 2]]

/-- The centres of the sphere and the ellipsoid. -/
def saddleCentre (s : ℝ) : Fin 2 → Fin 3 → ℝ := ![![0, 0, 0], ![0, 0, -(1 / 2 + s)]]

/-- The coordinates of three-space at the double saddle. -/
def doubleSaddleChart (p : ℝ × E3) : E3 :=
  !₂[p.2 0 * √(3 - 8 * (1 / 2 + p.1) / (p.2 2 + (1 / 2 + p.1) + 2)),
    p.2 1 * √(2 * (1 / 2 + p.1) / (p.2 2 + (1 / 2 + p.1) + 2)),
    1 - p.2 0 ^ 2 - p.2 1 ^ 2 - p.2 2 ^ 2]

/-- The sphere and the ellipsoid are in general position except at the event. -/
theorem areGeneric_doubleSaddle {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {y : E3}
    (hy : s ≠ 1 / 2 ∨ y ≠ !₂[0, 0, 1]) : AreGeneric saddleAxes (saddleCentre s) y where
  double i j hij hi hj h0 := by
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simp only [OnEllipsoid, saddleAxes, saddleCentre, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hi hj
    have h1 := congrArg (fun z : E3 => z 0) h0
    have h2 := congrArg (fun z : E3 => z 1) h0
    simp [cross₃_apply_zero, cross₃_apply_one, ellipsoidNormal, saddleAxes, saddleCentre] at h1 h2
    have hm : 0 < 1 / 2 + s := by linarith [hs.1]
    have y1 : y 1 = 0 := by
      have : y 1 * (1 / 2 + s) = 0 := by linear_combination 4 * h1
      exact (mul_eq_zero.1 this).resolve_right hm.ne'
    have h3 : y 0 * (3 * y 2 - (1 / 2 + s)) = 0 := by linear_combination 4 * h2
    rw [y1] at hi hj
    rcases mul_eq_zero.1 h3 with y0 | h4
    · rw [y0] at hi hj
      have h5 : (y 2 - 1) * (y 2 + 1) = 0 := by linear_combination hi
      rcases mul_eq_zero.1 h5 with h6 | h6
      · have y2 : y 2 = 1 := by linarith
        have hs' : s = 1 / 2 := by
          rw [y2] at hj
          nlinarith
        refine hy.elim (fun e => e hs') fun e => e ?_
        ext i
        fin_cases i
        · exact y0
        · exact y1
        · exact y2
      · rw [show y 2 = -1 by linarith] at hj
        nlinarith [hs.2]
    · rw [show y 2 = (1 / 2 + s) / 3 by linarith] at hi hj
      nlinarith [mul_pos hm hm]
  triple i j k hij hjk := by omega
  no_quadruple i j k l hij hjk hkl := by omega

/-- The quotients in the coordinates are smooth near the event. -/
theorem contDiffAt_ratio (r : ℝ) : ContDiffAt ℝ ∞ (fun p : ℝ × E3 =>
    r * (1 / 2 + p.1) / (p.2 2 + (1 / 2 + p.1) + 2)) (1 / 2, !₂[0, 0, 1]) :=
  ContDiffAt.div (by fun_prop) (by fun_prop) (by simp; norm_num)

/-- The coordinates are smooth near the event. -/
theorem contDiffAt_doubleSaddleChart :
    ContDiffAt ℝ ∞ doubleSaddleChart (1 / 2, !₂[0, 0, 1]) := by
  have h1 := contDiffAt_ratio
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact ContDiffAt.mul (by fun_prop) ((contDiffAt_const.sub (h1 8)).sqrt (by simp; norm_num))
  · exact ContDiffAt.mul (by fun_prop) ((h1 2).sqrt (by simp; norm_num))
  · simp [doubleSaddleChart]
    fun_prop

/-- **The double saddle occurs.** -/
theorem isRosemanMove_doubleSaddle : ∃ K K' : SurfaceKnot (ThreeSpheres.S ⊕ ThreeSpheres.S),
    IsRosemanMove .doubleSaddle K K' := by
  have hd : ∀ i k, saddleAxes i k ≠ 0 := by
    intro i k
    fin_cases i <;> fin_cases k <;> simp [saddleAxes]
  refine ⟨_, _, isSpheres_one.cons.isRosemanMove_stack
    (ThreeSpheres.sumOrientation (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2)) hd
    (v := saddleCentre) (fun k => ?_) (fun s i hi => ?_) !₂[0, 0, 1]
    (fun s hs y hy => areGeneric_doubleSaddle hs hy) fun K hK => ?_⟩
  · fin_cases k <;> simp [saddleCentre] <;> fun_prop
  · fin_cases i
    · simp [saddleCentre]
    · exact absurd rfl hi
  · refine isSpheres_one.cons.hasEvent_ellipsoids (T := .doubleSaddle) (v := saddleCentre) hd
      (fun i k => ?_) hK (fun i => ?_) (τ := fun s => (s - 1 / 2) * (5 / 2 - s)) (by norm_num)
      (by fun_prop) ?_ (Ψ := doubleSaddleChart) ?_ ?_ (fun v hv => ?_) (fun _ => coords 0 1)
      fun i => ?_
    · change Fin 2 at i
      fin_cases i <;> fin_cases k <;> simp [saddleCentre] <;> fun_prop
    · change Fin 2 at i
      fin_cases i
      · simp [OnEllipsoid, saddleAxes, saddleCentre]
      · simp [OnEllipsoid, saddleAxes, saddleCentre]
        norm_num
    · have h1 := (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).fun_mul
        ((hasDerivAt_id (1 / 2 : ℝ)).const_sub (5 / 2))).deriv
      simp only [id] at h1
      rw [h1]
      norm_num
    · exact contDiffAt_doubleSaddleChart
    · ext i
      fin_cases i <;> simp [doubleSaddleChart]
    · have hd : DifferentiableAt ℝ (fun q => doubleSaddleChart (1 / 2, q)) !₂[0, 0, 1] :=
        (contDiffAt_doubleSaddleChart.comp !₂[0, 0, 1]
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      have hp := hasFDerivAt_coord
      have hr : ∀ r : ℝ, DifferentiableAt ℝ (fun q : E3 =>
          r * (1 / 2 + 1 / 2) / (q 2 + (1 / 2 + 1 / 2) + 2)) !₂[0, 0, 1] := fun r =>
        ((contDiffAt_ratio r).comp !₂[0, 0, 1]
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      have h0 := apply_eq_zero_of_fderiv_eq_zero hd hv (i := 0) (hasFDerivAt_coord_mul (by simp)
        (((hr 8).const_sub 3).sqrt (by simp; norm_num)))
      have h1 := apply_eq_zero_of_fderiv_eq_zero hd hv (i := 1) (hasFDerivAt_coord_mul (by simp)
        ((hr 2).sqrt (by simp; norm_num)))
      have h2 := apply_eq_zero_of_fderiv_eq_zero hd hv (i := 2)
        (((((hp _ 0).pow 2).const_sub 1).fun_sub ((hp _ 1).pow 2)).fun_sub ((hp _ 2).pow 2))
      simp at h0 h1 h2
      ext i
      fin_cases i
      · exact h0.resolve_left (Real.sqrt_ne_zero'.2 (by norm_num))
      · exact h1.resolve_left (Real.sqrt_ne_zero'.2 (by norm_num))
      · exact h2
    · change Fin 2 at i
      fin_cases i
      · refine Eventually.of_forall fun p hp => ?_
        show _ = (!₂[_, _, 0] : E3)
        simp [OnEllipsoid, saddleAxes, saddleCentre] at hp
        ext k
        fin_cases k
        · rfl
        · rfl
        · simp [doubleSaddleChart]
          linarith
      · have hpos : ∀ᶠ p : ℝ × E3 in 𝓝 (1 / 2, !₂[0, 0, 1]),
            0 < 3 - 8 * (1 / 2 + p.1) / (p.2 2 + (1 / 2 + p.1) + 2) ∧
              0 < 2 * (1 / 2 + p.1) / (p.2 2 + (1 / 2 + p.1) + 2) := by
          refine ((contDiffAt_const.sub (contDiffAt_ratio 8)).continuousAt.eventually
            (lt_mem_nhds ?_)).and
              ((contDiffAt_ratio 2).continuousAt.eventually (lt_mem_nhds ?_)) <;>
            simp <;> norm_num
        filter_upwards [hpos] with p hp' hp
        show _ = (!₂[_, _, _ ^ 2 - _ ^ 2 + _] : E3)
        simp [OnEllipsoid, saddleAxes, saddleCentre] at hp
        ext k
        fin_cases k
        · rfl
        · rfl
        · have hne : p.2 2 + (1 / 2 + p.1) + 2 ≠ 0 := fun e => by
            have := hp'.2
            rw [e, div_zero] at this
            exact lt_irrefl _ this
          show 1 - p.2 0 ^ 2 - p.2 1 ^ 2 - p.2 2 ^ 2 =
            (p.2 0 * √(3 - 8 * (1 / 2 + p.1) / (p.2 2 + (1 / 2 + p.1) + 2))) ^ 2 -
              (p.2 1 * √(2 * (1 / 2 + p.1) / (p.2 2 + (1 / 2 + p.1) + 2))) ^ 2 +
              (p.1 - 1 / 2) * (5 / 2 - p.1)
          rw [mul_pow, mul_pow, Real.sq_sqrt hp'.1.le, Real.sq_sqrt hp'.2.le]
          have hp2 : 4 * p.2 0 ^ 2 + p.2 1 ^ 2 + (p.2 2 + (1 / 2 + p.1)) ^ 2 = 4 := by
            linear_combination 4 * hp
          rw [show (p.1 - 1 / 2) * (5 / 2 - p.1) = (1 / 2 + p.1 - 1) * (3 - (1 / 2 + p.1)) by ring]
          generalize 1 / 2 + p.1 = m at hne hp2 ⊢
          field_simp
          linear_combination -(p.2 2 - m + 2) * hp2

end Checks.Roseman

end
