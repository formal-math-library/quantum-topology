/-
The coordinate about the round ring in the middle plane of the cube.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Cube
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# The round ring in the cube

The circle of radius `1/2` about the centre of the cube in the plane of middle depth, the
coordinate which vanishes exactly on it, and tubes around it in which the direction of the disc
coordinate `1` points to the viewer.

## Main results

* `FiniteTypeFoundations.ringCoord_eq_zero`: the coordinate vanishes on the ring only.
* `FiniteTypeFoundations.exists_front_radius`: near the ring such a tube has its parallel in
  front of the plane.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- The point of parameter `t` of the round ring. -/
def ringCore (t : ℝ) : Space :=
  !₂[Real.cos (2 * Real.pi * t) / 2, 0, Real.sin (2 * Real.pi * t) / 2]

/-- The coordinate about the ring: towards the viewer and away from the centre. -/
def ringCoord (q : Space) : ℂ :=
  ((-(q 1) : ℝ) : ℂ) + ((√(q 0 ^ 2 + q 2 ^ 2) - 1 / 2 : ℝ) : ℂ) * Complex.I

theorem continuous_ringCoord : Continuous ringCoord := by
  unfold ringCoord
  fun_prop

theorem ringCoord_ringCore (t : ℝ) : ringCoord (ringCore t) = 0 := by
  have h : (Real.cos (2 * Real.pi * t) / 2) ^ 2 + (Real.sin (2 * Real.pi * t) / 2) ^ 2 =
      (1 / 2) ^ 2 := by
    linear_combination (1 / 4 : ℝ) * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  simp only [ringCoord, ringCore, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h, Real.sqrt_sq (by norm_num)]
  simp

/-- **The coordinate vanishes on the ring only.** -/
theorem ringCoord_eq_zero {q : Space} (h : ringCoord q = 0) : ∃ t, q = ringCore t := by
  have hy : q 1 = 0 := by simpa [ringCoord] using congrArg Complex.re h
  have hr : √(q 0 ^ 2 + q 2 ^ 2) = 1 / 2 := by
    have := congrArg Complex.im h
    simp [ringCoord] at this
    linarith
  set z : ℂ := ⟨q 0, q 2⟩
  have hz : ‖z‖ = 1 / 2 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← pow_two, ← pow_two, hr]
  refine ⟨z.arg / (2 * Real.pi), PiLp.ext fun k => ?_⟩
  have hne : z ≠ 0 := fun e => by rw [e, norm_zero] at hz; norm_num at hz
  have e : 2 * Real.pi * (z.arg / (2 * Real.pi)) = z.arg := by field_simp
  fin_cases k <;> simp [ringCore, e, hy, Complex.cos_arg hne, Complex.sin_arg, hz, z]

/-- **A tube whose disc direction `1` points to the viewer along the ring has, near it, its
parallel in front of the plane.** -/
theorem exists_front_radius {J : ℝ × ℂ → Space} (hJ : ContDiff ℝ ∞ J)
    (hper : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 2 → J (t + 1, w) = J (t, w))
    (hcore : ∀ t, J (t, 0) = ringCore t) (hd : ∀ t, fderiv ℝ J (t, 0) (0, 1) 1 < 0) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ t, J (t, (ε : ℂ)) 1 < 0 := by
  let D : ℝ × ℝ → ℝ := fun p => fderiv ℝ J (p.1, (p.2 : ℂ)) (0, 1) 1
  have hD : Continuous D :=
    (PiLp.continuous_apply 2 _ 1).comp (((hJ.continuous_fderiv (by simp)).comp
      (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd))).clm_apply
        continuous_const)
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : ℝ)))
    (isOpen_lt hD continuous_const : IsOpen {p | D p < 0})
    (fun p hp => by
      show D p < 0
      rw [show p = (p.1, 0) from Prod.ext rfl hp.2]
      simpa [D] using hd p.1)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  refine ⟨min (δ / 2) 1, ⟨lt_min (half_pos hδ) one_pos, min_le_right _ _⟩, fun t => ?_⟩
  set ε := min (δ / 2) 1
  have hε : 0 < ε := lt_min (half_pos hδ) one_pos
  have hεn : ‖(ε : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    linarith [min_le_right (δ / 2) 1]
  have hp : Function.Periodic (fun s => J (s, (ε : ℂ))) 1 := fun s => hper s _ hεn
  obtain ⟨t', ht', e⟩ := hp.exists_mem_Ico₀ one_pos t
  rw [show J (t, (ε : ℂ)) = J (t', (ε : ℂ)) from e]
  have hderiv : ∀ r, HasDerivAt (fun r : ℝ => J (t', (r : ℂ)) 1) (D (t', r)) r := fun r =>
    ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1).hasFDerivAt.comp_hasDerivAt r
      ((hJ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_const r t').prodMk (hasDerivAt_id r).ofReal_comp)))
  have hanti : StrictAntiOn (fun r : ℝ => J (t', (r : ℂ)) 1) (Icc 0 ε) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 ε) (fun r _ => (hderiv r).continuousAt.continuousWithinAt)
      fun r hr => by
        rw [interior_Icc] at hr
        rw [(hderiv r).deriv]
        refine huv (mk_mem_prod (hu (Ico_subset_Icc_self ht')) (hball ?_))
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr.1]
        linarith [hr.2, min_le_left (δ / 2) 1]
  have := hanti (left_mem_Icc.2 hε.le) (right_mem_Icc.2 hε.le) hε
  simpa [hcore, ringCore] using this

end FiniteTypeFoundations

end
