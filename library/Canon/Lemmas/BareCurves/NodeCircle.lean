/-
Lemmas only: the circle relation near a node.
-/
import Canon.Lemmas.BareCurves.NodeCharts
import Canon.Lemmas.BareCurves.StrandCircle

/-!
# The circle at a node

The boundary of a curve with a hole has one small circle more than that of the curve.

## Main results

* `BareCurves.IsSkeinValue.smul_eq_of_isNodeBox`: its value.
-/

open Function Homfly Set Skein Topology
open Knot.BallCurve (vec)
open scoped ContDiff Manifold

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The reflection in the second coordinate for `e = -1`, and the identity for `e = 1`. -/
private def reflection (e : ℝ) : R3 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => vec (p 0) (e * p 1) (p 2)
      map_add' := fun p q => by ext k; fin_cases k <;> simp [mul_add]
      map_smul' := fun a p => by ext k; fin_cases k <;> simp [mul_left_comm] }

private theorem reflection_apply (e : ℝ) (p : R3) : reflection e p = vec (p 0) (e * p 1) (p 2) :=
  rfl

variable {F : Set ℂ} {ι R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {part : R3 → ι} {a : ι → Rˣ} {z : R} {Φ : ClosedLink F → V} {e : ℤˣ} {ψ : R3 → R3} {r : ℝ}
  {T T' : ClosedLink F}

/-- **A link and the same link with a small circle more.** -/
theorem IsSkeinValue.smul_eq_of_isNodeBox (hΦ : IsSkeinValue part a z Φ)
    (hψ : IsNodeBox e (Homfly.thickening F) ψ) (hr : r ∈ Ioc (0 : ℝ) 2) {e' : ℤˣ}
    (hT : ∀ q ∈ T.1.points, q.1 ∉ ψ '' nodeCube)
    (hT' : T'.1.points = T.1.points ∪ pushPoints ψ '' nodeCircle e' r) :
    z • Φ T' = ((a (part (ψ 0)) : R) - ((a (part (ψ 0)))⁻¹ : Rˣ)) • Φ T := by
  have hee (e : ℤˣ) : (e : ℝ) * e = 1 := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> norm_num
  have he1 (e : ℤˣ) : |(e : ℝ)| = 1 := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> norm_num
  have hsin (e : ℤˣ) (x : ℝ) : Real.sin (e * x) = e * Real.sin x := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  have hdet : 0 < (e : ℝ) * (reflection e).det := by
    rw [det_eq_det_apply_single]
    simp [Matrix.det_fin_three, reflection_apply, hee]
  have hcube : ∀ p : R3, (∀ k, |p k| < 4) → reflection e p ∈ nodeCube := fun p hp k => by
    have h := (hp k).trans (by norm_num : (4 : ℝ) < 8)
    fin_cases k <;> simpa [reflection_apply, abs_mul, he1] using h
  let c (t : ℝ) : R3 :=
    vec (r * Real.cos (2 * Real.pi * t)) (e * (r * Real.sin (e' * (2 * Real.pi * t)))) 0
  let ϑ (t : ℝ) : ℝ := e * e' * (2 * Real.pi * t)
  have hc : ContDiff ℝ ∞ c := by
    refine Knot.BallCurve.contDiff_vec ?_ ?_ contDiff_const
    · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul (contDiff_const.mul (Real.contDiff_sin.comp
        (contDiff_const.mul (contDiff_const.mul contDiff_id))))
  have hcA (t : ℝ) : reflection e (c t) =
      vec (r * Real.cos (2 * Real.pi * t)) (r * Real.sin (e' * (2 * Real.pi * t))) 0 := by
    simp only [reflection_apply, c]
    ext k
    fin_cases k <;> simp [← mul_assoc, hee]
  have hc2 : ∀ t k, |c t k| ≤ 2 := fun t k => by
    have h {x : ℝ} (hx : |x| ≤ 1) : |r * x| ≤ 2 := by
      rw [abs_mul, abs_of_pos hr.1]
      nlinarith [hr.1, hr.2, abs_nonneg x]
    fin_cases k
    · simpa [c] using h (Real.abs_cos_le_one _)
    · simpa [c, abs_mul, he1] using h (Real.abs_sin_le_one _)
    · simp [c]
  have hN : nodeCircle e' r = pushPoints (reflection e) ''
      framedPointsOn c (fun _ => vertical) univ := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => (!₂[r * Real.cos t, r * Real.sin (e' * t), 0] : R3) := by
      refine contDiff_euclidean.2 fun k => ?_
      fin_cases k
      · exact contDiff_const.mul Real.contDiff_cos
      · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
      · exact contDiff_const
    have h2 (t : ℝ) : HasDerivAt (fun t => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    rw [AnnulusLoop.image_pushPoints_framedPointsOn (hc.differentiable (by simp)) fun t _ =>
      (reflection e).differentiableAt, nodeCircle,
      ← framedPointsOn_comp (h1.differentiable (by simp)) (fun t => (h2 t).differentiableAt)
      (fun t => by rw [(h2 t).deriv]; exact Real.two_pi_pos)
      (mul_left_surjective₀ Real.two_pi_pos.ne')]
    congr 1
    · funext t
      refine (Eq.trans (hcA t) ?_).symm
      ext k
      fin_cases k <;> simp
    · funext t
      rw [ContinuousLinearMap.fderiv]
      ext k
      fin_cases k <;> simp [reflection_apply, vertical]
  have hϑ (t : ℝ) : HasDerivAt ϑ (e * e' * (2 * Real.pi)) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).const_mul ((e : ℝ) * e')
  have hcϑ (t : ℝ) : shadow (c t) = r * Complex.exp (ϑ t * Complex.I) := by
    have h : Real.cos (ϑ t) = Real.cos (2 * Real.pi * t) ∧
        Real.sin (ϑ t) = e * Real.sin (e' * (2 * Real.pi * t)) := by
      rcases Int.units_eq_one_or e with rfl | rfl <;>
        rcases Int.units_eq_one_or e' with rfl | rfl <;> simp [ϑ]
    apply Complex.ext
    · simp [shadow, c, Complex.exp_ofReal_mul_I_re, h.1]
    · simp [shadow, c, Complex.exp_ofReal_mul_I_im, h.2, mul_left_comm]
  have hn (t : ℝ) : ‖shadow (c t)‖ = r := by
    rw [hcϑ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le]
  have hsub : ∀ q ∈ nodeCircle e' r, q.1 ∈ reflection e '' standardBall := by
    rw [hN]
    rintro _ ⟨_, ⟨t, -, _, _, _, -, -, rfl⟩, rfl⟩
    exact ⟨c t, fun k => (hc2 t k).trans (by norm_num), rfl⟩
  have hcirc : ∀ q ∈ nodeCircle e' r, q.1 ∈ nodeCube := fun q hq => by
    obtain ⟨p, hp, h⟩ := hsub q hq
    exact h ▸ hcube p fun k => (hp k).trans_lt (by norm_num)
  have hT₀ : T.1.points = T.1.points ∪ pushPoints ψ '' ∅ := by simp
  refine (hΦ.smul_eq_of_loop (hψ.isChartIn hdet hcube) (T := T) (T' := T') (c := c) (ϑ := ϑ)
    (e := e * e') hc (fun t => ?_) hc2 (contDiff_const.mul (contDiff_const.mul contDiff_id))
    (by rw [abs_mul, he1, he1, mul_one]) (fun t => ?_) (fun t => ?_) (fun t => ?_)
    (hψ.showsPicture hdet hcube hT hT₀ (by simp) (by simp))
    (hψ.showsPicture hdet hcube hT hT' hcirc (by rw [hN]))
    (agreeOff_nodeChart hT₀ hT' (by simp) fun q hq h => (h (hsub q hq)).elim)).trans ?_
  · have h1 : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
    simp only [c, hsin, h1, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have h1 : (e * e' : ℝ) * (e * e' * (2 * Real.pi)) = e * e * (e' * e') * (2 * Real.pi) := by ring
    rw [(hϑ t).deriv, h1, hee, hee]
    simpa using Real.pi_pos
  · simp only [ϑ]
    ring
  · rw [hn, ← hcϑ]
    exact ⟨fun h => hr.1.ne' (by rw [← hn t, h, norm_zero]), rfl⟩
  · rw [ballCompress_of_mem_standardBall one_pos fun k => by simp, map_zero]

end BareCurves
