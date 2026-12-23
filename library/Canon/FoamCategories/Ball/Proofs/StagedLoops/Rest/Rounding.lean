/-
Velocities and bounds of rounded lifts.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Rounded
import Mathlib.Analysis.Convex.Deriv

/-!
# Velocities of rounded lifts

Mollification keeps the bounds of a coordinate, and makes of the absolute value a convex function.
So at a rounded corner the velocity passes monotonically from that of the segment before to that
of the segment after.

## Main results

* `FloerLinks.Sweep.mollify_coord_le`, `FloerLinks.Sweep.le_mollify_coord`: bounds are kept.
* `FloerLinks.Sweep.hasDerivAt_corner`: the velocity at a corner.
-/

noncomputable section

open Set Filter Topology AffineMap GlFoam FoamCat Knot MeasureTheory
open FloerLinks.SphereLoops
open scoped ContDiff

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable (φ : ContDiffBump (0 : ℝ))

/-- A coordinate of a mollification is the mollification of the coordinate. -/
theorem mollify_coord {q : ℝ → Space} (hq : Continuous q) (x : ℝ) (k : Fin 3) :
    mollify φ q x k = mollify φ (fun t => q t k) x := by
  rw [mollify_apply, mollify_apply]
  have := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm (integrable_mollify φ hq x)
  refine this.symm.trans (integral_congr_ae (.of_forall fun t => ?_))
  simp

/-- Mollification keeps an upper bound of a coordinate near the parameter. -/
theorem mollify_coord_le {q : ℝ → Space} (hq : Continuous q) {x C : ℝ} {k : Fin 3}
    (h : ∀ t, |t - x| ≤ φ.rOut → q t k ≤ C) : mollify φ q x k ≤ C := by
  rw [mollify_coord φ hq, mollify_apply]
  have hk : Continuous fun t => q t k := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hq
  calc ∫ t, φ.normed volume t • q (x - t) k
      ≤ ∫ t, φ.normed volume t • C := by
        refine integral_mono (integrable_mollify φ (q := fun t => q t k) hk x)
          (φ.integrable_normed.smul_const C) fun t => ?_
        by_cases ht : t ∈ Metric.ball (0 : ℝ) φ.rOut
        · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
          exact mul_le_mul_of_nonneg_left
            (h (x - t) (by rw [sub_sub_cancel_left, abs_neg]; exact ht.le)) (φ.nonneg_normed t)
        · have h0 : φ.normed volume t = 0 := by
            rw [← Function.notMem_support, φ.support_normed_eq]
            exact ht
          simp [h0]
    _ = C := by rw [integral_smul_const, φ.integral_normed, one_smul]

/-- Mollification keeps a lower bound of a coordinate near the parameter. -/
theorem le_mollify_coord {q : ℝ → Space} (hq : Continuous q) {x C : ℝ} {k : Fin 3}
    (h : ∀ t, |t - x| ≤ φ.rOut → C ≤ q t k) : C ≤ mollify φ q x k := by
  have hle := mollify_coord_le φ (q := fun t => -q t) hq.neg (x := x) (C := -C) (k := k)
    fun t ht => by simpa using h t ht
  have hneg : mollify φ (fun t => -q t) x = -mollify φ q x := by
    rw [mollify_apply, mollify_apply, ← integral_neg]
    simp only [smul_neg]
  rw [hneg] at hle
  simpa using hle

/-- The rounded absolute value is convex. -/
theorem convexOn_roundedAbs : ConvexOn ℝ univ (roundedAbs φ) := by
  have hi : ∀ z, Integrable fun u => φ.normed volume u • |z - u| :=
    integrable_mollify φ (q := fun u : ℝ => |u|) continuous_abs
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, roundedAbs, mollify_apply]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add]
  · refine integral_mono (hi _) (((hi x).const_mul a).add ((hi y).const_mul b)) fun t => ?_
    have hw := φ.nonneg_normed (μ := volume) t
    have h₁ : |a * x + b * y - t| ≤ a * |x - t| + b * |y - t| := by
      rw [show a * x + b * y - t = a * (x - t) + b * (y - t) by linear_combination t * hab]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith [mul_le_mul_of_nonneg_left h₁ hw]
  · simpa [smul_eq_mul] using (hi x).const_mul a
  · simpa [smul_eq_mul] using (hi y).const_mul b

/-- The weight of the velocity after a corner. -/
def cornerWeight (x : ℝ) : ℝ := (1 + deriv (roundedAbs φ) x) / 2

/-- The weight lies between zero and one. -/
theorem cornerWeight_mem (x : ℝ) : cornerWeight φ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_deriv_roundedAbs_le φ x)
  constructor <;> simp only [cornerWeight] <;> linarith

/-- The weight is smooth. -/
theorem differentiable_cornerWeight : Differentiable ℝ (cornerWeight φ) := by
  have h : ContDiff ℝ ∞ (roundedAbs φ) := contDiff_mollify φ continuous_abs
  have h' : ContDiff ℝ ∞ (deriv (roundedAbs φ)) := (contDiff_infty_iff_deriv.1 h).2
  exact ((h'.differentiable (by simp)).const_add 1).div_const 2

/-- The weight does not fall. -/
theorem deriv_cornerWeight_nonneg (x : ℝ) : 0 ≤ deriv (cornerWeight φ) x := by
  have hd : Differentiable ℝ (roundedAbs φ) :=
    (contDiff_mollify φ continuous_abs).differentiable (by simp)
  have hm : Monotone (deriv (roundedAbs φ)) := fun a b hab =>
    (convexOn_roundedAbs φ).monotoneOn_deriv (fun z _ => hd z) (mem_univ a) (mem_univ b) hab
  exact Monotone.deriv_nonneg fun a b hab => by
    simp only [cornerWeight]
    linarith [hm hab]

/-- Further than the radius before the corner the weight is zero. -/
theorem cornerWeight_of_lt {x : ℝ} (h : x < -φ.rOut) : cornerWeight φ x = 0 := by
  have he : roundedAbs φ =ᶠ[𝓝 x] fun t => -t := by
    filter_upwards [Iio_mem_nhds h] with t ht
    rw [mem_Iio] at ht
    rw [roundedAbs_eq φ (by rw [abs_of_neg (by linarith [φ.rOut_pos])]; linarith),
      abs_of_neg (by linarith [φ.rOut_pos])]
  simp [cornerWeight, he.deriv_eq]

/-- Further than the radius after the corner the weight is one. -/
theorem cornerWeight_of_gt {x : ℝ} (h : φ.rOut < x) : cornerWeight φ x = 1 := by
  have he : roundedAbs φ =ᶠ[𝓝 x] fun t => t := by
    filter_upwards [Ioi_mem_nhds h] with t ht
    rw [mem_Ioi] at ht
    rw [roundedAbs_eq φ (by rw [abs_of_pos (φ.rOut_pos.trans_le ht.le)]; exact ht.le),
      abs_of_pos (φ.rOut_pos.trans_le ht.le)]
  simp [cornerWeight, he.deriv_eq]

variable {D : DrawnDiagram} {n : ℕ} {P : Fin n → ℝ → Space} {comp : Fin D.numEdges → Fin n}
  {lo hi : Fin D.numEdges → ℝ}

/-- **The velocity at a corner.** -/
theorem hasDerivAt_corner (hL : Lifts D P comp lo hi) (e : Fin D.numEdges) {x : ℝ}
    (h₁ : |x - lo e| + φ.rOut < hi e - lo e)
    (h₂ : |x - lo e| + φ.rOut < hi (D.succEdge.symm e) - lo (D.succEdge.symm e)) :
    HasDerivAt (mollify φ (P (comp e)))
      ((1 - cornerWeight φ (x - lo e)) • spaceVel P comp lo hi (D.succEdge.symm e) +
        cornerWeight φ (x - lo e) • spaceVel P comp lo hi e) x := by
  have hM : Differentiable ℝ (roundedAbs φ) :=
    (contDiff_mollify φ continuous_abs).differentiable (by simp)
  set a := spaceVel P comp lo hi (D.succEdge.symm e)
  set b := spaceVel P comp lo hi e
  have hd : HasDerivAt (fun t => P (comp e) (lo e) + (t - lo e) • ((1 / 2 : ℝ) • (a + b)) +
      roundedAbs φ (t - lo e) • ((1 / 2 : ℝ) • (b - a)))
      ((1 / 2 : ℝ) • (a + b) + deriv (roundedAbs φ) (x - lo e) • ((1 / 2 : ℝ) • (b - a))) x := by
    have h := ((((hasDerivAt_id x).sub_const (lo e)).smul_const
      ((1 / 2 : ℝ) • (a + b))).const_add (P (comp e) (lo e))).add
      (((hM (x - lo e)).hasDerivAt.comp_sub_const x (lo e)).smul_const ((1 / 2 : ℝ) • (b - a)))
    exact h.congr_deriv (by rw [one_smul])
  have he : (1 - cornerWeight φ (x - lo e)) • a + cornerWeight φ (x - lo e) • b =
      (1 / 2 : ℝ) • (a + b) + deriv (roundedAbs φ) (x - lo e) • ((1 / 2 : ℝ) • (b - a)) := by
    simp only [cornerWeight]
    module
  rw [he]
  refine hd.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ t in 𝓝 x, |t - lo e| + φ.rOut ≤ hi e - lo e ∧
      |t - lo e| + φ.rOut ≤ hi (D.succEdge.symm e) - lo (D.succEdge.symm e) := by
    have hc : Continuous fun t => |t - lo e| + φ.rOut :=
      ((continuous_id.sub continuous_const).abs).add continuous_const
    exact (hc.continuousAt.eventually_le_const h₁).and (hc.continuousAt.eventually_le_const h₂)
  exact hev.mono fun t ht => hL.mollify_corner φ e ht.1 ht.2

end FloerLinks.Sweep
