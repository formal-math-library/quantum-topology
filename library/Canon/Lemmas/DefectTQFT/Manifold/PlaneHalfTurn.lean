/-
Half turns of small discs of the plane.
-/
import Canon.Lemmas.Analysis.CompactFamilyIsotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Half turns of discs of the plane

Turning each circle about a point by an angle which depends smoothly on the square of its radius
and vanishes outside a disc gives an isotopy of the plane supported in the disc.  An angle which
falls from `π` on a disc to `0` outside a larger one gives one whose end is the point reflection
on the smaller one.

## Main results

* `DefectTQFT.exists_isIsotopy_turn`: the turn by a given angle.
* `DefectTQFT.exists_isIsotopy_halfTurn`: the half turn.
-/

open Set Filter Real CompactFamily
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT

/-- The point `c + R t (p - c)`, `R t` the turn by the angle `t`. -/
private def turnAt (c : ℝ × ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (c.1 + (cos t * (p.1 - c.1) - sin t * (p.2 - c.2)),
    c.2 + (sin t * (p.1 - c.1) + cos t * (p.2 - c.2)))

/-- **A turn of the circles about a point is the end of an isotopy.**  The circle of the square
radius `q` turns by the angle `a q`, which vanishes for `R ^ 2 < q`. -/
theorem exists_isIsotopy_turn (c : ℝ × ℝ) {R : ℝ} (hR : 0 ≤ R) {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (h0 : ∀ q, R ^ 2 < q → a q = 0) :
    ∃ φ : ℝ → ℝ × ℝ → ℝ × ℝ,
      IsIsotopy {p : ℝ × ℝ | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ R ^ 2} φ ∧
      ∀ p : ℝ × ℝ, φ 1 p =
        (c.1 + (cos (a ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2)) * (p.1 - c.1) -
            sin (a ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2)) * (p.2 - c.2)),
          c.2 + (sin (a ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2)) * (p.1 - c.1) +
            cos (a ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2)) * (p.2 - c.2))) := by
  set q : ℝ × ℝ → ℝ := fun p => (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 with hq
  set w : ℝ × ℝ → ℝ := fun p => a (q p) with hw
  have hqs : ContDiff ℝ ∞ q := by fun_prop
  have hws : ContDiff ℝ ∞ w := ha.comp hqs
  have hturn : ∀ t p, q (turnAt c t p) = q p := fun t p => by
    simp only [hq, turnAt]
    linear_combination ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) * sin_sq_add_cos_sq t
  set φ : ℝ → ℝ × ℝ → ℝ × ℝ := fun s p => turnAt c (s * w p) p with hφ
  have hwφ : ∀ s p, w (φ s p) = w p := fun s p => by simp only [hw, hφ, hturn]
  have hinv : ∀ s p, φ (-s) (φ s p) = p := fun s p => by
    have h := sin_sq_add_cos_sq (s * w p)
    show turnAt c (-s * w (φ s p)) (φ s p) = p
    rw [hwφ, neg_mul]
    refine Prod.ext ?_ ?_ <;> simp only [hφ, turnAt, cos_neg, sin_neg]
    · linear_combination (p.1 - c.1) * h
    · linear_combination (p.2 - c.2) * h
  have hsm : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => φ z.1 z.2 := by
    have hθ : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => z.1 * w z.2 :=
      contDiff_fst.mul (hws.comp contDiff_snd)
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => z.2.1 - c.1 := by fun_prop
    have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => z.2.2 - c.2 := by fun_prop
    exact (contDiff_const.add ((hθ.cos.mul h1).sub (hθ.sin.mul h2))).prodMk
      (contDiff_const.add ((hθ.sin.mul h1).add (hθ.cos.mul h2)))
  have hd : ∀ s p, DifferentiableAt ℝ (φ s) p := fun s p =>
    ((hsm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p :)
  have hzero : ∀ p, φ 0 p = p := fun p => by simp [hφ, turnAt]
  refine ⟨φ, ⟨hsm, hzero, ?_, fun s p hp => ?_, fun s => ?_, fun s p => ?_⟩, fun p => ?_⟩
  · refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hqs.continuous continuous_const)
      ((Metric.isBounded_closedBall (x := c) (r := R)).subset fun p hp => ?_)
    have hp' : (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ R ^ 2 := hp
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨abs_le_of_sq_le_sq (by nlinarith) hR, abs_le_of_sq_le_sq (by nlinarith) hR⟩
  · have : w p = 0 := h0 _ (not_le.1 hp)
    simp [hφ, turnAt, this]
  · exact Function.bijective_iff_has_inverse.2
      ⟨φ (-s), hinv s, fun p => by simpa using hinv (-s) p⟩
  · have hne : ∀ s, (fderiv ℝ (φ s) p).det ≠ 0 := fun s h => by
      have hid : φ (-s) ∘ φ s = id := funext (hinv s)
      have h' : fderiv ℝ (φ (-s) ∘ φ s) p = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
        rw [hid]
        exact fderiv_id
      rw [fderiv_comp p (hd _ _) (hd s p)] at h'
      have hdet := congrArg ContinuousLinearMap.det h'
      rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
        show LinearMap.det (fderiv ℝ (φ s) p : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) = 0 from h, mul_zero,
        ContinuousLinearMap.det] at hdet
      exact zero_ne_one (hdet.trans LinearMap.det_id)
    have hc : Continuous fun s => (fderiv ℝ (φ s) p).det :=
      ContinuousLinearMap.continuous_det.comp
        (ContDiff.fderiv (f := φ) (g := fun _ : ℝ => p) (m := ∞) (n := 0) hsm contDiff_const
          (by simp)).continuous
    have h0 : (fderiv ℝ (φ 0) p).det = 1 := by
      rw [show φ 0 = id from funext hzero, fderiv_id]
      exact LinearMap.det_id
    by_contra hs
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hc.continuousOn
      (show (0 : ℝ) ∈ uIcc ((fderiv ℝ (φ 0) p).det) ((fderiv ℝ (φ s) p).det) from
        mem_uIcc.2 (.inr ⟨not_lt.1 hs, by rw [h0]; exact zero_le_one⟩))
    exact hne t ht
  · simp only [hφ, turnAt, hw, hq, one_mul]

/-- **A half turn of a disc is the end of an isotopy supported in a larger disc.** -/
theorem exists_isIsotopy_halfTurn (c : ℝ × ℝ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    ∃ φ : ℝ → ℝ × ℝ → ℝ × ℝ,
      IsIsotopy {p : ℝ × ℝ | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ R ^ 2} φ ∧
      ∀ p : ℝ × ℝ, (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ r ^ 2 →
        φ 1 p = (2 * c.1 - p.1, 2 * c.2 - p.2) := by
  have hgap : 0 < R ^ 2 - r ^ 2 := by nlinarith
  obtain ⟨φ, hφ, hφ1⟩ := exists_isIsotopy_turn c (hr.trans hrR.le)
    (a := fun q => π * smoothTransition ((R ^ 2 - q) / (R ^ 2 - r ^ 2)))
    (contDiff_const.mul (smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const _)))
    fun q hq => by
      rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hgap.le),
        mul_zero]
  refine ⟨φ, hφ, fun p hp => ?_⟩
  rw [hφ1]
  simp only [smoothTransition.one_of_one_le ((one_le_div hgap).2 (show R ^ 2 - r ^ 2 ≤
    R ^ 2 - ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) by linarith)), mul_one, cos_pi, sin_pi]
  refine Prod.ext ?_ ?_ <;> simp <;> ring

end DefectTQFT

end
