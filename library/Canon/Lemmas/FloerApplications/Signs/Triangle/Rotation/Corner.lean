/-
A gluing at the middle corner after two turns of the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Change
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Symmetries

/-!
# The middle corner turned twice

Two turns carry the point `x` to the point `p` with `x` the image of `p` under the automorphism
applied twice.  So a potential glued at the middle corner becomes one that changes where the
coordinates `q` of `x` at that corner are early, and there it is the glued strip read at
`q + (0, 2 T)`, times the conjugate of `1 + 1/w`, `w` the half plane point of `q`.  The border of
the strip becomes the border read at those points, with the same factor and the weight.

## Main results

* `FarFloer.Signs.rotatePotential_twice_cornerGlueField`: the glued potential after two turns.
* `FarFloer.Signs.rotateTarget_twice_cornerModelBorder`: the vectors of the border after two turns.
-/

open Set Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis (cornerCoord cornerDeriv)
open FarFloer.ContactIndependence (triangleStrip triangleWeight halfPlanePoint cornerPoint
  cornerCoordinate cornerDerivative scaleBy)
open FarFloer.ContactIndependence.TriangleOrientation (stripPointAtCorner)
open scoped Real ComplexConjugate

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- Early times at the middle corner occur left of the middle line only. -/
theorem fst_lt_half_of_snd_cornerCoordinate_neg {p : ℝ × ℝ} (hp : p ∈ triangleStrip)
    (h : (cornerCoordinate p).2 < 0) : p.1 < 1 / 2 := by
  by_contra hs
  rw [not_lt] at hs
  have hre : (halfPlanePoint p).re ≤ 0 := by
    rw [ContactIndependence.halfPlanePoint_re_im p, re_ofReal_mul, exp_ofReal_mul_I_re]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos, hp.1.1.2]))
  have h1 : 1 - halfPlanePoint p ≠ 0 := sub_ne_zero.2 (halfPlanePoint_ne_one hp).symm
  have e : (cornerCoordinate p).2 =
      -(Real.log ‖(1 + halfPlanePoint p) / (1 - halfPlanePoint p)‖ / π) := snd_equivRealProd_log _
  rw [e, neg_lt_zero] at h
  refine absurd h (not_lt.2 (div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (norm_nonneg _) ?_) Real.pi_pos.le))
  rw [norm_div, div_le_one (norm_pos_iff.2 h1)]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [sub_re, add_re, one_re, sub_im, add_im, one_im]
  nlinarith

/-- At an early point of the middle corner the inverse of the derivative of the automorphism is
`1 + 1/w` times the derivative of the coordinates there. -/
theorem inv_cornerDeriv_of_neg {x : ℝ × ℝ} (hx : x ∈ triangleStrip)
    (h : (cornerCoordinate x).2 < 0) :
    (cornerDeriv 0 (equivRealProdCLM.symm x))⁻¹ * (cornerDerivative (cornerCoordinate x))⁻¹ =
      1 + (halfPlanePoint (cornerCoordinate x))⁻¹ := by
  have hc := cornerPoint_cornerCoordinate hx (fst_lt_half_of_snd_cornerCoordinate_neg hx h)
  have := cornerDeriv_corner h
  rw [hc] at this
  rw [← mul_inv, this, inv_inv]

/-- **A potential after two turns.** -/
theorem rotatePotential_twice_apply (F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) :
    rotatePotential (rotatePotential F) p =
      (scaleBy (conj (cornerDeriv 0 (equivRealProdCLM.symm (cornerCoord (cornerCoord p)))))⁻¹
        (FloerAnalysis.Gauge.mulI d)).comp (F (cornerCoord (cornerCoord p))) := by
  have hk := cornerDeriv_mul_three hp
  simp only [rotatePotential, ← ContinuousLinearMap.comp_assoc, scaleBy_mulI_comp, ← map_mul]
  congr 2
  rw [← map_inv₀, eq_inv_of_mul_eq_one_left hk]

/-- **A potential glued at the middle corner after two turns.** -/
theorem rotatePotential_twice_cornerGlueField (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    {T : ℝ} (hT : 0 < T) {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    rotatePotential (rotatePotential (cornerGlueField S S' T)) p =
      if (cornerCoordinate (cornerCoord (cornerCoord p))).2 ≤ -T then
        (scaleBy (conj (1 + (halfPlanePoint (cornerCoordinate (cornerCoord (cornerCoord p))))⁻¹))
          (FloerAnalysis.Gauge.mulI d)).comp
            (S' (stripPointAtCorner T (cornerCoord (cornerCoord p))))
      else rotatePotential (rotatePotential S) p := by
  rw [rotatePotential_twice_apply _ hp, rotatePotential_twice_apply _ hp]
  set x := cornerCoord (cornerCoord p)
  simp only [cornerGlueField]
  split_ifs with h
  · rw [← ContinuousLinearMap.comp_assoc, scaleBy_mulI_comp, ← inv_cornerDeriv_of_neg
      (mapsTo_cornerCoord (mapsTo_cornerCoord hp)) (by linarith : (cornerCoordinate x).2 < 0),
      map_mul, map_inv₀, map_inv₀]
  · rfl

/-- **The vectors of a border of the middle corner after two turns.** -/
theorem rotateTarget_twice_cornerModelBorder (v : ℝ × ℝ → Fin d → ℂ) (T : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) :
    rotateTarget d (rotateTarget d (triangleStrip.indicator fun p =>
      (Real.smoothTransition (-1 - (cornerCoordinate p).2) * triangleWeight p) •
        scaleBy (conj (cornerDerivative (cornerCoordinate p)))⁻¹ (FloerAnalysis.Gauge.mulI d)
          (v (stripPointAtCorner T p)))) p =
      (Real.smoothTransition (-1 - (cornerCoordinate (cornerCoord (cornerCoord p))).2) *
          triangleWeight p) •
        conj (1 + (halfPlanePoint (cornerCoordinate (cornerCoord (cornerCoord p))))⁻¹) •
          v (stripPointAtCorner T (cornerCoord (cornerCoord p))) := by
  have h₁ := mapsTo_cornerCoord hp
  have h₂ := mapsTo_cornerCoord h₁
  rw [rotateTarget_apply _ hp, rotateTarget_apply _ h₁, indicator_of_mem h₂, smul_smul]
  set x := cornerCoord (cornerCoord p) with hx
  rw [eq_inv_of_mul_eq_one_left (rotationFactor_mul_three hp), ← hx]
  rcases le_or_gt (-1 - (cornerCoordinate x).2) 0 with h | h
  · simp [Real.smoothTransition.zero_of_nonpos h]
  have hw : (triangleWeight x : ℂ) ≠ 0 := ofReal_ne_zero.2 (triangleWeight_pos h₂.2).ne'
  have hkc := (inv_cornerDeriv_of_neg h₂ (by linarith)).symm
  rw [rotationFactor, hx, cornerCoord_iterate_three hp, ← hx, hkc, scaleBy_mulI_apply]
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, map_mul, map_inv₀, mul_inv]
  push_cast
  field_simp

end FarFloer.Signs
