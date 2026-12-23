import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.Correction.Defs
import Canon.CobordismSingularities.Structured.Proofs.Extend.PushBand.Defs

/-!
# The factor of the correction

The factor is positive and continuous.  It is one away from the bands of the deeper walls, for
coordinates of the link up to the width or from four widths on, and at depth zero; near a deeper
wall it is the inverse of the rate.

## Main results

* `CobordismSingularities.Extend.correctScale_pos`: it is positive.
* `CobordismSingularities.Extend.correctScale_of_le_half`: the inverse of the rate near a wall.
* `CobordismSingularities.Extend.continuousOn_correctScale`: it is continuous.
-/

open Function Set

noncomputable section

namespace CobordismSingularities.Extend

variable {k : ℕ} {i₀ : Fin k} {A W δ h r : ℝ} {y y' : ℕ → ℝ}

/-- The weight of a band lies between zero and one. -/
theorem bandWeight_mem (A r : ℝ) : bandWeight A r ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Up to half the width the weight is one. -/
theorem bandWeight_of_le (hA : 0 < A) (h : r ≤ A / 2) : bandWeight A r = 1 := by
  have : 4 * r / A ≤ 2 := (div_le_iff₀ hA).2 (by linarith)
  rw [bandWeight, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- From three quarters of the width on the weight is zero. -/
theorem bandWeight_of_ge (hA : 0 < A) (h : 3 * A / 4 ≤ r) : bandWeight A r = 0 := by
  have : 3 ≤ 4 * r / A := (le_div_iff₀ hA).2 (by linarith)
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The weight of the corners lies between zero and one. -/
theorem cornerWeight_mem (i₀ : Fin k) (A : ℝ) (y : ℕ → ℝ) :
    cornerWeight i₀ A y ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Finset.prod_le_one (fun _ _ => sub_nonneg.2 (bandWeight_mem A _).2)
      fun _ _ => sub_le_self 1 (bandWeight_mem A _).1),
    sub_le_self 1 (Finset.prod_nonneg fun _ _ => sub_nonneg.2 (bandWeight_mem A _).2)⟩

/-- Away from all deeper walls the weight of the corners is zero. -/
theorem cornerWeight_of_ge (hA : 0 < A)
    (h : ∀ i, i₀ < i → 3 * A / 4 ≤ y (radialCoord k i)) : cornerWeight i₀ A y = 0 := by
  rw [cornerWeight, Finset.prod_eq_one fun i hi => by
    rw [bandWeight_of_ge hA (h i (Finset.mem_Ioi.1 hi)), sub_zero], sub_self]

/-- Near a deeper wall the weight of the corners is one. -/
theorem cornerWeight_of_le (hA : 0 < A) {i : Fin k} (hi : i₀ < i)
    (h : y (radialCoord k i) ≤ A / 2) : cornerWeight i₀ A y = 1 := by
  rw [cornerWeight, Finset.prod_eq_zero (Finset.mem_Ioi.2 hi)
    (by rw [bandWeight_of_le hA h, sub_self]), sub_zero]

/-- The weight depends on the deeper radial coordinates alone. -/
theorem cornerWeight_congr (h : ∀ i, i₀ < i → y (radialCoord k i) = y' (radialCoord k i)) :
    cornerWeight i₀ A y = cornerWeight i₀ A y' := by
  refine congrArg (1 - ·) (Finset.prod_congr rfl fun i hi => ?_)
  rw [h i (Finset.mem_Ioi.1 hi)]

/-- The weight of the corners is continuous. -/
theorem continuous_cornerWeight (i₀ : Fin k) (A : ℝ) : Continuous (cornerWeight i₀ A) := by
  unfold cornerWeight bandWeight
  fun_prop

/-- The factor depends on the deeper radial coordinates alone. -/
theorem correctScale_congr (h' : ∀ i, i₀ < i → y (radialCoord k i) = y' (radialCoord k i)) :
    correctScale i₀ A W δ y h = correctScale i₀ A W δ y' h := by
  rw [correctScale, correctScale, cornerWeight_congr h']

/-- The factor is positive. -/
theorem correctScale_pos (hW : 0 < W) (hδ : 0 ≤ δ) : 0 < correctScale i₀ A W δ y h := by
  have h1 := one_le_pushRate hW hδ (pushInv W δ h)
  have h2 := inv_pos.2 (one_pos.trans_le h1)
  obtain ⟨h3, h4⟩ := cornerWeight_mem i₀ A y
  have h5 : (pushRate W δ (pushInv W δ h))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  rw [correctScale]
  nlinarith

/-- Away from all deeper walls the factor is one. -/
theorem correctScale_of_ge (hA : 0 < A)
    (h' : ∀ i, i₀ < i → 3 * A / 4 ≤ y (radialCoord k i)) : correctScale i₀ A W δ y h = 1 := by
  rw [correctScale, cornerWeight_of_ge hA h', zero_mul, add_zero]

/-- Near a deeper wall the factor is the inverse of the rate. -/
theorem correctScale_of_le_half (hA : 0 < A) {i : Fin k} (hi : i₀ < i)
    (h' : y (radialCoord k i) ≤ A / 2) :
    correctScale i₀ A W δ y h = (pushRate W δ (pushInv W δ h))⁻¹ := by
  rw [correctScale, cornerWeight_of_le hA hi h', one_mul, add_sub_cancel]

/-- At depth zero the factor is one. -/
theorem correctScale_of_depth_eq_zero : correctScale i₀ A W 0 y h = 1 := by
  simp [correctScale, pushRate]

/-- Up to the width the factor is one. -/
theorem correctScale_of_le (hW : 0 < W) (hδ : δ ∈ Icc 0 (2 * W)) (h' : h ≤ W) :
    correctScale i₀ A W δ y h = 1 := by
  have h3 : h + δ ≤ 3 * W := by linarith [hδ.2]
  have he : pushInv W δ h = h + δ := by
    conv_lhs =>
      rw [show h = pushLine W δ (h + δ) by rw [pushLine_of_le hW h3, add_sub_cancel_right]]
    exact pushInv_pushLine hW hδ.1 _
  rw [correctScale, he, pushRate_of_le hW h3, inv_one, sub_self, mul_zero, add_zero]

/-- From four widths on the factor is one. -/
theorem correctScale_of_four_le (hW : 0 < W) (hδ : 0 ≤ δ) (h' : 4 * W ≤ h) :
    correctScale i₀ A W δ y h = 1 := by
  have he : pushInv W δ h = h := by
    conv_lhs => rw [← pushLine_of_ge hW h' δ]
    exact pushInv_pushLine hW hδ _
  rw [correctScale, he, pushRate_of_ge hW h', inv_one, sub_self, mul_zero, add_zero]

/-- The factor is continuous in the depth, the point and the coordinate. -/
theorem continuousOn_correctScale (i₀ : Fin k) (A : ℝ) (hW : 0 < W) :
    ContinuousOn (fun q : ℝ × ((ℕ → ℝ) × ℝ) => correctScale i₀ A W q.1 q.2.1 q.2.2)
      {q | 0 ≤ q.1} := by
  have hinv : ContinuousOn (fun q : ℝ × ((ℕ → ℝ) × ℝ) => pushInv W q.1 q.2.2) {q | 0 ≤ q.1} := by
    have h := (contDiff_pushInv (P := ℝ) hW (τ := fun e => e ^ 2) (contDiff_id.pow 2)
      fun e => sq_nonneg e).continuous.comp
        ((Real.continuous_sqrt.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd) :
          Continuous fun q : ℝ × ((ℕ → ℝ) × ℝ) => (√q.1, q.2.2))
    refine h.continuousOn.congr fun q hq => ?_
    simp only [comp_apply, Real.sq_sqrt (show (0 : ℝ) ≤ q.1 from hq)]
  refine continuousOn_const.add
    (((continuous_cornerWeight i₀ A).comp (continuous_fst.comp continuous_snd)).continuousOn.mul
      ((ContinuousOn.inv₀ ((continuous_pushRate W).comp_continuousOn
        (continuous_fst.continuousOn.prodMk hinv)) fun q hq => ?_).sub continuousOn_const))
  exact (one_pos.trans_le (one_le_pushRate hW hq _)).ne'

/-- The identity correction. -/
theorem correctLink_one (r : ℕ) (e : PointVector) : correctLink r 1 e = e := by
  simp [correctLink]

/-- Corrections compose by multiplying the factors. -/
theorem correctLink_correctLink (r : ℕ) (s t : ℝ) (e : PointVector) :
    correctLink r s (correctLink r t e) = correctLink r (s * t) e := by
  simp [correctLink, mul_assoc]

/-- A correction is linear in the vector. -/
theorem correctLink_smul_add (r : ℕ) (s c c' : ℝ) (e : ℕ → ℝ) (u u' : ℕ → ℝ) :
    (correctLink r s (e, c • u + c' • u')).2 =
      c • (correctLink r s (e, u)).2 + c' • (correctLink r s (e, u')).2 := by
  funext q
  rcases eq_or_ne q r with rfl | hq
  · simp [correctLink]; ring
  · simp [correctLink, hq]

end CobordismSingularities.Extend
