/-
Real Möbius transformations of the round sphere.
-/
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.SphereModel

/-!
# Real Möbius transformations of the round sphere

In the stereographic coordinate `z` of the round sphere the map `z ↦ (z + s) / (1 - t z)` is
given by quotients of polynomials in the coordinates of space, so it depends smoothly on `s`,
`t` and the point as long as `1 + s t` is not zero.

## Main definitions

* `Checks.SphereFour.moebius`: the transformation for `s = x` and `t = x y²`.

## Main results

* `Checks.SphereFour.contMDiff_moebius`: it is smooth in all variables.
* `Checks.SphereFour.moebius_planeToSphere`: the reading in the stereographic coordinate.
-/

noncomputable section

open Set Function Metric Complex
open scoped Manifold ContDiff
open Export.SphereFour (RoundSphere planeToSphere liftPoint north)

namespace Checks.SphereFour

/-- The common denominator of the coordinates of the image. -/
def moebiusDen (s t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 + t ^ 2) * (1 + x 2) + (1 + s ^ 2) * (1 - x 2) + 2 * (s - t) * x 0

/-- The image of a point of the sphere under `z ↦ (z + s) / (1 - t z)`. -/
def moebiusPoint (s t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * (s * (1 - x 2) - t * (1 + x 2) + (1 - s * t) * x 0) / moebiusDen s t x,
    2 * (1 + s * t) * x 1 / moebiusDen s t x,
    ((1 - t ^ 2) * (1 + x 2) - (1 - s ^ 2) * (1 - x 2) + 2 * (s + t) * x 0) / moebiusDen s t x]

/-- The equation of the sphere. -/
theorem sphere_eq (x : RoundSphere) : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
  have h := x.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three,
    Real.sqrt_eq_one] at h
  simpa using h

/-- On the sphere the denominator is positive. -/
theorem moebiusDen_pos {s t : ℝ} (h : 1 + s * t ≠ 0) (x : RoundSphere) :
    0 < moebiusDen s t x.1 := by
  have hx := sphere_eq x
  have hs : 0 < (1 + s * t) ^ 2 := by positivity
  set a := x.1 0
  set b := x.1 2
  have h1 : a ^ 2 + b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x.1 1)]
  have e : moebiusDen s t x.1 = (2 + s ^ 2 + t ^ 2) - (t - s) * (2 * a - (s + t) * b) := by
    simp only [moebiusDen, a, b]
    ring
  rw [e, sub_pos]
  refine lt_of_abs_lt (abs_lt_of_sq_lt_sq ?_ (by positivity))
  have h2 : (2 * a - (s + t) * b) ^ 2 ≤ 4 + (s + t) ^ 2 := by
    nlinarith [sq_nonneg (2 * b + (s + t) * a), mul_nonneg (sub_nonneg.2 h1)
      (by positivity : (0 : ℝ) ≤ 4 + (s + t) ^ 2)]
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (t - s))]

/-- The image lies on the sphere. -/
theorem moebiusPoint_mem {s t : ℝ} (h : 1 + s * t ≠ 0) (x : RoundSphere) :
    moebiusPoint s t x.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hx := sphere_eq x
  have hd := (moebiusDen_pos h x).ne'
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
  simp only [Real.norm_eq_abs, sq_abs]
  simp [moebiusPoint]
  field_simp
  simp only [moebiusDen]
  linear_combination (4 * (1 + s * t) ^ 2) * hx

/-- The determinant of the transformations is positive. -/
theorem moebius_det_ne (x y : ℝ) : 1 + x * (x * y ^ 2) ≠ 0 := by
  have : 0 ≤ x * (x * y ^ 2) := by
    rw [← mul_assoc]
    exact mul_nonneg (mul_self_nonneg x) (sq_nonneg y)
  linarith

/-- The Möbius transformation `z ↦ (z + x) / (1 - x y² z)` of the round sphere. -/
def moebius (x y : ℝ) (p : RoundSphere) : RoundSphere :=
  ⟨_, moebiusPoint_mem (moebius_det_ne x y) p⟩

/-- Changing the sign of the first parameter gives the inverse transformation. -/
theorem moebius_neg (x y : ℝ) (p : RoundSphere) : moebius (-x) y (moebius x y p) = p := by
  have hd := (moebiusDen_pos (moebius_det_ne x y) p).ne'
  have hd' := (moebiusDen_pos (moebius_det_ne (-x) y) (moebius x y p)).ne'
  set q := moebius x y p with hq
  set D := moebiusDen x (x * y ^ 2) p.1 with hD
  set D' := moebiusDen (-x) (-x * y ^ 2) q.1 with hD'
  set t := x * y ^ 2 with ht
  have ht' : -x * y ^ 2 = -t := by rw [ht, neg_mul]
  have e0 : q.1 0 * D = 2 * (x * (1 - p.1 2) - t * (1 + p.1 2) + (1 - x * t) * p.1 0) :=
    div_mul_cancel₀ _ hd
  have e1 : q.1 1 * D = 2 * (1 + x * t) * p.1 1 := div_mul_cancel₀ _ hd
  have e2 : q.1 2 * D = (1 - t ^ 2) * (1 + p.1 2) - (1 - x ^ 2) * (1 - p.1 2) +
      2 * (x + t) * p.1 0 := div_mul_cancel₀ _ hd
  rw [ht'] at hD'
  simp only [moebiusDen] at hD hD'
  have e : D' * D = 4 * (1 + x * t) ^ 2 := by
    rw [hD']
    linear_combination (2 * (t - x)) * e0 + (t ^ 2 - x ^ 2) * e2 + (2 + t ^ 2 + x ^ 2) * hD
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · change 2 * (-x * (1 - q.1 2) - -x * y ^ 2 * (1 + q.1 2) + (1 - -x * (-x * y ^ 2)) * q.1 0) /
      D' = p.1 0
    rw [div_eq_iff hd', ht']
    refine mul_right_cancel₀ hd ?_
    rw [mul_assoc (p.1 0), e]
    linear_combination (2 * (1 - x * t)) * e0 + (2 * (x + t)) * e2 + (2 * (t - x)) * hD
  · change 2 * (1 + -x * (-x * y ^ 2)) * q.1 1 / D' = p.1 1
    rw [div_eq_iff hd', ht']
    refine mul_right_cancel₀ hd ?_
    rw [mul_assoc (p.1 1), e]
    linear_combination (2 * (1 + x * t)) * e1
  · change ((1 - (-x * y ^ 2) ^ 2) * (1 + q.1 2) - (1 - (-x) ^ 2) * (1 - q.1 2) +
      2 * (-x + -x * y ^ 2) * q.1 0) / D' = p.1 2
    rw [div_eq_iff hd', ht']
    refine mul_right_cancel₀ hd ?_
    rw [mul_assoc (p.1 2), e]
    linear_combination (-2 * (x + t)) * e0 + (2 - t ^ 2 - x ^ 2) * e2 + (x ^ 2 - t ^ 2) * hD

/-- The transformations depend smoothly on the parameters and the point. -/
theorem contMDiff_moebius : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) (𝓡 2) ∞
    fun q : (ℝ × ℝ) × RoundSphere => moebius q.1.1 q.1.2 q.2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ContMDiff.codRestrict_sphere (fun q => ?_) _
  have hx : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => q.2 i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => q.1.1 :=
    contDiff_fst.comp contDiff_fst
  have ht : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => q.1.1 * q.1.2 ^ 2 :=
    hs.mul ((contDiff_snd.comp contDiff_fst).pow 2)
  have hd : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) =>
      moebiusDen q.1.1 (q.1.1 * q.1.2 ^ 2) q.2 := by
    simp only [moebiusDen]
    fun_prop
  have hF : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) =>
      moebiusPoint q.1.1 (q.1.1 * q.1.2 ^ 2) q.2) (q.1, q.2.1) := by
    have hne := (moebiusDen_pos (moebius_det_ne q.1.1 q.1.2) q.2).ne'
    refine contDiffAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact (ContDiff.contDiffAt (by fun_prop)).div hd.contDiffAt hne
    · exact (ContDiff.contDiffAt (by fun_prop)).div hd.contDiffAt hne
    · exact (ContDiff.contDiffAt (by fun_prop)).div hd.contDiffAt hne
  have hv : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun x : RoundSphere => (x : EuclideanSpace ℝ (Fin 3)) := contMDiff_coe_sphere
  have hp : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ, (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3)) ∞
      fun q : (ℝ × ℝ) × RoundSphere => (q.1, (q.2 : EuclideanSpace ℝ (Fin 3))) :=
    contMDiff_fst.prodMk_space (hv.comp contMDiff_snd)
  exact ContMDiffAt.comp (g := fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) =>
    moebiusPoint q.1.1 (q.1.1 * q.1.2 ^ 2) q.2) q hF.contMDiffAt (hp q)

/-- The coordinates of the inverse projection. -/
theorem planeToSphere_coords (z : ℂ) :
    (planeToSphere z).1 0 = 2 * z.re / (1 + normSq z) ∧
      (planeToSphere z).1 1 = 2 * z.im / (1 + normSq z) ∧
      (planeToSphere z).1 2 = (normSq z - 1) / (1 + normSq z) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [planeToSphere, liftPoint, add_comm]

/-- Off the pole the transformation is read in the plane as `z ↦ (z + x) / (1 - x y² z)`. -/
theorem moebius_planeToSphere (x y : ℝ) {z : ℂ} (hz : 1 - (x * y ^ 2 : ℝ) * z ≠ 0) :
    moebius x y (planeToSphere z) = planeToSphere ((z + x) / (1 - (x * y ^ 2 : ℝ) * z)) := by
  have hd := (moebiusDen_pos (moebius_det_ne x y) (planeToSphere z)).ne'
  set t := x * y ^ 2 with ht
  set w := (z + x) / (1 - (t : ℂ) * z) with hw
  set N := normSq (1 - (t : ℂ) * z) with hN
  have hN0 : N ≠ 0 := normSq_eq_zero.not.2 hz
  have hNe : N = 1 - 2 * t * z.re + t ^ 2 * normSq z := by
    rw [hN, normSq_apply, normSq_apply]
    simp
    ring
  have hwn : normSq w * N = normSq z + 2 * x * z.re + x ^ 2 := by
    rw [hw, normSq_div, div_mul_cancel₀ _ hN0, normSq_apply, normSq_apply]
    simp
    ring
  have hwr : w.re * N = z.re + x - t * normSq z - x * t * z.re := by
    rw [hw, div_re, add_mul, div_mul_cancel₀ _ hN0, div_mul_cancel₀ _ hN0, normSq_apply]
    simp
    ring
  have hwi : w.im * N = (1 + x * t) * z.im := by
    rw [hw, div_im, sub_mul, div_mul_cancel₀ _ hN0, div_mul_cancel₀ _ hN0]
    simp
    ring
  have h1 : 1 + normSq z ≠ 0 := by linarith [normSq_nonneg z]
  have h2 : 1 + normSq w ≠ 0 := by linarith [normSq_nonneg w]
  obtain ⟨d0, d1, d2⟩ := planeToSphere_coords w
  have c0 : (planeToSphere z).1 0 * (1 + normSq z) = 2 * z.re := by
    rw [(planeToSphere_coords z).1, div_mul_cancel₀ _ h1]
  have c1 : (planeToSphere z).1 1 * (1 + normSq z) = 2 * z.im := by
    rw [(planeToSphere_coords z).2.1, div_mul_cancel₀ _ h1]
  have c2 : (planeToSphere z).1 2 * (1 + normSq z) = normSq z - 1 := by
    rw [(planeToSphere_coords z).2.2, div_mul_cancel₀ _ h1]
  have hD : moebiusDen x t (planeToSphere z).1 * (1 + normSq z) = 2 * (1 + normSq w) * N := by
    rw [moebiusDen]
    linear_combination (2 * (x - t)) * c0 + (t ^ 2 - x ^ 2) * c2 - 2 * hwn - 2 * hNe
  refine Subtype.ext (PiLp.ext fun i => ?_)
  have hN1 := mul_ne_zero hN0 h1
  fin_cases i
  · change 2 * (x * (1 - (planeToSphere z).1 2) - t * (1 + (planeToSphere z).1 2) +
      (1 - x * t) * (planeToSphere z).1 0) / moebiusDen x t (planeToSphere z).1 =
        (planeToSphere w).1 0
    rw [d0, div_eq_div_iff hd h2]
    refine mul_right_cancel₀ hN1 ?_
    linear_combination (-2 * w.re * N) * hD + (1 + normSq w) * N *
      (2 * (1 - x * t) * c0 - 2 * (x + t) * c2 - 4 * hwr)
  · change 2 * (1 + x * t) * (planeToSphere z).1 1 / moebiusDen x t (planeToSphere z).1 =
      (planeToSphere w).1 1
    rw [d1, div_eq_div_iff hd h2]
    refine mul_right_cancel₀ hN1 ?_
    linear_combination (-2 * w.im * N) * hD + (1 + normSq w) * N *
      (2 * (1 + x * t) * c1 - 4 * hwi)
  · change ((1 - t ^ 2) * (1 + (planeToSphere z).1 2) - (1 - x ^ 2) * (1 - (planeToSphere z).1 2) +
      2 * (x + t) * (planeToSphere z).1 0) / moebiusDen x t (planeToSphere z).1 =
        (planeToSphere w).1 2
    rw [d2, div_eq_div_iff hd h2]
    refine mul_right_cancel₀ hN1 ?_
    linear_combination (-(normSq w - 1) * N) * hD + (1 + normSq w) * N *
      (2 * (x + t) * c0 + (2 - t ^ 2 - x ^ 2) * c2 - 2 * hwn + 2 * hNe)

/-- The coordinates of the north pole. -/
theorem north_coords : (north : RoundSphere).1 0 = 0 ∧ (north : RoundSphere).1 1 = 0 ∧
    (north : RoundSphere).1 2 = 1 := by
  simp [north]

/-- Without a denominator the pole is fixed. -/
theorem moebius_north_of_eq_zero {x y : ℝ} (h : x * y ^ 2 = 0) : moebius x y north = north := by
  obtain ⟨h0, h1, h2⟩ := north_coords
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [moebius, moebiusPoint, moebiusDen, h, h0, h1, h2]

/-- The pole goes to the point `-1 / (x y²)` of the plane. -/
theorem moebius_north {x y : ℝ} (h : x * y ^ 2 ≠ 0) :
    moebius x y north = planeToSphere ((-1 / (x * y ^ 2) : ℝ) : ℂ) := by
  obtain ⟨h0, h1, h2⟩ := north_coords
  set t := x * y ^ 2 with ht
  obtain ⟨d0, d1, d2⟩ := planeToSphere_coords ((-1 / t : ℝ) : ℂ)
  have hp : 1 + t ^ 2 ≠ 0 := by positivity
  have hq : 1 + (-1 / t) ^ 2 ≠ 0 := by positivity
  rw [normSq_ofReal, ← sq] at d0 d1 d2
  rw [ofReal_re] at d0
  rw [ofReal_im] at d1
  have hD : moebiusDen x t (north : RoundSphere).1 = 2 * (1 + t ^ 2) := by
    rw [moebiusDen, h0, h2]
    ring
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · refine Eq.trans ?_ d0.symm
    change 2 * (x * (1 - (north : RoundSphere).1 2) - t * (1 + (north : RoundSphere).1 2) +
      (1 - x * t) * (north : RoundSphere).1 0) / moebiusDen x t (north : RoundSphere).1 = _
    rw [hD, h0, h2]
    field_simp
    ring
  · refine Eq.trans ?_ d1.symm
    change 2 * (1 + x * t) * (north : RoundSphere).1 1 / moebiusDen x t (north : RoundSphere).1 = _
    rw [h1]
    simp
  · refine Eq.trans ?_ d2.symm
    change ((1 - t ^ 2) * (1 + (north : RoundSphere).1 2) -
      (1 - x ^ 2) * (1 - (north : RoundSphere).1 2) + 2 * (x + t) * (north : RoundSphere).1 0) /
        moebiusDen x t (north : RoundSphere).1 = _
    rw [hD, h0, h2]
    field_simp
    ring

/-- The zero of the denominator goes to the pole. -/
theorem moebius_planeToSphere_of_eq_zero {x y : ℝ} {z : ℂ} (hz : 1 - (x * y ^ 2 : ℝ) * z = 0) :
    moebius x y (planeToSphere z) = north := by
  have ht : x * y ^ 2 ≠ 0 := fun h => by simp [h] at hz
  have h := moebius_neg (-x) y north
  rw [neg_neg, moebius_north (by rwa [neg_mul, neg_ne_zero]), neg_mul, div_neg, neg_div,
    neg_neg] at h
  have e : z = ((1 / (x * y ^ 2) : ℝ) : ℂ) := by
    rw [ofReal_div, ofReal_one, eq_div_iff (ofReal_ne_zero.2 ht), mul_comm]
    exact (sub_eq_zero.1 hz).symm
  rw [e]
  exact h

/-- The transformation `z ↦ (z + 1) / (1 - z)` is a rotation of order four. -/
theorem moebius_one_one_iterate (p : RoundSphere) : (moebius 1 1)^[4] p = p := by
  have key : ∀ q : RoundSphere, (moebius 1 1 q).1 0 = -q.1 2 ∧ (moebius 1 1 q).1 1 = q.1 1 ∧
      (moebius 1 1 q).1 2 = q.1 0 := by
    intro q
    refine ⟨?_, ?_, ?_⟩ <;> simp [moebius, moebiusPoint, moebiusDen] <;> ring_nf
  simp only [iterate_succ, iterate_zero, comp_apply, id]
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [key]

end Checks.SphereFour
