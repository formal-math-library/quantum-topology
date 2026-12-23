/-
A diffeomorphism of the three-sphere that straightens the Clifford torus near one of its points.
-/
import Canon.Lemmas.HeegaardFloer.SphereEmbedding
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold3.CliffordChart
import Canon.Manifold.Orientation.Sphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Straightening the Clifford torus in the half sphere `x₀ < 0`

The chart of the unit sphere of `ℝ⁴` by stereographic projection from `(1, 0, 0, 0)` carries the
half `x₀ < 0` to the unit ball and the equator `x₁ = 0` to the plane `w₀ = 0`.  The map that reads
`(w₀, w₁, w₂)` as the depth and the two angles, scaled by `1 / 8`, about the point `(1, 1)` of the
Clifford torus extends from the unit ball to a diffeomorphism of the sphere; its inverse carries
the Clifford torus near that point to the equator.

## Main results

* `FloerAnalysis.StabilisationExample.exists_straightening`: the diffeomorphism.
-/

noncomputable section

namespace FloerAnalysis.StabilisationExample

open scoped Manifold ContDiff Real RealInnerProductSpace
open Set Metric HeegaardFloer

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The coordinates `(x₁, x₂, x₃, x₀)` of a vector `(x₀, x₁, x₂, x₃)`. -/
def cycleFour : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 4).symm

/-- The coordinates of the cycled vector. -/
theorem cycleFour_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    cycleFour x i = x (finRotate 4 i) := by
  simp [cycleFour, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

/-- The coordinate of the sphere: stereographic projection from `(1, 0, 0, 0)`. -/
def capCoord (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 3) :=
  Knot.stereoProj (Manifold.sphereEquiv cycleFour x : EuclideanSpace ℝ (Fin 4))

/-- The point with a given coordinate. -/
def capPoint (w : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  (Manifold.sphereEquiv cycleFour).symm (Knot.stereoInv w)

/-- The projection in coordinates. -/
theorem capCoord_eq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    capCoord x = (1 - (x : EuclideanSpace ℝ (Fin 4)) 0)⁻¹ •
      !₂[(x : EuclideanSpace ℝ (Fin 4)) 1, (x : EuclideanSpace ℝ (Fin 4)) 2,
        (x : EuclideanSpace ℝ (Fin 4)) 3] := by
  simp [capCoord, Knot.stereoProj, cycleFour_apply]

/-- The coordinates of the point with a given coordinate. -/
theorem capPoint_apply (w : EuclideanSpace ℝ (Fin 3)) :
    (capPoint w : EuclideanSpace ℝ (Fin 4)) = !₂[(‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1),
      2 * w 0 / (‖w‖ ^ 2 + 1), 2 * w 1 / (‖w‖ ^ 2 + 1), 2 * w 2 / (‖w‖ ^ 2 + 1)] := by
  apply cycleFour.injective
  rw [show cycleFour (capPoint w : EuclideanSpace ℝ (Fin 4)) = Knot.stereoInv w by
    simp [capPoint, Manifold.sphereEquiv_symm], Knot.stereoInv_apply]
  ext i
  fin_cases i <;> simp [cycleFour_apply]

/-- The projection inverts the parametrisation. -/
theorem capCoord_capPoint (w : EuclideanSpace ℝ (Fin 3)) : capCoord (capPoint w) = w := by
  simp only [capCoord, capPoint, Equiv.apply_symm_apply, Knot.stereoProj_stereoInv]

/-- The parametrisation inverts the projection off the pole. -/
theorem capPoint_capCoord {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : (x : EuclideanSpace ℝ (Fin 4)) 0 ≠ 1) : capPoint (capCoord x) = x := by
  rw [capPoint, Equiv.symm_apply_eq]
  refine Subtype.ext (Knot.stereoInv_stereoProj (by simp) ?_)
  simpa [cycleFour_apply] using h

/-- The unit ball is the half `x₀ < 0`. -/
theorem capPoint_zero_neg_iff (w : EuclideanSpace ℝ (Fin 3)) :
    (capPoint w : EuclideanSpace ℝ (Fin 4)) 0 < 0 ↔ ‖w‖ < 1 := by
  rw [capPoint_apply]
  have h : (0 : ℝ) < ‖w‖ ^ 2 + 1 := by positivity
  simp only [Matrix.cons_val_zero]
  rw [div_lt_iff₀ h, zero_mul, sub_lt_zero]
  exact sq_lt_one_iff₀ (norm_nonneg w)

/-- The plane `w₀ = 0` is the equator, as the Riemann sphere is embedded in it. -/
theorem embed_eq_capPoint (ζ : ℂ) :
    SphereDiagram.embed (ζ : OnePoint ℂ) = capPoint !₂[0, ζ.re, ζ.im] := by
  refine Subtype.ext ?_
  rw [SphereDiagram.coe_embed_coe, capPoint_apply, SphereDiagram.planeVec]
  have h : ‖(!₂[0, ζ.re, ζ.im] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ‖ζ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, SphereDiagram.norm_sq_eq]
    simp
  rw [h]
  ext i
  fin_cases i <;> simp

/-- The point of depth `w₀ / 8` and angles `w₁ / 8`, `w₂ / 8`. -/
def nearTorus (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[√((1 - w 0 / 8) / 2) * Real.cos (w 1 / 8), √((1 - w 0 / 8) / 2) * Real.sin (w 1 / 8),
    √((1 + w 0 / 8) / 2) * Real.cos (w 2 / 8), √((1 + w 0 / 8) / 2) * Real.sin (w 2 / 8)]

/-- The projection of `nearTorus`. -/
def straightMap (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 - nearTorus w 0)⁻¹ • !₂[nearTorus w 1, nearTorus w 2, nearTorus w 3]

/-- A coordinate is at most the norm. -/
theorem abs_apply_le (w : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : |w i| ≤ ‖w‖ := by
  simpa using PiLp.norm_apply_le w i

/-- In the ball of radius two the depth and the angles are at most one quarter. -/
theorem abs_div_eight_le {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 2)
    (i : Fin 3) : |w i / 8| ≤ 1 / 4 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  linarith [abs_apply_le w i, mem_ball_zero_iff.1 hw]

/-- `nearTorus` lands in the sphere. -/
theorem norm_nearTorus {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 2) : ‖nearTorus w‖ = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_div_eight_le hw 0)
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp only [nearTorus, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_pow]
  rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), Real.cos_sq', Real.cos_sq']
  ring

/-- The first coordinate of `nearTorus` is below one. -/
theorem nearTorus_zero_lt {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 2) : nearTorus w 0 < 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_div_eight_le hw 0)
  have h3 : √((1 - w 0 / 8) / 2) < 1 := (Real.sqrt_lt' one_pos).2 (by linarith)
  calc nearTorus w 0 ≤ √((1 - w 0 / 8) / 2) * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one _) (Real.sqrt_nonneg _)
    _ < 1 := by rwa [mul_one]

/-- The point of the sphere with coordinate `straightMap w` is `nearTorus w`. -/
theorem coe_capPoint_straightMap {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 2) :
    (capPoint (straightMap w) : EuclideanSpace ℝ (Fin 4)) = nearTorus w := by
  let x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨nearTorus w, mem_sphere_zero_iff_norm.2 (norm_nearTorus hw)⟩
  have h : capPoint (capCoord x) = x := capPoint_capCoord (nearTorus_zero_lt hw).ne
  rw [capCoord_eq] at h
  exact congrArg Subtype.val h

/-- A left inverse of `straightMap` on the ball of radius two. -/
def straightInv (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (8 : ℝ) • !₂[((2 * y 1 / (‖y‖ ^ 2 + 1)) ^ 2 + (2 * y 2 / (‖y‖ ^ 2 + 1)) ^ 2) -
      (((‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1)) ^ 2 + (2 * y 0 / (‖y‖ ^ 2 + 1)) ^ 2),
    Real.arctan (2 * y 0 / (‖y‖ ^ 2 - 1)), Real.arctan (y 2 / y 1)]

/-- The inverse property, and where it is smooth. -/
theorem straightInv_straightMap {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 2) :
    straightInv (straightMap w) = w ∧ ‖straightMap w‖ ^ 2 - 1 ≠ 0 ∧ straightMap w 1 ≠ 0 := by
  have h := coe_capPoint_straightMap hw
  rw [capPoint_apply] at h
  have hn : (0 : ℝ) < ‖straightMap w‖ ^ 2 + 1 := by positivity
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  have e3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  simp only [nearTorus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 e3
  obtain ⟨hs1, hs2⟩ := abs_le.1 (abs_div_eight_le hw 0)
  obtain ⟨ha1, ha2⟩ := abs_le.1 (abs_div_eight_le hw 1)
  obtain ⟨hb1, hb2⟩ := abs_le.1 (abs_div_eight_le hw 2)
  have hp := Real.two_le_pi
  have hr1 : 0 < √((1 - w 0 / 8) / 2) := Real.sqrt_pos.2 (by linarith)
  have hr2 : 0 < √((1 + w 0 / 8) / 2) := Real.sqrt_pos.2 (by linarith)
  have hca := Real.cos_pos_of_mem_Ioo (x := w 1 / 8) ⟨by linarith, by linarith⟩
  have hcb := Real.cos_pos_of_mem_Ioo (x := w 2 / 8) ⟨by linarith, by linarith⟩
  have hz : ‖straightMap w‖ ^ 2 - 1 ≠ 0 := fun hc => by
    rw [hc, zero_div] at e0
    exact (mul_pos hr1 hca).ne e0
  have h1 : straightMap w 1 ≠ 0 := fun hc => by
    rw [hc, mul_zero, zero_div] at e2
    exact (mul_pos hr2 hcb).ne e2
  refine ⟨?_, hz, h1⟩
  have ht : 2 * straightMap w 0 / (‖straightMap w‖ ^ 2 - 1) = Real.tan (w 1 / 8) := by
    rw [Real.tan_eq_sin_div_cos,
      show Real.sin (w 1 / 8) / Real.cos (w 1 / 8) = _ from (mul_div_mul_left _ _ hr1.ne').symm,
      ← e0, ← e1]
    field_simp
  have ht' : straightMap w 2 / straightMap w 1 = Real.tan (w 2 / 8) := by
    rw [Real.tan_eq_sin_div_cos,
      show Real.sin (w 2 / 8) / Real.cos (w 2 / 8) = _ from (mul_div_mul_left _ _ hr2.ne').symm,
      ← e2, ← e3]
    field_simp
  ext i
  fin_cases i
  · simp only [straightInv, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Fin.zero_eta,
      e0, e1, e2, e3, mul_pow]
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), Real.cos_sq', Real.cos_sq']
    ring
  · simp only [straightInv, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Fin.mk_one,
      Matrix.cons_val_zero, ht]
    rw [Real.arctan_tan (by linarith) (by linarith)]
    ring
  · simp only [straightInv, PiLp.smul_apply, smul_eq_mul, Fin.reduceFinMk, Matrix.cons_val, ht']
    rw [Real.arctan_tan (by linarith) (by linarith)]
    ring

/-- `straightMap` is smooth on the ball of radius two. -/
theorem contDiffOn_straightMap :
    ContDiffOn ℝ ∞ straightMap (ball (0 : EuclideanSpace ℝ (Fin 3)) 2) := by
  intro w hw
  have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => v i / 8) w :=
    fun i => (contDiff_euclidean.1 contDiff_id i).contDiffAt.div_const _
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_div_eight_le hw 0)
  have hr1 : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => √((1 - v 0 / 8) / 2)) w :=
    ((contDiffAt_const.sub (hc 0)).div_const _).sqrt (by linarith)
  have hr2 : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => √((1 + v 0 / 8) / 2)) w :=
    ((contDiffAt_const.add (hc 0)).div_const _).sqrt (by linarith)
  have hN : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun v => nearTorus v i) w := fun i => by
    fin_cases i
    · exact hr1.mul (hc 1).cos
    · exact hr1.mul (hc 1).sin
    · exact hr2.mul (hc 2).cos
    · exact hr2.mul (hc 2).sin
  refine (((contDiffAt_const.sub (hN 0)).inv (sub_ne_zero.2 (nearTorus_zero_lt hw).ne')).smul
    (contDiffAt_euclidean.2 fun i => ?_)).contDiffWithinAt
  fin_cases i
  · exact hN 1
  · exact hN 2
  · exact hN 3

/-- The differential of `straightMap` is bijective on the ball of radius two. -/
theorem bijective_fderiv_straightMap {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 2) :
    Function.Bijective (fderiv ℝ straightMap w) := by
  obtain ⟨-, hz, h1⟩ := straightInv_straightMap hw
  have hc : ∀ i : Fin 3,
      ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => v i) (straightMap w) :=
    fun i => (contDiff_euclidean.1 contDiff_id i).contDiffAt
  have hn : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖ ^ 2) (straightMap w) :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hp : ‖straightMap w‖ ^ 2 + 1 ≠ 0 := by positivity
  have hq : ∀ i : Fin 3, ContDiffAt ℝ ∞
      (fun v : EuclideanSpace ℝ (Fin 3) => 2 * v i / (‖v‖ ^ 2 + 1)) (straightMap w) :=
    fun i => (contDiffAt_const.mul (hc i)).div (hn.add contDiffAt_const) hp
  have hg : ContDiffAt ℝ ∞ straightInv (straightMap w) := by
    refine (contDiffAt_euclidean.2 fun i => ?_).const_smul (8 : ℝ)
    fin_cases i
    · exact (((hq 1).pow 2).add ((hq 2).pow 2)).sub
        ((((hn.sub contDiffAt_const).div (hn.add contDiffAt_const) hp).pow 2).add ((hq 0).pow 2))
    · exact ((contDiffAt_const.mul (hc 0)).div (hn.sub contDiffAt_const) hz).arctan
    · exact ((hc 2).div (hc 1) h1).arctan
  have hf := (contDiffOn_straightMap.contDiffAt (isOpen_ball.mem_nhds hw))
  have he : straightInv ∘ straightMap =ᶠ[nhds w] id :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun v hv => (straightInv_straightMap hv).1
  have hd : (fderiv ℝ straightInv (straightMap w)).comp (fderiv ℝ straightMap w) =
      ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp w (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp)),
      he.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ straightMap w) := fun a b h => by
    simpa [← ContinuousLinearMap.comp_apply, hd] using
      congrArg (fderiv ℝ straightInv (straightMap w)) h
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ straightMap w).toLinearMap) hinj⟩

/-- A partial derivative at the origin. -/
theorem fderiv_straightMap_single (j i : Fin 3) {d : ℝ}
    (h : HasDerivAt (fun t : ℝ => straightMap (t • EuclideanSpace.single j (1 : ℝ)) i) d 0) :
    fderiv ℝ straightMap 0 (EuclideanSpace.single j 1) i = d := by
  have hf : HasFDerivAt straightMap (fderiv ℝ straightMap 0) 0 :=
    ((contDiffOn_straightMap.contDiffAt (isOpen_ball.mem_nhds
      (mem_ball_self two_pos))).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => t • (EuclideanSpace.single j (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3))) (EuclideanSpace.single j 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))
  have hf' : HasFDerivAt straightMap (fderiv ℝ straightMap 0)
      ((fun t : ℝ => t • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) 0) := by
    simpa using hf
  have hd := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hf'.comp_hasDerivAt (0 : ℝ) hline)
  exact hd.unique h

/-- The Jacobian determinant of `straightMap` at the origin is positive. -/
theorem det_fderiv_straightMap_pos : 0 < (fderiv ℝ straightMap 0).det := by
  set ρ : ℝ := √(1 / 2) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by norm_num)
  have hρ1 : ρ < 1 := (Real.sqrt_lt' one_pos).2 (by norm_num)
  have hρ2 : 1 / 2 < ρ := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hne : 1 - ρ ≠ 0 := by linarith
  have hlin : HasDerivAt (fun t : ℝ => t / 8) (1 / 8) 0 := (hasDerivAt_id _).div_const 8
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (t / 8)) (1 / 8) 0 := by simpa using hlin.sin
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (t / 8)) 0 0 := by simpa using hlin.cos
  have hr1 : HasDerivAt (fun t : ℝ => √((1 - t / 8) / 2)) (-(1 / 16) / (2 * ρ)) 0 := by
    have := ((hlin.const_sub 1).div_const 2).sqrt (by norm_num)
    convert this using 1
    norm_num [hρ]
  have hr2 : HasDerivAt (fun t : ℝ => √((1 + t / 8) / 2)) ((1 / 16) / (2 * ρ)) 0 := by
    have := ((hlin.const_add 1).div_const 2).sqrt (by norm_num)
    convert this using 1
    norm_num [hρ]
  have m00 := fderiv_straightMap_single 0 0 (d := 0) <| by
    simpa [straightMap, nearTorus] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have m20 := fderiv_straightMap_single 0 2 (d := 0) <| by
    simpa [straightMap, nearTorus] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have m02 := fderiv_straightMap_single 2 0 (d := 0) <| by
    simpa [straightMap, nearTorus] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have m21 := fderiv_straightMap_single 1 2 (d := 0) <| by
    simpa [straightMap, nearTorus] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have m10 := fderiv_straightMap_single 0 1 (d := (1 / 16 / (2 * ρ) * (1 - ρ) -
      ρ * (1 / 16 / (2 * ρ))) / (1 - ρ) ^ 2) <| by
    have := hr2.fun_div (hr1.const_sub 1) (by simpa [hρ] using hne)
    refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp [straightMap, nearTorus, div_eq_inv_mul]
    · simp [hρ]
      ring
  have m01 := fderiv_straightMap_single 1 0 (d := ρ * (1 / 8) / (1 - ρ)) <| by
    have := (hsin.const_mul ρ).fun_div ((hcos.const_mul ρ).const_sub 1) (by simpa using hne)
    refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp [straightMap, nearTorus, div_eq_inv_mul, hρ]
    · simp
      field_simp
  have m22 := fderiv_straightMap_single 2 2 (d := ρ * (1 / 8) / (1 - ρ)) <| by
    refine ((hsin.const_mul ρ).div_const (1 - ρ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [straightMap, nearTorus, div_eq_inv_mul, hρ]
  have hN : (1 / 16 / (2 * ρ) * (1 - ρ) - ρ * (1 / 16 / (2 * ρ))) / (1 - ρ) ^ 2 < 0 := by
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    have : 0 < 1 / 16 / (2 * ρ) := by positivity
    nlinarith
  have hP : 0 < ρ * (1 / 8) / (1 - ρ) := div_pos (by positivity) (by linarith)
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, m00, m01, m02, m10, m20, m21, m22]
  nlinarith [mul_pos (mul_pos hP hP) (neg_pos.2 hN)]

/-- A diffeomorphism of the three-sphere preserving orientation which carries `nearTorus w` to
the point with coordinate `w` for `w` in the closed unit ball. -/
theorem exists_straightening :
    ∃ F : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) F ∧
      ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (x : EuclideanSpace ℝ (Fin 4)) = nearTorus w → F x = capPoint w := by
  have hball : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ ball 0 2 :=
    closedBall_subset_ball one_lt_two
  obtain ⟨Θ, hΘ, heq⟩ := Manifold.exists_supportedFamily_eqOn_ball isOpen_ball hball
    contDiffOn_straightMap
    (fun a ha b hb h => by
      rw [← (straightInv_straightMap ha).1, h, (straightInv_straightMap hb).1])
    (fun w hw => bijective_fderiv_straightMap hw) det_fderiv_straightMap_pos
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨C, hC, -, hfix⟩ := hΘ'.2.2.2
  let ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
    { toFun := Θ' 1
      invFun := Θ 1
      left_inv := fun x => (hinv 1 x).2
      right_inv := fun x => (hinv 1 x).1
      contMDiff_toFun := (hΘ'.contDiff 1).contMDiff
      contMDiff_invFun := (hΘ.contDiff 1).contMDiff }
  let R : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toEquiv := Manifold.sphereEquiv cycleFour
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 3) cycleFour).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (n := 3) cycleFour.symm).of_le le_top }
  let G := Knot.stereoExtendDiffeo ψ hC (fun x hx => hfix 1 x hx)
  refine ⟨(R.trans G).trans R.symm, fun x => ?_, fun x w hw hx => ?_⟩
  · have hoff : IsOpen (R ⁻¹' (Knot.stereoInv '' C)ᶜ) :=
      ((hC.image Knot.continuous_stereoInv).isClosed.isOpen_compl).preimage R.continuous
    obtain ⟨x₀, hx₀⟩ : (R ⁻¹' (Knot.stereoInv '' C)ᶜ).Nonempty := by
      refine ⟨R.symm Knot.spherePole, ?_⟩
      simp only [mem_preimage, mem_compl_iff, Diffeomorph.apply_symm_apply]
      rintro ⟨v, -, hv⟩
      exact Knot.stereoInv_ne_spherePole v hv
    have hid : id =ᶠ[nhds x₀] (R.trans G).trans R.symm := by
      filter_upwards [hoff.mem_nhds hx₀] with y hy
      show y = R.symm (Knot.stereoExtend ψ (R y))
      rw [Knot.stereoExtend_of_notMem (ψ := ⇑ψ) (K := C) (fun v hv => hfix 1 v hv) hy,
        R.symm_apply_apply]
    have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_sphere
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
    exact ((Manifold.Orientation.preservesAt_id _ x₀).congr_of_eventuallyEq hid)
      |>.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
        (fun y _ => ((R.trans G).trans R.symm).isLocalDiffeomorph y) (mem_univ _) (mem_univ _)
  · have hΘw : Θ 1 w = straightMap w := heq.self_of_nhdsSet w hw
    have hxw : x = capPoint (straightMap w) :=
      Subtype.ext (hx.trans (coe_capPoint_straightMap (hball hw)).symm)
    show R.symm (Knot.stereoExtend ψ (R x)) = capPoint w
    rw [hxw, show R (capPoint (straightMap w)) = Knot.stereoInv (straightMap w) from
      Equiv.apply_symm_apply _ _, Knot.stereoExtend_stereoInv,
      show ψ (straightMap w) = w by rw [← hΘw]; exact (hinv 1 w).1]
    rfl

end FloerAnalysis.StabilisationExample

end
