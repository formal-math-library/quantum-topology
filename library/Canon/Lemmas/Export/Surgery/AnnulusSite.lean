/-
The periodic polar map of the plane and three circles for it.
-/
import Canon.Lemmas.Export.Surgery.HalfPlaneChart
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The periodic polar map

`annulusSite` sends `(x, y)` to the point of angle `2πx` and radius `e⁻ʸ`.  It carries the lines
`y = 0` and `y = 3` to the circles of radius `1` and `e⁻³`; the small circle about `(-1/4, 0)` lies
between them, in the image of the points with `1 < y < 2` and `x` at distance more than `1/4`
from the integers.

## Main definitions

* `Export.PlaneModel.annulusSite`: the map.
* `Export.PlaneModel.slitCircle ρ`: the small circle of radius `ρ`.
* `Export.PlaneModel.rings`: the three circles.
* `Export.PlaneModel.bentSite`: the map after a change of height that is only once differentiable.
-/

open Set Filter Topology Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace Export.PlaneModel

/-- The point of angle `2πx` and radius `e⁻ʸ`. -/
def annulusSite (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.exp (-q 1) * Real.cos (2 * π * q 0), Real.exp (-q 1) * Real.sin (2 * π * q 0)]

theorem annulusSite_zero_apply (q : EuclideanSpace ℝ (Fin 2)) :
    annulusSite q 0 = Real.exp (-q 1) * Real.cos (2 * π * q 0) := rfl

theorem annulusSite_one_apply (q : EuclideanSpace ℝ (Fin 2)) :
    annulusSite q 1 = Real.exp (-q 1) * Real.sin (2 * π * q 0) := rfl

theorem sq_annulusSite (q : EuclideanSpace ℝ (Fin 2)) :
    annulusSite q 0 ^ 2 + annulusSite q 1 ^ 2 = Real.exp (-q 1) ^ 2 := by
  rw [annulusSite_zero_apply, annulusSite_one_apply, mul_pow, mul_pow, ← mul_add,
    Real.cos_sq_add_sin_sq, mul_one]

theorem annulusSite_ne_zero (q : EuclideanSpace ℝ (Fin 2)) : annulusSite q ≠ 0 := fun h => by
  have h' := sq_annulusSite q
  rw [h] at h'
  have := pow_pos (Real.exp_pos (-q 1)) 2
  simp at h'
  linarith

theorem annulusSite_periodic (x y : ℝ) : annulusSite !₂[x + 1, y] = annulusSite !₂[x, y] := by
  ext i
  fin_cases i
  · show Real.exp (-y) * Real.cos (2 * π * (x + 1)) = Real.exp (-y) * Real.cos (2 * π * x)
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  · show Real.exp (-y) * Real.sin (2 * π * (x + 1)) = Real.exp (-y) * Real.sin (2 * π * x)
    rw [mul_add, mul_one, Real.sin_add_two_pi]

theorem annulusSite_injective_mod {p q : EuclideanSpace ℝ (Fin 2)}
    (h : annulusSite p = annulusSite q) : p 1 = q 1 ∧ ∃ n : ℤ, q 0 = p 0 + n := by
  have hy : p 1 = q 1 := by
    have h' := sq_annulusSite p
    rw [h, sq_annulusSite, sq_eq_sq₀ (Real.exp_pos _).le (Real.exp_pos _).le, Real.exp_eq_exp,
      neg_inj] at h'
    exact h'.symm
  have h0 := congrArg (fun v => v 0) h
  have h1 := congrArg (fun v => v 1) h
  simp only [annulusSite_zero_apply, annulusSite_one_apply, hy] at h0 h1
  have ha : ((2 * π * p 0 : ℝ) : Real.Angle) = ((2 * π * q 0 : ℝ) : Real.Angle) :=
    Real.Angle.cos_sin_inj (mul_left_cancel₀ (Real.exp_ne_zero _) h0)
      (mul_left_cancel₀ (Real.exp_ne_zero _) h1)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ha
  refine ⟨hy, -k, ?_⟩
  push_cast
  nlinarith [Real.pi_pos]

theorem exists_annulusSite_eq {p : EuclideanSpace ℝ (Fin 2)} {y : ℝ}
    (hp : p 0 ^ 2 + p 1 ^ 2 = Real.exp (-y) ^ 2) : ∃ x : ℝ, annulusSite !₂[x, y] = p := by
  refine ⟨Complex.arg ⟨p 0, p 1⟩ / (2 * π), ?_⟩
  have hn : ‖(⟨p 0, p 1⟩ : ℂ)‖ = Real.exp (-y) := by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, hp, Real.sqrt_sq (Real.exp_pos _).le]
  have ha : 2 * π * (Complex.arg ⟨p 0, p 1⟩ / (2 * π)) = Complex.arg ⟨p 0, p 1⟩ := by
    field_simp
  ext i
  fin_cases i
  · have h := Complex.norm_mul_cos_arg (⟨p 0, p 1⟩ : ℂ)
    rw [hn] at h
    show Real.exp (-y) * Real.cos (2 * π * (Complex.arg ⟨p 0, p 1⟩ / (2 * π))) = p 0
    rw [ha]
    exact h
  · have h := Complex.norm_mul_sin_arg (⟨p 0, p 1⟩ : ℂ)
    rw [hn] at h
    show Real.exp (-y) * Real.sin (2 * π * (Complex.arg ⟨p 0, p 1⟩ / (2 * π))) = p 1
    rw [ha]
    exact h

theorem range_annulusSite_line (y : ℝ) :
    (range fun x : ℝ => annulusSite !₂[x, y]) = range (planeCircle (Real.exp (-y))) := by
  ext p
  rw [mem_range_planeCircle_iff (Real.exp_pos _)]
  constructor
  · rintro ⟨x, rfl⟩
    exact sq_annulusSite !₂[x, y]
  · exact exists_annulusSite_eq

theorem annulusSite_mem_range_planeCircle_iff (q : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    annulusSite q ∈ range (planeCircle (Real.exp (-y))) ↔ q 1 = y := by
  rw [mem_range_planeCircle_iff (Real.exp_pos _), sq_annulusSite,
    sq_eq_sq₀ (Real.exp_pos _).le (Real.exp_pos _).le, Real.exp_eq_exp, neg_inj]

theorem contDiff_annulusSite : ContDiff ℝ ∞ annulusSite := by
  rw [contDiff_euclidean]
  have h : ∀ k : Fin 2, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) => q k := fun k =>
    contDiff_euclidean.1 contDiff_id k
  intro i
  fin_cases i
  · exact ((h 1).neg.exp).mul (Real.contDiff_cos.comp (contDiff_const.mul (h 0)))
  · exact ((h 1).neg.exp).mul (Real.contDiff_sin.comp (contDiff_const.mul (h 0)))

/-- The Jacobian of the map at a point, composed with a change of the two coordinates. -/
theorem det_fderiv_annulusSite_comp {g₀ g₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (h₀ : HasFDerivAt g₀ (a • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) q)
    (h₁ : HasFDerivAt g₁ (b • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) q)
    (ha : 0 < a) (hb : 0 < b) :
    DifferentiableAt ℝ (fun p => annulusSite !₂[g₀ p, g₁ p]) q ∧
      (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
        (fun p => annulusSite !₂[g₀ p, g₁ p]) q := by
  have e0 : HasFDerivAt (fun p => annulusSite !₂[g₀ p, g₁ p] 0) _ q :=
    (h₁.fun_neg.exp).fun_mul ((h₀.const_mul (2 * π)).cos)
  have e1 : HasFDerivAt (fun p => annulusSite !₂[g₀ p, g₁ p] 1) _ q :=
    (h₁.fun_neg.exp).fun_mul ((h₀.const_mul (2 * π)).sin)
  have hd : DifferentiableAt ℝ (fun p => annulusSite !₂[g₀ p, g₁ p]) q :=
    differentiableAt_euclidean.2 fun i => by
      fin_cases i
      · exact e0.differentiableAt
      · exact e1.differentiableAt
  refine ⟨hd, ?_⟩
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hk : ∀ k : Fin 2, ∀ v, fderiv ℝ (fun p => annulusSite !₂[g₀ p, g₁ p]) q v k =
      fderiv ℝ (fun p => annulusSite !₂[g₀ p, g₁ p] k) q v := fun k v => by
    have h := ((hasFDerivWithinAt_euclidean (t := univ)).1
      hd.hasFDerivAt.hasFDerivWithinAt k).hasFDerivAt Filter.univ_mem
    rw [h.fderiv]
    rfl
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, hk, e0.fderiv, e1.fderiv]
  have key : 0 < 2 * π * a * b * Real.exp (-g₁ q) ^ 2 *
      (Real.cos (2 * π * g₀ q) ^ 2 + Real.sin (2 * π * g₀ q) ^ 2) := by
    rw [Real.cos_sq_add_sin_sq]
    positivity
  simp
  linarith

theorem annulusSite_preservesAt (q : EuclideanSpace ℝ (Fin 2)) :
    (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
      annulusSite q := by
  have hproj : ∀ k : Fin 2, HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) => p k)
      ((1 : ℝ) • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) q := fun k => by
    rw [one_smul]
    exact (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h := (det_fderiv_annulusSite_comp (hproj 0) (hproj 1) one_pos one_pos).2
  have he : (fun p : EuclideanSpace ℝ (Fin 2) => annulusSite !₂[p 0, p 1]) = annulusSite :=
    funext fun p => congrArg annulusSite (PiLp.ext fun i => by fin_cases i <;> rfl)
  rwa [he] at h

/-- The map after the change of height `y ↦ (y + y |y|) / 4`, which fixes `0` and `3`. -/
def bentSite (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  annulusSite !₂[q 0, (q 1 + q 1 * |q 1|) / 4]

theorem bentSite_preservesAt (q : EuclideanSpace ℝ (Fin 2)) :
    (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
      bentSite q := by
  have h0 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) => p 0)
      ((1 : ℝ) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) q := by
    rw [one_smul]
    exact (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) => (p 1 + p 1 * |p 1|) / 4)
      (((1 + 2 * |q 1|) / 4) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) q :=
    ((hasDerivAt_bend (q 1)).div_const 4).comp_hasFDerivAt
      (f := fun p : EuclideanSpace ℝ (Fin 2) => p 1) q
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  exact (det_fderiv_annulusSite_comp h0 h1 one_pos (by positivity)).2

theorem not_contDiffAt_bentSite_zero : ¬ ContDiffAt ℝ ∞ bentSite 0 := fun h => by
  have hline : ContDiff ℝ ∞ fun t : ℝ => (!₂[(0 : ℝ), t] : EuclideanSpace ℝ (Fin 2)) :=
    contDiff_euclidean.2 fun i => by
      fin_cases i
      · exact contDiff_const (c := (0 : ℝ))
      · exact contDiff_id
  have h0 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 :=
    PiLp.ext fun i => by fin_cases i <;> rfl
  have hc : ContDiffAt ℝ ∞ (fun t : ℝ => bentSite !₂[(0 : ℝ), t] 0) 0 :=
    (contDiffAt_euclidean.1 (h0.symm ▸ h) 0).comp 0 hline.contDiffAt
  have he : (fun t : ℝ => bentSite !₂[(0 : ℝ), t] 0) =
      fun t => Real.exp (-((t + t * |t|) / 4)) := funext fun t => by
    simp [bentSite, annulusSite_zero_apply]
  rw [he] at hc
  have hl := ((hc.log (Real.exp_ne_zero _)).neg.mul (contDiffAt_const (c := (4 : ℝ))))
  have hg : ContDiffAt ℝ ∞ (fun t : ℝ => t + t * |t|) 0 := hl.congr_of_eventuallyEq
    (Eventually.of_forall fun t => by
      show t + t * |t| = -Real.log (Real.exp (-((t + t * |t|) / 4))) * 4
      rw [Real.log_exp]
      ring)
  have hd : DifferentiableAt ℝ (deriv fun t : ℝ => t + t * |t|) 0 :=
    ((hg.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (1 : ℝ))
  refine not_differentiableAt_abs_zero ((hd.const_mul (2⁻¹ : ℝ)).sub_const 2⁻¹
    |>.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  show |t| = 2⁻¹ * deriv (fun s : ℝ => s + s * |s|) t - 2⁻¹
  rw [(hasDerivAt_bend t).deriv]
  ring

/-- The circle of radius `ρ` about `(-1/4, 0)`. -/
def slitCircle (ρ : ℝ) (u : Circle) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-1 / 4 + ρ * (u : ℂ).re, ρ * (u : ℂ).im]

theorem slitCircle_sq_mem {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1 / 25) (u : Circle) :
    (21 / 100) ^ 2 ≤ slitCircle ρ u 0 ^ 2 + slitCircle ρ u 1 ^ 2 ∧
      slitCircle ρ u 0 ^ 2 + slitCircle ρ u 1 ^ 2 ≤ (29 / 100) ^ 2 ∧ slitCircle ρ u 0 < 0 := by
  have h := re_sq_add_im_sq u
  have hl : -1 ≤ (u : ℂ).re ∧ (u : ℂ).re ≤ 1 :=
    abs_le.1 (by rw [← abs_one, ← sq_le_sq]; nlinarith)
  have e0 : slitCircle ρ u 0 = -1 / 4 + ρ * (u : ℂ).re := rfl
  have e1 : slitCircle ρ u 1 = ρ * (u : ℂ).im := rfl
  rw [e0, e1]
  have h1 : -(1 / 25) ≤ ρ * (u : ℂ).re ∧ ρ * (u : ℂ).re ≤ 1 / 25 := by constructor <;> nlinarith
  have h2 : ρ * ρ ≤ 1 / 25 * (1 / 25) := mul_le_mul hρ.2 hρ.2 hρ.1 (by norm_num)
  have h3 : (ρ * (u : ℂ).re) ^ 2 + (ρ * (u : ℂ).im) ^ 2 = ρ * ρ := by
    rw [mul_pow, mul_pow, ← mul_add, h, mul_one, sq]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- A point sent into the small circle has height between `1` and `2` and angle more than a
quarter turn from the integers. -/
theorem of_annulusSite_mem_slit {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1 / 25)
    {q : EuclideanSpace ℝ (Fin 2)} (h : annulusSite q ∈ range (slitCircle ρ)) :
    1 < q 1 ∧ q 1 < 2 ∧ ∀ n : ℤ, 1 / 4 < |q 0 - n| := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨h1, h2, h3⟩ := slitCircle_sq_mem hρ u
  rw [hu, sq_annulusSite] at h1 h2
  rw [hu, annulusSite_zero_apply] at h3
  have hE := Real.exp_neg_one_gt_d9
  have hE' := Real.exp_neg_one_lt_d9
  have a1 : 21 / 100 ≤ Real.exp (-q 1) :=
    (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le two_ne_zero).1 h1
  have a2 : Real.exp (-q 1) ≤ 29 / 100 :=
    (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) two_ne_zero).1 h2
  refine ⟨?_, ?_, fun n => ?_⟩
  · by_contra hc
    have := Real.exp_le_exp.2 (neg_le_neg (not_lt.1 hc))
    linarith
  · by_contra hc
    have := Real.exp_le_exp.2 (neg_le_neg (not_lt.1 hc))
    rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add] at this
    nlinarith
  · by_contra hc
    have hb := abs_le.1 (not_lt.1 hc)
    have : 0 ≤ Real.cos (2 * π * q 0) := by
      rw [← Real.cos_sub_int_mul_two_pi (2 * π * q 0) n]
      exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    nlinarith [Real.exp_pos (-q 1)]

/-- The circles of radius `1` and `e⁻³` and the circle of radius `1/25` about `(-1/4, 0)`. -/
def rings : Fin 3 → Circle → EuclideanSpace ℝ (Fin 2) :=
  ![planeCircle (Real.exp (-0)), planeCircle (Real.exp (-3)), slitCircle (1 / 25)]

theorem annulusSite_mem_rings_iff {q : EuclideanSpace ℝ (Fin 2)}
    (h : annulusSite q ∉ range (slitCircle (1 / 25))) :
    annulusSite q ∈ circleSet rings ↔ q 1 = 0 ∨ q 1 = 3 := by
  rw [circleSet, mem_iUnion, Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ]
  simp only [rings, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_succ, annulusSite_mem_range_planeCircle_iff, h, IsEmpty.exists_iff, or_false]

end Export.PlaneModel
