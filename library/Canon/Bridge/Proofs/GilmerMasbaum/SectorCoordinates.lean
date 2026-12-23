/-
Polar coordinates of a thin sector as an embedding of space.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Tracks
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Manifold.Orientation.Euclidean
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Push
import Canon.Other.Proofs.Manifold.Oriented
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Sector coordinates

The point of radius `r v` at the angle `φ u`, at the height `q w`, is an orientation preserving
embedding of space in `(u, v, w)` when `r` and `q` increase and `φ` decreases within one turn.
The identity of an interval extends to such increasing functions with values in a larger one.

## Main definitions

* `GilmerMasbaum.polarPoint r θ h`: the point with these polar coordinates.
* `GilmerMasbaum.polarChart r φ q`: the map of space.

## Main results

* `GilmerMasbaum.exists_squash`: the increasing functions.
* `GilmerMasbaum.polarChart_injective`, `GilmerMasbaum.isLocalDiffeomorph_polarChart`,
  `GilmerMasbaum.preserves_polarChart`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace GilmerMasbaum

open Canon (planeCoord planeCoord_apply)
open Canon.BHMVPlanar (deepen deepen_of_le neg_nine_lt_deepen contDiff_deepen deriv_deepen_pos)

/-- The identity of `[a, b]` extends to a smooth increasing function with values in a larger
interval. -/
theorem exists_squash {A a b B : ℝ} (hA : A < a) (hab : a ≤ b) (hB : b < B) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ (∀ t ∈ Icc a b, f t = t) ∧
      ∀ t, f t ∈ Ioo A B := by
  let low : ℝ → ℝ → ℝ → ℝ := fun c d x => c + d * (deepen (-8 + (x - c) / d) + 8)
  have hlow : ∀ c d : ℝ, 0 < d → ContDiff ℝ ∞ (low c d) ∧ (∀ x, 0 < deriv (low c d) x) ∧
      (∀ x, c ≤ x → low c d x = x) ∧ ∀ x, c - d < low c d x := fun c d hd => by
    refine ⟨contDiff_const.add (contDiff_const.mul ((contDiff_deepen.comp (by fun_prop)).add
      contDiff_const)), fun x => ?_, fun x hx => ?_, fun x => ?_⟩
    · have h := (((((contDiff_deepen.differentiable (by simp))
        (-8 + (x - c) / d)).hasDerivAt.comp x ((((hasDerivAt_id x).sub_const c).div_const
          d).const_add (-8))).add_const 8).const_mul d).const_add c
      rw [show low c d = fun x => c + d * ((deepen ∘ fun x => -8 + (id x - c) / d) x + 8) from rfl,
        h.deriv]
      have := deriv_deepen_pos (-8 + (x - c) / d)
      positivity
    · simp only [low]
      rw [deepen_of_le (by linarith [div_nonneg (sub_nonneg.2 hx) hd.le])]
      field_simp
      ring
    · simp only [low]
      nlinarith [neg_nine_lt_deepen (-8 + (x - c) / d)]
  obtain ⟨hl, hl', hl₁, hl₂⟩ := hlow a (a - A) (by linarith)
  obtain ⟨hu, hu', hu₁, hu₂⟩ := hlow (-b) (B - b) (by linarith)
  set f₁ := low a (a - A)
  set f₂ := low (-b) (B - b)
  have hd : ∀ t, HasDerivAt (fun t => -f₂ (-f₁ t)) (deriv f₂ (-f₁ t) * deriv f₁ t) t := fun t => by
    exact (((hu.differentiable (by simp)) _).hasDerivAt.comp t
      ((hl.differentiable (by simp)) t).hasDerivAt.fun_neg).fun_neg.congr_deriv (by ring)
  refine ⟨fun t => -f₂ (-f₁ t), (hu.comp hl.neg).neg, fun t => ?_, fun t ht => ?_,
    fun t => ⟨?_, by linarith [hu₂ (-f₁ t)]⟩⟩
  · rw [(hd t).deriv]
    exact mul_pos (hu' _) (hl' t)
  · show -f₂ (-f₁ t) = t
    rw [hl₁ t ht.1, hu₁ _ (by linarith [ht.2]), neg_neg]
  · have hm : StrictMono f₂ := strictMono_of_deriv_pos hu'
    have h := hm (show -f₁ t < -A by linarith [hl₂ t])
    rw [hu₁ (-A) (by linarith)] at h
    linarith

/-- The point of space of radius `r` at the angle `θ` and the height `h`. -/
def polarPoint (r θ h : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[r * Real.cos θ, r * Real.sin θ, h]

/-- The plane coordinate of a point in polar coordinates. -/
theorem planeCoord_polarPoint (r θ h : ℝ) :
    planeCoord (polarPoint r θ h) = r * Complex.exp (θ * Complex.I) := by
  rw [planeCoord_apply]
  apply Complex.ext <;> simp [polarPoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The radius of a point in polar coordinates. -/
theorem norm_planeCoord_polarPoint {r : ℝ} (hr : 0 ≤ r) (θ h : ℝ) :
    ‖planeCoord (polarPoint r θ h)‖ = r := by
  rw [planeCoord_polarPoint, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_eq_abs, abs_of_nonneg hr]

/-- Polar coordinates with a positive radius and the angle within one turn are unique. -/
theorem eq_of_polarPoint_eq {r r' θ θ' h h' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hθ : θ ∈ Ioo (-π) π) (hθ' : θ' ∈ Ioo (-π) π)
    (e : polarPoint r θ h = polarPoint r' θ' h') : r = r' ∧ θ = θ' ∧ h = h' := by
  have e1 := congrArg (fun v => ‖planeCoord v‖) e
  have e2 := congrArg (fun v => Complex.arg (planeCoord v)) e
  simp only [norm_planeCoord_polarPoint hr.le, norm_planeCoord_polarPoint hr'.le] at e1
  simp only [planeCoord_polarPoint, Complex.arg_real_mul _ hr, Complex.arg_real_mul _ hr',
    Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2
      ⟨hθ.1, by linarith [hθ.2]⟩, (toIocMod_eq_self Real.two_pi_pos).2
      ⟨hθ'.1, by linarith [hθ'.2]⟩] at e2
  exact ⟨e1, e2, by simpa [polarPoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e⟩

/-- The point of radius `r v` at the angle `φ u` and the height `q w`, of the point `(u, v, w)`. -/
def polarChart (r φ q : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  polarPoint (r (p 1)) (φ (p 0)) (q (p 2))

variable {r φ q : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hφ : ContDiff ℝ ∞ φ) (hq : ContDiff ℝ ∞ q)

include hr hφ hq in
/-- The coordinates are smooth. -/
theorem contDiff_polarChart : ContDiff ℝ ∞ (polarChart r φ q) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact (hr.comp (hp 1)).mul (Real.contDiff_cos.comp (hφ.comp (hp 0)))
  · exact (hr.comp (hp 1)).mul (Real.contDiff_sin.comp (hφ.comp (hp 0)))
  · exact hq.comp (hp 2)

variable (hr0 : ∀ t, 0 < r t) (hr' : ∀ t, 0 < deriv r t) (hφ' : ∀ t, deriv φ t < 0)
  (hq' : ∀ t, 0 < deriv q t)

include hr hφ hq hr0 hr' hφ' hq' in
/-- The Jacobian of the coordinates is positive. -/
theorem det_fderiv_polarChart (p : EuclideanSpace ℝ (Fin 3)) :
    0 < LinearMap.det (fderiv ℝ (polarChart r φ q) p).toLinearMap := by
  let pr : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ i,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => f (y i)) (deriv f (p i) • pr i) p :=
    fun {f} hf i => ((hf.differentiable (by simp)) (p i)).hasDerivAt.comp_hasFDerivAt p
      ((pr i).hasFDerivAt)
  have h0 := (hd hr 1).mul (hd (Real.contDiff_cos.comp hφ) 0)
  have h1 := (hd hr 1).mul (hd (Real.contDiff_sin.comp hφ) 0)
  have h2 := hd hq 2
  have hc : deriv (Real.cos ∘ φ) (p 0) = -Real.sin (φ (p 0)) * deriv φ (p 0) :=
    ((Real.hasDerivAt_cos _).comp _ ((hφ.differentiable (by simp)) _).hasDerivAt).deriv
  have hs : deriv (Real.sin ∘ φ) (p 0) = Real.cos (φ (p 0)) * deriv φ (p 0) :=
    ((Real.hasDerivAt_sin _).comp _ ((hφ.differentiable (by simp)) _).hasDerivAt).deriv
  have hD : ∀ i j, fderiv ℝ (polarChart r φ q) p (EuclideanSpace.single j 1) i =
      fderiv ℝ (fun y => polarChart r φ q y i) p (EuclideanSpace.single j 1) := fun i j => by
    rw [show (fun y => polarChart r φ q y i) = pr i ∘ polarChart r φ q from rfl,
      fderiv_comp p (ContinuousLinearMap.differentiableAt _)
        ((contDiff_polarChart hr hφ hq).differentiable (by simp) p), ContinuousLinearMap.fderiv]
    rfl
  have e0 := (h0.congr_of_eventuallyEq (f₁ := fun y => polarChart r φ q y 0)
    (.of_forall fun y => by simp [polarChart, polarPoint])).fderiv
  have e1 := (h1.congr_of_eventuallyEq (f₁ := fun y => polarChart r φ q y 1)
    (.of_forall fun y => by simp [polarChart, polarPoint])).fderiv
  have e2 := (h2.congr_of_eventuallyEq (f₁ := fun y => polarChart r φ q y 2)
    (.of_forall fun y => by simp [polarChart, polarPoint])).fderiv
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, hD, e0, e1, e2]
  simp [pr, hc, hs]
  have h := mul_pos (mul_pos (mul_pos (hr0 (p 1)) (hr' (p 1))) (neg_pos.2 (hφ' (p 0)))) (hq' (p 2))
  refine sub_pos.1 (h.trans_le (le_of_eq ?_))
  linear_combination ((r (p 1) * deriv r (p 1) * deriv φ (p 0) * deriv q (p 2))) *
    Real.cos_sq_add_sin_sq (φ (p 0))

include hr hφ hq hr0 hr' hφ' hq' in
/-- The coordinates are a local diffeomorphism which keeps the orientation. -/
theorem isLocalDiffeomorph_polarChart :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (polarChart r φ q) ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
        (polarChart r φ q) := by
  have hdet := det_fderiv_polarChart hr hφ hq hr0 hr' hφ' hq'
  have hs := (contDiff_polarChart hr hφ hq).contMDiff
  refine ⟨Canon.isLocalDiffeomorph_of_bijective_mfderiv hs fun p => ?_, fun p =>
    Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
      (D := fderiv ℝ (polarChart r φ q) p) (by rw [mfderiv_eq_fderiv]) (hdet p)⟩
  rw [mfderiv_eq_fderiv]
  exact (LinearMap.equivOfDetNeZero _ (hdet p).ne').bijective

include hr' hφ' hq' in
/-- The coordinates are injective when the angles stay within one turn. -/
theorem polarChart_injective (hr0 : ∀ t, 0 < r t) (h2π : ∀ s t, |φ s - φ t| < 2 * π) :
    Injective (polarChart r φ q) := fun x y e => by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
  simp [polarChart, polarPoint] at h0 h1 h2
  have hrr : r (x 1) = r (y 1) := by
    have h := Real.cos_sq_add_sin_sq (φ (x 0))
    have h' := Real.cos_sq_add_sin_sq (φ (y 0))
    have : r (x 1) ^ 2 = r (y 1) ^ 2 := by
      linear_combination (r (x 1) * Real.cos (φ (x 0)) + r (y 1) * Real.cos (φ (y 0))) * h0 +
        (r (x 1) * Real.sin (φ (x 0)) + r (y 1) * Real.sin (φ (y 0))) * h1 -
        r (x 1) ^ 2 * h + r (y 1) ^ 2 * h'
    exact (sq_eq_sq₀ (hr0 _).le (hr0 _).le).1 this
  rw [hrr] at h0 h1
  have hcos := mul_left_cancel₀ (hr0 _).ne' h0
  have hsin := mul_left_cancel₀ (hr0 _).ne' h1
  have hφe : φ (x 0) - φ (y 0) = 0 := by
    obtain ⟨ha, hb⟩ := abs_lt.1 (h2π (x 0) (y 0))
    refine (Real.cos_eq_one_iff_of_lt_of_lt ha hb).1 ?_
    rw [Real.cos_sub, hcos, hsin]
    linear_combination Real.cos_sq_add_sin_sq (φ (y 0))
  ext i
  fin_cases i
  · exact (strictAnti_of_deriv_neg hφ').injective (sub_eq_zero.1 hφe)
  · exact (strictMono_of_deriv_pos hr').injective hrr
  · exact (strictMono_of_deriv_pos hq').injective h2

end GilmerMasbaum

end
