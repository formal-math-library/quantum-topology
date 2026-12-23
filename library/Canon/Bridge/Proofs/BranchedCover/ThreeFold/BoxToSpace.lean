/-
The box of the coordinates `(s, θ)` as a subset of space.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.AxisCoord
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel.Field
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The coordinate box in space

Stereographic projection from the pole `(0, 0, 0, 1)` carries the box `0 < Re s < π`,
`|θ| < π / 2` of the coordinates `(s, θ)` diffeomorphically onto an open subset of `ℝ³`, with
positive Jacobian for the ordering `(Re s, Im s, θ)`.

## Main definitions

* `BranchedCover.boxToSpace`: the map.
* `BranchedCover.boxCoordinates`: the linear identification `(s, θ) ↦ (Re s, Im s, θ)`.

## Main results

* `BranchedCover.toSphereThree_boxToSpace`, `BranchedCover.contDiffOn_boxToSpace`,
  `BranchedCover.injOn_boxToSpace`, `BranchedCover.bijective_fderiv_boxToSpace`,
  `BranchedCover.isOpen_image_boxToSpace`, `BranchedCover.det_fderiv_boxToSpace_pos`.
-/

open Metric Set Function Knot.OpenBook Canon Canon.SphereThree
open scoped Manifold ContDiff Topology

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace BranchedCover

/-- The coordinates `(s, θ)` seen in space. -/
def boxToSpace (q : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ofSphereThree (cosPoint q)

/-- The identification `(s, θ) ↦ (Re s, Im s, θ)`. -/
def boxCoordinates : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1.re, p.1.im, p.2]
      invFun := fun u => (⟨u 0, u 1⟩, u 2)
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun r a => by ext i; fin_cases i <;> simp
      left_inv := fun p => by simp
      right_inv := fun u => by ext i; fin_cases i <;> simp }

/-- The box misses the pole. -/
theorem cosPoint_ne_northPole {q : ℂ × ℝ} (hq : q ∈ coordBox) : cosPoint q ≠ northPole := by
  intro h
  have h3 : (z₂ (cosPoint q).1).im = 1 := by rw [z₂_im]; exact (eq_northPole_iff _).1 h
  rw [cosPoint, z₂_axisPoint, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h3
  set c := (Real.sqrt (1 + ‖((2 * Complex.cos q.1, q.2) : ℂ × ℝ).1‖ ^ 2))⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀
    (Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _)))
  have hs : Real.sin q.2 < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two hq.2.1.le le_rfl hq.2.2
  nlinarith

/-- Back on the sphere the map gives the coordinates `(s, θ)`. -/
theorem toSphereThree_boxToSpace {q : ℂ × ℝ} (hq : q ∈ coordBox) :
    toSphereThree (boxToSpace q) = cosPoint q :=
  toSphereThree_ofSphereThree (cosPoint_ne_northPole hq)

/-- The map is injective on the box. -/
theorem injOn_boxToSpace : InjOn boxToSpace coordBox := fun q hq q' hq' h =>
  injOn_cosPoint_coordBox hq hq' <| by
    rw [← toSphereThree_boxToSpace hq, h, toSphereThree_boxToSpace hq']

/-- The map is smooth on the box. -/
theorem contDiffOn_boxToSpace : ContDiffOn ℝ ∞ boxToSpace coordBox :=
  contMDiffOn_iff_contDiffOn.1
    (contMDiffOn_ofSphereThree.comp contMDiff_cosPoint.contMDiffOn fun _ hq =>
      cosPoint_ne_northPole hq)

/-- The map is differentiable in the box. -/
theorem differentiableAt_boxToSpace {q : ℂ × ℝ} (hq : q ∈ coordBox) :
    DifferentiableAt ℝ boxToSpace q :=
  (contDiffOn_boxToSpace.differentiableOn (by simp)).differentiableAt
    (isOpen_coordBox.mem_nhds hq)

/-- The differential is bijective in the box. -/
theorem bijective_fderiv_boxToSpace {q : ℂ × ℝ} (hq : q ∈ coordBox) :
    Bijective (fderiv ℝ boxToSpace q) := by
  have hinj : Injective (fderiv ℝ boxToSpace q) := by
    intro a b hab
    apply (bijective_mfderiv_cosPoint hq).1
    have heq : cosPoint =ᶠ[𝓝 q] (toSphereThree ∘ boxToSpace) :=
      Filter.eventuallyEq_of_mem (isOpen_coordBox.mem_nhds hq) fun x hx =>
        (toSphereThree_boxToSpace hx).symm
    rw [heq.mfderiv_eq,
      mfderiv_comp q (contMDiff_toSphereThree.mdifferentiableAt (by simp))
        (differentiableAt_boxToSpace hq).mdifferentiableAt, mfderiv_eq_fderiv]
    exact congrArg (mfderiv (𝓡 3) (𝓡 3) toSphereThree (boxToSpace q)) hab
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    boxCoordinates.toLinearEquiv.finrank_eq (f := (fderiv ℝ boxToSpace q).toLinearMap)).1 hinj⟩

/-- Open sets of the box have open images in space. -/
theorem isOpen_image_boxToSpace {U : Set (ℂ × ℝ)} (hU : IsOpen U) (hUB : U ⊆ coordBox) :
    IsOpen (boxToSpace '' U) := by
  have h : boxToSpace '' U = toSphereThree ⁻¹' (cosPoint '' U) := by
    ext v
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, (toSphereThree_boxToSpace (hUB hq)).symm⟩
    · rintro ⟨q, hq, hqv⟩
      exact ⟨q, hq, toSphereThree_injective ((toSphereThree_boxToSpace (hUB hq)).trans hqv)⟩
  rw [h]
  exact (isOpen_image_cosPoint hU hUB).preimage continuous_toSphereThree

/-- The map in formulas. -/
theorem boxToSpace_apply (q : ℂ × ℝ) :
    boxToSpace q = !₂[(2 * Complex.cos q.1).re /
        (Real.sqrt (1 + ‖2 * Complex.cos q.1‖ ^ 2) - Real.sin q.2),
      (2 * Complex.cos q.1).im / (Real.sqrt (1 + ‖2 * Complex.cos q.1‖ ^ 2) - Real.sin q.2),
      Real.cos q.2 / (Real.sqrt (1 + ‖2 * Complex.cos q.1‖ ^ 2) - Real.sin q.2)] := by
  set w := 2 * Complex.cos q.1
  have hD : Real.sqrt (1 + ‖w‖ ^ 2) ≠ 0 := by positivity
  have h0 : (cosPoint q).1 0 = (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ * w.re := by
    rw [← z₁_re, cosPoint, z₁_axisPoint, Complex.re_ofReal_mul]
  have h1 : (cosPoint q).1 1 = (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ * w.im := by
    rw [← z₁_im, cosPoint, z₁_axisPoint, Complex.im_ofReal_mul]
  have h2 : (cosPoint q).1 2 = (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ * Real.cos q.2 := by
    rw [← z₂_re, cosPoint, z₂_axisPoint, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have h3 : (cosPoint q).1 3 = (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ * Real.sin q.2 := by
    rw [← z₂_im, cosPoint, z₂_axisPoint, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have key : 1 - (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ * Real.sin q.2 =
      (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ * (Real.sqrt (1 + ‖w‖ ^ 2) - Real.sin q.2) := by
    rw [mul_sub, inv_mul_cancel₀ hD]
  ext i
  fin_cases i <;> simp only [boxToSpace, ofSphereThree, h0, h1, h2, h3, key] <;>
    simp [mul_div_mul_left _ _ (inv_ne_zero hD)]

/-- The middle point of the box. -/
theorem centre_mem_coordBox : (((Real.pi / 2 : ℝ) : ℂ), (0 : ℝ)) ∈ coordBox :=
  ⟨by simp [Real.pi_pos, half_lt_self Real.pi_pos], by simp [Real.pi_pos]⟩

/-- At the middle point the differential is `(σ, τ) ↦ (-2 Re σ, -2 Im σ, τ)`. -/
theorem fderiv_boxToSpace_centre (v : ℂ × ℝ) :
    fderiv ℝ boxToSpace (((Real.pi / 2 : ℝ) : ℂ), 0) v =
      !₂[-2 * v.1.re, -2 * v.1.im, v.2] := by
  set q₀ : ℂ × ℝ := (((Real.pi / 2 : ℝ) : ℂ), 0) with hq₀
  have hcos : Complex.cos q₀.1 = 0 := by
    show Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0
    rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hsin : Complex.sin q₀.1 = 1 := by
    show Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  have hw : HasFDerivAt (fun q : ℂ × ℝ => 2 * Complex.cos q.1)
      ((-2 : ℂ) • ContinuousLinearMap.fst ℝ ℂ ℝ) q₀ := by
    have h1 := ((Complex.hasDerivAt_cos q₀.1).const_mul 2).complexToReal_fderiv
    rw [hsin, mul_neg, mul_one] at h1
    have h2 := h1.comp q₀ (hasFDerivAt_fst (p := q₀))
    convert! h2 using 1
  set w' : ℂ × ℝ →L[ℝ] ℂ := (-2 : ℂ) • ContinuousLinearMap.fst ℝ ℂ ℝ
  have hden : HasFDerivAt
      (fun q : ℂ × ℝ => Real.sqrt (1 + ‖2 * Complex.cos q.1‖ ^ 2) - Real.sin q.2)
      (-ContinuousLinearMap.snd ℝ ℂ ℝ) q₀ := by
    have h1 := ((hasFDerivAt_const (1 : ℝ) q₀).add hw.norm_sq).sqrt
      (by simp [hcos])
    have h2 := (Real.hasDerivAt_sin q₀.2).comp_hasFDerivAt q₀
      (hasFDerivAt_snd (𝕜 := ℝ) (p := q₀))
    convert! h1.sub h2 using 1
    ext x <;> simp [hq₀]
  have hd0 : Real.sqrt (1 + ‖2 * Complex.cos q₀.1‖ ^ 2) - Real.sin q₀.2 = 1 := by
    simp [hq₀]
  have hinv : HasFDerivAt
      (fun q : ℂ × ℝ => (Real.sqrt (1 + ‖2 * Complex.cos q.1‖ ^ 2) - Real.sin q.2)⁻¹)
      (ContinuousLinearMap.snd ℝ ℂ ℝ) q₀ := by
    have h1 := (hasDerivAt_inv (one_ne_zero (α := ℝ))).comp_hasFDerivAt_of_eq q₀ hden hd0.symm
    convert! h1 using 1
    ext x <;> simp
  have hG : HasFDerivAt boxToSpace
      (boxCoordinates.toContinuousLinearMap.comp
        (((-2 : ℂ) • (1 : ℂ →L[ℝ] ℂ)).prodMap (ContinuousLinearMap.id ℝ ℝ))) q₀ := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    fin_cases i
    · have h := ((Complex.reCLM.hasFDerivAt.comp q₀ hw).mul hinv)
      convert! h.hasFDerivWithinAt (s := univ) using 1
      · funext q
        simp [boxToSpace_apply, div_eq_mul_inv]
      · ext x <;> simp [hq₀, boxCoordinates, w']
    · have h := ((Complex.imCLM.hasFDerivAt.comp q₀ hw).mul hinv)
      convert! h.hasFDerivWithinAt (s := univ) using 1
      · funext q
        simp [boxToSpace_apply, div_eq_mul_inv]
      · ext x <;> simp [hq₀, boxCoordinates, w']
    · have h := ((Real.hasDerivAt_cos q₀.2).comp_hasFDerivAt q₀
        (hasFDerivAt_snd (𝕜 := ℝ) (p := q₀))).mul hinv
      convert! h.hasFDerivWithinAt (s := univ) using 1
      · funext q
        simp [boxToSpace_apply, div_eq_mul_inv]
      · ext x <;> simp [boxCoordinates, hq₀]
  rw [hG.fderiv]
  ext i
  fin_cases i <;> simp [boxCoordinates]

/-- The Jacobian in the ordering `(Re s, Im s, θ)` is positive in the box. -/
theorem det_fderiv_boxToSpace_pos {q : ℂ × ℝ} (hq : q ∈ coordBox) :
    0 < ((fderiv ℝ boxToSpace q).comp boxCoordinates.symm.toContinuousLinearMap).det := by
  set D : ℂ × ℝ → ℝ := fun q =>
    ((fderiv ℝ boxToSpace q).comp boxCoordinates.symm.toContinuousLinearMap).det with hD
  have hcont : ContinuousOn D coordBox :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      ((contDiffOn_boxToSpace.continuousOn_fderiv_of_isOpen isOpen_coordBox (by simp)).clm_comp
        continuousOn_const))
  have hne : ∀ x ∈ coordBox, D x ≠ 0 := fun x hx h => by
    have hbij : Bijective
        ((fderiv ℝ boxToSpace x).comp boxCoordinates.symm.toContinuousLinearMap) :=
      (bijective_fderiv_boxToSpace hx).comp boxCoordinates.symm.bijective
    exact (LinearEquiv.ofBijective _ hbij).isUnit_det'.ne_zero h
  set q₀ : ℂ × ℝ := (((Real.pi / 2 : ℝ) : ℂ), 0)
  have h0 : 0 < D q₀ := by
    have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        ((fderiv ℝ boxToSpace q₀).comp boxCoordinates.symm.toContinuousLinearMap).toLinearMap =
        Matrix.diagonal ![-2, -2, 1] := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
      rw [fderiv_boxToSpace_centre]
      fin_cases i <;> fin_cases j <;> simp [boxCoordinates]
    simp only [hD, ContinuousLinearMap.det]
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, hmat,
      Matrix.det_diagonal, Fin.prod_univ_three]
    simp
  by_contra hneg
  obtain ⟨x, hx, hx0⟩ := convex_coordBox.isPreconnected.intermediate_value hq centre_mem_coordBox
    hcont ⟨not_lt.1 hneg, h0.le⟩
  exact hne x hx hx0

end BranchedCover
