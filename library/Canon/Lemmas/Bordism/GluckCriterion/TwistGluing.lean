/-
The sum of the twisted cylinder with a projective plane is a sum of the cylinder with one.
-/
import Canon.Lemmas.Bordism.GluckCriterion.TwistScaling
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.SignDet
import Canon.Lemmas.Surface.CircleSphere

/-!
# Turning over a blow-up

Let `u₁`, `u₂` glue the cylinder over `S² × S¹` to the projective plane at the ball at the south
pole over `c = 0`.  The map `ζ ↦ ζ / c` extends to a second gluing of the same manifold, at the
ball at the north pole over `c = 0`.

## Main definitions

* `Manifold.TwistFamily.turnedLeft`, `Manifold.TwistFamily.turnedRight`: the second gluing.

## Main results

* `Kirby.ProjectivePlane.IsCentreGluing.turned`: it is a gluing.
* `Kirby.ProjectivePlane.IsCentreGluing.preservesAt_turnedLeft`,
  `Kirby.ProjectivePlane.IsCentreGluing.preservesAt_turnedRight`: it preserves orientation.
-/

open Set Function Metric Module Filter Manifold.CircleSurgery Kirby Kirby.ProjectivePlane
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Manifold.TwistFamily

/-- The coordinates `(w, η) ↦ (k η, w̄ (1 + |k η|²))`, with `k` the shrinking factor at `w`. -/
def twistCoord : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4) where
  toFun p := toR4 (shrinkFactor (toR4.symm p).1 • (toR4.symm p).2,
    (1 + ‖shrinkFactor (toR4.symm p).1 • (toR4.symm p).2‖ ^ 2) • conj (toR4.symm p).1)
  invFun x := toR4 ((1 + ‖(toR4.symm x).1‖ ^ 2)⁻¹ • conj (toR4.symm x).2,
    (shrinkFactor ((1 + ‖(toR4.symm x).1‖ ^ 2)⁻¹ • conj (toR4.symm x).2))⁻¹ • (toR4.symm x).1)
  left_inv p := by
    have h : (1 + ‖shrinkFactor (toR4.symm p).1 • (toR4.symm p).2‖ ^ 2) ≠ 0 := by positivity
    simp only [ContinuousLinearEquiv.symm_apply_apply, Complex.real_smul, map_mul,
      Complex.conj_ofReal, Complex.conj_conj]
    simp only [← Complex.real_smul, smul_smul, inv_mul_cancel₀ h, one_smul,
      inv_mul_cancel₀ (shrinkFactor_pos _).ne', Prod.mk.eta,
      ContinuousLinearEquiv.apply_symm_apply]
  right_inv x := by
    have h : (1 + ‖(toR4.symm x).1‖ ^ 2) ≠ 0 := by positivity
    simp only [ContinuousLinearEquiv.symm_apply_apply, smul_smul,
      mul_inv_cancel₀ (shrinkFactor_pos _).ne', one_smul]
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    simp only [← Complex.real_smul, smul_smul, mul_inv_cancel₀ h, one_smul, Prod.mk.eta,
      ContinuousLinearEquiv.apply_symm_apply]
  contMDiff_toFun := by
    refine ContDiff.contMDiff ?_
    have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 4) => (toR4.symm p).1 :=
      contDiff_fst.comp toR4.symm.contDiff
    have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 4) => (toR4.symm p).2 :=
      contDiff_snd.comp toR4.symm.contDiff
    have ha := (contDiff_shrinkFactor.comp h1).smul h2
    exact toR4.contDiff.comp (ha.prodMk
      ((contDiff_const.add ((contDiff_norm_sq ℝ).comp ha)).smul (Complex.conjCLE.contDiff.comp h1)))
  contMDiff_invFun := by
    refine ContDiff.contMDiff ?_
    have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 4) => (toR4.symm p).1 :=
      contDiff_fst.comp toR4.symm.contDiff
    have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 4) => (toR4.symm p).2 :=
      contDiff_snd.comp toR4.symm.contDiff
    have hw := ((contDiff_const.add ((contDiff_norm_sq ℝ).comp h1)).inv fun p =>
      (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖(toR4.symm p).1‖)).ne').smul
        (Complex.conjCLE.contDiff.comp h2)
    exact toR4.contDiff.comp (hw.prodMk (((contDiff_shrinkFactor.comp hw).inv fun p =>
      (shrinkFactor_pos _).ne').smul h1))

/-- The change of coordinates between the two charts at the exceptional line. -/
def flipFun (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  let β := (toR4.symm p).1
  let v := (1 + ‖β‖ ^ 2)⁻¹ • conj (toR4.symm p).2
  let a := (shrinkFactor (v * β))⁻¹ • v
  toR4 (a, (1 + ‖a‖ ^ 2) • (shrinkFactor (v * β) • conj β))

/-- The change of coordinates is an involution. -/
theorem flipFun_flipFun (p : EuclideanSpace ℝ (Fin 4)) : flipFun (flipFun p) = p := by
  simp only [flipFun, ContinuousLinearEquiv.symm_apply_apply]
  set β := (toR4.symm p).1 with hβ
  set z := (toR4.symm p).2 with hz
  set v := (1 + ‖β‖ ^ 2)⁻¹ • conj z
  set k := shrinkFactor (v * β)
  have hk : k ≠ 0 := (shrinkFactor_pos _).ne'
  set a := k⁻¹ • v
  have hv' : (1 + ‖a‖ ^ 2)⁻¹ • conj ((1 + ‖a‖ ^ 2) • (k • conj β)) = k • β := by
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    simp only [← Complex.real_smul, smul_smul]
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hprod : k • β * a = v * β := by
    simp only [a, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hk, one_smul,
      mul_comm β v]
  rw [hv', hprod, smul_smul, inv_mul_cancel₀ hk, one_smul]
  have hz' : (1 + ‖β‖ ^ 2) • (k • conj a) = z := by
    simp only [a, v, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    simp only [← Complex.real_smul, smul_smul]
    rw [show (1 + ‖β‖ ^ 2) * (k * (k⁻¹ * (1 + ‖β‖ ^ 2)⁻¹)) = 1 by field_simp, one_smul]
  rw [hz', hβ, hz, Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]

/-- The change of coordinates as a diffeomorphism. -/
def flipCoord : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4) :=
  have h : ContMDiff (𝓡 4) (𝓡 4) ∞ flipFun := by
    refine ContDiff.contMDiff ?_
    have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 4) => (toR4.symm p).1 :=
      contDiff_fst.comp toR4.symm.contDiff
    have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 4) => (toR4.symm p).2 :=
      contDiff_snd.comp toR4.symm.contDiff
    have hv := ((contDiff_const.add ((contDiff_norm_sq ℝ).comp h1)).inv fun p =>
      (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖(toR4.symm p).1‖)).ne').smul
        (Complex.conjCLE.contDiff.comp h2)
    have hk := contDiff_shrinkFactor.comp (hv.mul h1)
    have ha := (hk.inv fun p => (shrinkFactor_pos _).ne').smul hv
    exact toR4.contDiff.comp (ha.prodMk ((contDiff_const.add ((contDiff_norm_sq ℝ).comp ha)).smul
      (hk.smul (Complex.conjCLE.contDiff.comp h1))))
  ⟨⟨flipFun, flipFun, flipFun_flipFun, flipFun_flipFun⟩, h, h⟩

open scoped Classical in
/-- The second gluing map of the cylinder. -/
def turnedLeft {X : Type*}
    (u₁ : Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle → X)
    (u₂ : ProjectivePlane → X)
    (m : Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) : X :=
  if scale (base m) = 0 then u₂ (affinePoint 0 (planeNumber (southCoord m.2.1)) 0)
  else u₁ (fibrewise (fun c => c⁻¹) m)

open scoped Classical in
/-- The second gluing map of the projective plane. -/
def turnedRight {X : Type*}
    (u₁ : Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle → X)
    (u₂ : ProjectivePlane → X) (q : ProjectivePlane) : X :=
  if q ∈ affine 1 then u₁ (northBall (swapCoord (twistCoord.symm (chartFun 1 q))))
  else u₂ (chartInv 1 (flipCoord (chartFun 0 q)))

/-- The exchange of coordinates, in complex coordinates. -/
theorem swapCoord_toR4 (a b : ℂ) : swapCoord (toR4 (a, b)) = toR4 (b, a) := by
  simp [swapCoord]

/-- The twisting coordinates in complex coordinates. -/
theorem twistCoord_toR4 (w η : ℂ) : twistCoord (toR4 (w, η)) =
    toR4 (shrinkFactor w • η, (1 + ‖shrinkFactor w • η‖ ^ 2) • conj w) := by
  show toR4 _ = _
  simp only [ContinuousLinearEquiv.symm_apply_apply]

/-- The flip in complex coordinates. -/
theorem flipCoord_toR4 (β z : ℂ) : flipCoord (toR4 (β, z)) =
    toR4 ((shrinkFactor ((1 + ‖β‖ ^ 2)⁻¹ • conj z * β))⁻¹ • ((1 + ‖β‖ ^ 2)⁻¹ • conj z),
      (1 + ‖(shrinkFactor ((1 + ‖β‖ ^ 2)⁻¹ • conj z * β))⁻¹ • ((1 + ‖β‖ ^ 2)⁻¹ • conj z)‖ ^ 2) •
        (shrinkFactor ((1 + ‖β‖ ^ 2)⁻¹ • conj z * β) • conj β)) := by
  show flipFun _ = _
  simp only [flipFun, ContinuousLinearEquiv.symm_apply_apply]

/-- The inversion of `(w, η)` in the chart `0`. -/
theorem chartInv_two_inversion_zero {w : ℂ} (hw : w ≠ 0) (η : ℂ) :
    chartInv 2 (EuclideanGeometry.inversion 0 1 (toR4 (w, η))) =
      affinePoint 0 (η / w) ((1 + ‖η / w‖ ^ 2) • conj w) := by
  obtain ⟨x, -, hx, hx'⟩ := exists_chartInv_two (i := 0) (q := η / w) (z := w⁻¹)
    (z' := (1 + ‖η / w‖ ^ 2) • conj w) (by decide) (inv_ne_zero hw) (by
      rw [Complex.real_smul, mul_assoc, ← map_mul, mul_inv_cancel₀ hw, map_one, mul_one])
  have : x = toR4 (w, η) := by
    refine (chartFun_chartInv 2 x).symm.trans ?_
    rw [hx]
    have h20 : Fin.succAbove (2 : Fin 3) 0 = 0 := rfl
    have h21 : Fin.succAbove (2 : Fin 3) 1 = 1 := rfl
    simp [affinePoint, chartInv, chartFun, coord_mk, vec_zero, h20, h21, hw]
  rw [this] at hx'
  exact hx'

/-- The inversion of `(w, η)` in the chart `1`. -/
theorem chartInv_two_inversion_one {η : ℂ} (hη : η ≠ 0) (w : ℂ) :
    chartInv 2 (EuclideanGeometry.inversion 0 1 (toR4 (w, η))) =
      affinePoint 1 (w / η) ((1 + ‖w / η‖ ^ 2) • conj η) := by
  obtain ⟨x, -, hx, hx'⟩ := exists_chartInv_two (i := 1) (q := w / η) (z := η⁻¹)
    (z' := (1 + ‖w / η‖ ^ 2) • conj η) (by decide) (inv_ne_zero hη) (by
      rw [Complex.real_smul, mul_assoc, ← map_mul, mul_inv_cancel₀ hη, map_one, mul_one])
  have : x = toR4 (w, η) := by
    refine (chartFun_chartInv 2 x).symm.trans ?_
    rw [hx]
    have h20 : Fin.succAbove (2 : Fin 3) 0 = 0 := rfl
    have h21 : Fin.succAbove (2 : Fin 3) 1 = 1 := rfl
    simp [affinePoint, chartInv, chartFun, coord_mk, vec_one, h20, h21, hη]
  rw [this] at hx'
  exact hx'

/-- The inverse dilation of the ball at the south pole. -/
theorem fibrewise_inv_southBall {w : ℂ} (hw : w ≠ 0) (η : ℂ) :
    fibrewise (fun c => c⁻¹) (southBall (toR4 (w, η))) =
      southBall (toR4 (w, η * shrink w)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [fibrewise, southBall, pointOver]
  · show fibreScale _ (southBall (toR4 (w, η))).2.1 = _
    rw [scale_base_southBall]
    simp only [southBall, pointOver, ContinuousLinearEquiv.symm_apply_apply]
    rw [fibreScale_southParam (inv_ne_zero (mt shrink_eq_zero_iff.1 hw)), div_inv_eq_mul]
  · simp [fibrewise, southBall, pointOver]

/-- The inverse dilation of the ball at the north pole. -/
theorem fibrewise_inv_northBall (ζ w : ℂ) :
    fibrewise (fun c => c⁻¹) (northBall (toR4 (ζ, w))) =
      northBall (toR4 (ζ / shrink w, w)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [fibrewise, northBall, pointOver]
  · show fibreScale _ (northBall (toR4 (ζ, w))).2.1 = _
    rw [scale_base_northBall]
    simp only [northBall, pointOver, ContinuousLinearEquiv.symm_apply_apply]
    rw [fibreScale_toSphere, planeNumber.apply_symm_apply, inv_mul_eq_div]
  · simp [fibrewise, northBall, pointOver]

/-- A point of the ball at the north pole off its centre line is one of the ball at the south
pole. -/
theorem northBall_eq_southBall {ζ : ℂ} (hζ : ζ ≠ 0) (w : ℂ) :
    northBall (toR4 (ζ, w)) = southBall (toR4 (w, ζ⁻¹)) := by
  simp [northBall, southBall, pointOver, toSphere_eq_southParam hζ]

/-- The ball at the north pole avoids the south pole. -/
theorem northBall_ne_southBall_zero (p : EuclideanSpace ℝ (Fin 4)) :
    northBall p ≠ southBall 0 := fun e => by
  have := congrArg (fun m => (m.2.1 : EuclideanSpace ℝ (Fin 3)) 2) e
  refine toSphere_third_ne _ (this.trans ?_)
  simp [southBall, pointOver, southParam, coe_flipSphere, negCoord_apply, coe_toSphere]

/-- The ball at the south pole avoids the north pole. -/
theorem southBall_ne_northBall_zero (p : EuclideanSpace ℝ (Fin 4)) :
    southBall p ≠ northBall 0 := fun e => by
  have := congrArg (fun m => (m.2.1 : EuclideanSpace ℝ (Fin 3)) 2) e
  refine southParam_third_ne _ (this.trans ?_)
  simp [northBall, pointOver, coe_toSphere]

/-- A point over `c = 0` off one pole is in the ball at the other. -/
theorem exists_southBall_eq
    {m : Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hc : scale (base m) = 0) (hm : m ≠ northBall 0) : ∃ η, southBall (toR4 (0, η)) = m := by
  rcases exists_southParam_or_eq m.2.1 with ⟨q, hq⟩ | hq
  · refine ⟨planeNumber q, ?_⟩
    rw [eq_pointOver_of_scale_eq_zero hc, ← hq]
    simp [southBall, pointOver]
  · refine absurd ?_ hm
    rw [eq_pointOver_of_scale_eq_zero hc, hq]
    simp [northBall, pointOver]

/-- A point over `c = 0` off the south pole is in the ball at the north pole. -/
theorem exists_northBall_eq
    {m : Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hc : scale (base m) = 0) (hm : m ≠ southBall 0) : ∃ ζ, northBall (toR4 (ζ, 0)) = m := by
  rcases exists_toSphere_or_eq m.2.1 with ⟨q, hq⟩ | hq
  · refine ⟨planeNumber q, ?_⟩
    rw [eq_pointOver_of_scale_eq_zero hc, ← hq]
    simp [northBall, pointOver]
  · refine absurd ?_ hm
    rw [eq_pointOver_of_scale_eq_zero hc, hq]
    simp [southBall, pointOver]

/-- A linear map with positive determinant preserves a constant orientation. -/
theorem preservesAt_ofModel_of_det_pos
    (oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))))
    {f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} {x : EuclideanSpace ℝ (Fin 4)}
    {L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)} (hf : HasFDerivAt f L x)
    (hd : 0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))) :
    (Orientation.ofModel (𝓡 4) oE).PreservesAt (Orientation.ofModel (𝓡 4) oE) f x := by
  let A := LinearMap.equivOfDetNeZero _ hd.ne'
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv, hf.fderiv]
    rfl
  · exact (Orientation.PreservesAt.reindex_map_eq_self_iff A A.finrank_eq oE).2 hd

/-- The exchange of the two complex coordinates has determinant one. -/
theorem det_swapCoord :
    LinearMap.det (swapCoord.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have h : (fun i => (swapCoord.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (b i)) =
      ![b 2, b 3, b 0, b 1] := by
    funext i
    fin_cases i <;> ext j <;> fin_cases j <;>
      simp [b, swapCoord, toR4_apply, toR4_symm_apply]
  have e := Basis.det_comp b (swapCoord.toLinearEquiv :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) b
  rw [Basis.det_self, mul_one] at e
  rw [← e, comp_def, h, Basis.det_apply, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Basis.toMatrix_apply, b, Fin.succAbove]

/-- The half turn preserves orientation. -/
theorem preserves_halfTurn :
    ((Orientation.icc 0 1).prod ((sphereOrientation 2).prod Surface.circleOrientation)).Preserves
      ((Orientation.icc 0 1).prod ((sphereOrientation 2).prod Surface.circleOrientation))
      halfTurn := by
  have hr : (sphereOrientation 2).Preserves (sphereOrientation 2)
      ((flipSphere 2).trans (flipSphere 1)) := by
    have e : ⇑((flipSphere 2).trans (flipSphere 1)) =
        sphereEquiv ((negCoord 2).trans (negCoord 1)) := rfl
    rw [e, preserves_sphereEquiv_iff]
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have h : (fun i => (((negCoord 2).trans (negCoord 1)).toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (b i)) =
        ![b 0, -b 1, -b 2] := by
      funext i
      fin_cases i <;> ext j <;> fin_cases j <;> simp [b, negCoord_apply]
    have e' := Basis.det_comp b (((negCoord 2).trans (negCoord 1)).toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) b
    rw [Basis.det_self, mul_one] at e'
    rw [← e', comp_def, h, det_basisFun_three]
    simp [b]
  exact Orientation.Preserves.prodMap (fun x => Orientation.preservesAt_id _ x)
    (Orientation.Preserves.prodMap hr (fun x => Orientation.preservesAt_id _ x)
      (((flipSphere 2).trans (flipSphere 1)).mdifferentiable (by simp))
      mdifferentiable_id)
    mdifferentiable_id
    ((((flipSphere 2).trans (flipSphere 1)).prodCongr
      (Diffeomorph.refl (𝓡 1) Circle ∞)).mdifferentiable (by simp))

/-- The ball at the north pole has the orientation of the ball at the south pole. -/
theorem preserves_northBall {oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
    (hs : (Orientation.ofModel (𝓡 4) oE).Preserves
      ((Orientation.icc 0 1).prod ((sphereOrientation 2).prod Surface.circleOrientation))
      southBall) :
    (Orientation.ofModel (𝓡 4) oE).Preserves
      ((Orientation.icc 0 1).prod ((sphereOrientation 2).prod Surface.circleOrientation))
      northBall := fun p => by
  refine (Orientation.PreservesAt.comp
    (preserves_halfTurn _)
    (Orientation.PreservesAt.comp (hs _)
      (preservesAt_ofModel_of_det_pos oE (x := p) swapCoord.hasFDerivAt
        (zero_lt_one.trans_eq det_swapCoord.symm))
      ((isLocalDiffeomorph_southBall _).contMDiffAt.mdifferentiableAt (by simp))
      swapCoord.differentiableAt.mdifferentiableAt)
    (halfTurn.contMDiff.mdifferentiableAt (by simp))
    ((IsLocalDiffeomorphAt.comp _ _ (swapCoord.toDiffeomorph.isLocalDiffeomorph p)
      (isLocalDiffeomorph_southBall _)).contMDiffAt.mdifferentiableAt
        (by simp))).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun x => (northBall_eq x).symm

end Manifold.TwistFamily

namespace Kirby.ProjectivePlane.IsCentreGluing

open Manifold Manifold.TwistFamily

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  {u₁ : Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle → X}
  {u₂ : ProjectivePlane → X}

/-- On the ball at the south pole the second map is the map of the plane in twisted
coordinates. -/
theorem turnedLeft_southBall
    (h : IsCentreGluing ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) southBall u₁ u₂)
    (p : EuclideanSpace ℝ (Fin 4)) :
    turnedLeft u₁ u₂ (southBall p) = u₂ (chartInv 0 (twistCoord p)) := by
  obtain ⟨⟨w, η⟩, rfl⟩ := toR4.surjective p
  unfold turnedLeft
  rw [scale_base_southBall, ContinuousLinearEquiv.symm_apply_apply, twistCoord_toR4]
  split_ifs with hc
  · rw [shrink_eq_zero_iff] at hc
    subst hc
    simp [southBall, pointOver, southCoord_southParam, shrinkFactor, affinePoint]
  · have hw : w ≠ 0 := mt shrink_eq_zero_iff.2 hc
    have hx : toR4 (w, η * shrink w) ≠ 0 := fun e =>
      hw (Prod.ext_iff.1 (toR4.injective (e.trans (map_zero toR4).symm))).1
    rw [fibrewise_inv_southBall hw, h.glue _ hx, chartInv_two_inversion_zero hw,
      show η * shrink w / w = shrinkFactor w • η by
        rw [shrink, Complex.real_smul, Complex.real_smul]; field_simp]
    rfl

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] in
/-- In the chart `1` the second map of the plane is the first one of the cylinder. -/
theorem turnedRight_chartInv_one (p : EuclideanSpace ℝ (Fin 4)) :
    turnedRight u₁ u₂ (chartInv 1 (twistCoord p)) = u₁ (northBall (swapCoord p)) := by
  unfold turnedRight
  rw [if_pos (chartInv_mem_affine 1 _), chartFun_chartInv, Diffeomorph.symm_apply_apply]

/-- In the chart `0` the second map of the plane is the flip. -/
theorem turnedRight_chartInv_zero
    (h : IsCentreGluing ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) southBall u₁ u₂)
    (p : EuclideanSpace ℝ (Fin 4)) :
    turnedRight u₁ u₂ (chartInv 0 p) = u₂ (chartInv 1 (flipCoord p)) := by
  obtain ⟨⟨β, z⟩, rfl⟩ := toR4.surjective p
  by_cases hβ : β = 0
  · have : chartInv 0 (toR4 (β, z)) ∉ affine 1 := by
      simp [chartInv, mk_mem_affine, vec_zero, hβ]
    unfold turnedRight
    rw [if_neg this, chartFun_chartInv]
  · set v := (1 + ‖β‖ ^ 2)⁻¹ • conj z
    set k := shrinkFactor (v * β)
    have hk : k ≠ 0 := (shrinkFactor_pos _).ne'
    set ζ := k⁻¹ • β⁻¹
    have hζ : ζ ≠ 0 := smul_ne_zero (inv_ne_zero hk) (inv_ne_zero hβ)
    have hpt : chartInv 0 (toR4 (β, z)) = chartInv 1 (twistCoord (toR4 (v * β, ζ))) := by
      have e1 : shrinkFactor (v * β) • ζ = β⁻¹ := by
        rw [smul_smul, mul_inv_cancel₀ hk, one_smul]
      have e2 : (1 + ‖β⁻¹‖ ^ 2) • conj (v * β) = z / β := by
        have hb : (β : ℂ) * conj β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.sq_norm]
        have h1 : ((1 + ‖β‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
        have h2 : (1 + ‖β⁻¹‖ ^ 2) * (1 + ‖β‖ ^ 2)⁻¹ = (‖β‖ ^ 2)⁻¹ := by
          have := norm_pos_iff.2 hβ
          rw [norm_inv]
          field_simp
          ring
        simp only [v, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.conj_conj]
        rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, h2, Complex.ofReal_inv, ← hb]
        have hcb : conj β ≠ 0 := fun e => hβ (by simpa using congrArg conj e)
        field_simp
      rw [twistCoord_toR4, e1, e2]
      show affinePoint 0 β z = affinePoint 1 β⁻¹ (z / β)
      rw [affinePoint_eq_mk, affinePoint_eq_mk]
      refine mk_eq_mk_iff.2 ⟨β, funext fun l => ?_⟩
      fin_cases l <;> simp [vec_zero, vec_one, hβ, mul_div_cancel₀]
    have hx : toR4 (v * β, ζ⁻¹) ≠ 0 := fun e =>
      inv_ne_zero hζ (by simpa using congrArg (fun p => (toR4.symm p).2) e)
    have e3 : ζ⁻¹ = k • β := by
      simp [ζ, Complex.real_smul, mul_comm]
    have e4 : v * β / ζ⁻¹ = k⁻¹ • v := by
      rw [e3, Complex.real_smul, Complex.real_smul, Complex.ofReal_inv]
      have : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
      field_simp
    rw [hpt, turnedRight_chartInv_one, swapCoord_toR4, northBall_eq_southBall hζ,
      h.glue _ hx, chartInv_two_inversion_one (inv_ne_zero hζ), e4, e3, flipCoord_toR4]
    simp only [affinePoint, Complex.real_smul, map_mul, Complex.conj_ofReal]
    rfl

/-- The two maps agree on the neck at the north pole. -/
theorem turned_glue (h : IsCentreGluing ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) southBall u₁ u₂)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    turnedLeft u₁ u₂ (northBall x) =
      turnedRight u₁ u₂ (chartInv 2 (EuclideanGeometry.inversion 0 1 x)) := by
  obtain ⟨⟨ζ, w⟩, rfl⟩ := toR4.surjective x
  by_cases hw : w = 0
  · subst hw
    have hζ : ζ ≠ 0 := fun e => hx (by rw [e]; exact map_zero toR4)
    have h0 : scale (base (northBall (toR4 (ζ, 0)))) = 0 := by
      rw [scale_base_northBall, ContinuousLinearEquiv.symm_apply_apply, shrink_eq_zero_iff]
    unfold turnedLeft
    rw [if_pos h0, chartInv_two_inversion_zero hζ, zero_div]
    show _ = turnedRight u₁ u₂ (chartInv 0 _)
    rw [turnedRight_chartInv_zero h, flipCoord_toR4, northBall_eq_southBall hζ]
    refine congrArg u₂ ?_
    show _ = affinePoint 1 _ _
    rw [affinePoint_eq_mk, affinePoint_eq_mk]
    refine mk_eq_mk_iff.2 ⟨ζ⁻¹, funext fun l => ?_⟩
    simp [southBall, pointOver, southCoord_southParam, shrinkFactor]
    fin_cases l <;> simp [vec_zero, vec_one, hζ]
  · have hc : scale (base (northBall (toR4 (ζ, w)))) ≠ 0 := by
      rw [scale_base_northBall, ContinuousLinearEquiv.symm_apply_apply]
      exact mt shrink_eq_zero_iff.1 hw
    unfold turnedLeft
    rw [if_neg hc, fibrewise_inv_northBall, chartInv_two_inversion_one hw]
    show _ = turnedRight u₁ u₂ (chartInv 1 (toR4 _))
    have e : shrinkFactor w • (ζ / shrink w) = ζ / w := by
      have : (shrinkFactor w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (shrinkFactor_pos w).ne'
      rw [shrink, Complex.real_smul, Complex.real_smul]
      field_simp
    rw [← e, ← twistCoord_toR4, turnedRight_chartInv_one, swapCoord_toR4]

/-- The maps of the first gluing send points of different kinds to different points. -/
theorem ne_affinePoint {i : Fin 3} (hi : i ≠ 2)
    (h : IsCentreGluing ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) southBall u₁ u₂)
    {a : Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (ha : a ≠ southBall 0) (q : ℂ) : u₁ a ≠ u₂ (affinePoint i q 0) := fun e => by
  obtain ⟨w, -, -, hw⟩ := h.eq_iff _ _ ha (ne_centre_of_mem hi (affinePoint_mem i _ _)) e
  have := chartInv_mem_affine 2 (EuclideanGeometry.inversion 0 1 w)
  rw [← hw, affinePoint_eq_mk, mk_mem_affine] at this
  exact this (vec_last hi _)

/-- Off the centre of the chart `2` a point is in one of the other two charts. -/
theorem mem_affine_zero_or_one {q : ProjectivePlane} (hq : q ≠ chartInv 2 0) :
    q ∈ affine 0 ∨ q ∈ affine 1 := by
  by_contra hn
  push Not at hn
  obtain ⟨v, rfl⟩ := surjective_mk q
  rw [mk_mem_affine, mk_mem_affine, not_not, not_not] at hn
  refine hq (mk_eq_mk_iff.2 ⟨v.1 2, funext fun l => ?_⟩)
  fin_cases l <;> simp [vec_two, hn.1, hn.2]

/-- The points of the chart `1` in twisted coordinates. -/
theorem exists_twistCoord {q : ProjectivePlane} (hq : q ∈ affine 1) :
    ∃ p, chartInv 1 (twistCoord p) = q :=
  ⟨twistCoord.symm (chartFun 1 q), by rw [Diffeomorph.apply_symm_apply, chartInv_chartFun hq]⟩

/-- Outside the chart `1` the second map of the plane lands on the exceptional line. -/
theorem exists_turnedRight_eq
    (h : IsCentreGluing ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) southBall u₁ u₂)
    {q : ProjectivePlane} (hq : q ≠ chartInv 2 0)
    (hq1 : q ∉ affine 1) :
    ∃ y, turnedRight u₁ u₂ q = u₂ (affinePoint 1 y 0) ∧ q = affinePoint 0 0 (conj y) := by
  obtain ⟨β, z, rfl⟩ := exists_affinePoint ((mem_affine_zero_or_one hq).resolve_right hq1)
  have hβ : β = 0 := by
    rw [affinePoint_eq_mk, mk_mem_affine, not_not] at hq1
    simpa [vec_zero] using hq1
  subst hβ
  refine ⟨conj z, ?_, by rw [Complex.conj_conj]⟩
  show turnedRight u₁ u₂ (chartInv 0 _) = _
  rw [turnedRight_chartInv_zero h, flipCoord_toR4]
  simp [shrinkFactor, affinePoint]

/-- Over `c = 0` the second map of the cylinder lands on the exceptional line. -/
theorem turnedLeft_southBall_zero
    (h : IsCentreGluing ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) southBall u₁ u₂)
    (η : ℂ) :
    turnedLeft u₁ u₂ (southBall (toR4 (0, η))) = u₂ (affinePoint 0 η 0) := by
  rw [h.turnedLeft_southBall, twistCoord_toR4]
  simp [shrinkFactor, affinePoint]

/-- The inverse dilation avoids the south pole over `c = 0`. -/
theorem fibrewise_inv_ne
    {m : Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hm : scale (base m) ≠ 0) : fibrewise (fun c => c⁻¹) m ≠ southBall 0 := fun e => hm (by
  rw [← base_fibrewise (fun c => c⁻¹), e, scale_base_southBall, map_zero, shrink_eq_zero_iff]
  rfl)

/-- The second map of the plane is injective. -/
theorem injOn_turnedRight
    (h : IsCentreGluing ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) southBall u₁ u₂)
    : InjOn (turnedRight u₁ u₂) {chartInv 2 0}ᶜ := by
  intro q hq q' hq' e
  by_cases h1 : q ∈ affine 1 <;> by_cases h2 : q' ∈ affine 1
  · obtain ⟨p, rfl⟩ := exists_twistCoord h1
    obtain ⟨p', rfl⟩ := exists_twistCoord h2
    rw [turnedRight_chartInv_one, turnedRight_chartInv_one] at e
    rw [swapCoord.injective (injective_northBall (h.injOn₁ (northBall_ne_southBall_zero _)
      (northBall_ne_southBall_zero _) e))]
  · obtain ⟨p, rfl⟩ := exists_twistCoord h1
    obtain ⟨y, hy, -⟩ := h.exists_turnedRight_eq hq' h2
    rw [turnedRight_chartInv_one, hy] at e
    exact absurd e (h.ne_affinePoint (by decide) (northBall_ne_southBall_zero _) y)
  · obtain ⟨p, rfl⟩ := exists_twistCoord h2
    obtain ⟨y, hy, -⟩ := h.exists_turnedRight_eq hq h1
    rw [turnedRight_chartInv_one, hy] at e
    exact absurd e.symm (h.ne_affinePoint (by decide) (northBall_ne_southBall_zero _) y)
  · obtain ⟨y, hy, rfl⟩ := h.exists_turnedRight_eq hq h1
    obtain ⟨y', hy', rfl⟩ := h.exists_turnedRight_eq hq' h2
    rw [hy, hy'] at e
    rw [(affinePoint_inj (h.injOn₂ (ne_centre_of_mem (by decide) (chartInv_mem_affine 1 _))
      (ne_centre_of_mem (by decide) (chartInv_mem_affine 1 _)) e)).1]

/-- The second map of the cylinder is injective. -/
theorem injOn_turnedLeft
    (h : IsCentreGluing ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) southBall u₁ u₂)
    : InjOn (turnedLeft u₁ u₂) {northBall 0}ᶜ := by
  intro m hm m' hm' e
  by_cases h0 : scale (base m) = 0 <;> by_cases h0' : scale (base m') = 0
  · obtain ⟨η, rfl⟩ := exists_southBall_eq h0 hm
    obtain ⟨η', rfl⟩ := exists_southBall_eq h0' hm'
    rw [h.turnedLeft_southBall_zero, h.turnedLeft_southBall_zero] at e
    rw [(affinePoint_inj (h.injOn₂ (ne_centre_of_mem (by decide) (chartInv_mem_affine 0 _))
      (ne_centre_of_mem (by decide) (chartInv_mem_affine 0 _)) e)).1]
  · obtain ⟨η, rfl⟩ := exists_southBall_eq h0 hm
    rw [h.turnedLeft_southBall_zero] at e
    exact absurd ((if_neg h0').symm.trans e.symm)
      (h.ne_affinePoint (by decide) (fibrewise_inv_ne h0') η)
  · obtain ⟨η, rfl⟩ := exists_southBall_eq h0' hm'
    rw [h.turnedLeft_southBall_zero] at e
    exact absurd ((if_neg h0).symm.trans e) (h.ne_affinePoint (by decide) (fibrewise_inv_ne h0) η)
  · have e' := h.injOn₁ (fibrewise_inv_ne h0) (fibrewise_inv_ne h0')
      ((if_neg h0).symm.trans (e.trans (if_neg h0')))
    exact fibrewiseDiffeo.toPartialEquiv.injOn h0 h0' e'

/-- The two images meet only in the neck at the north pole. -/
theorem turned_eq_iff (h : IsCentreGluing ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) southBall u₁ u₂)
    {m : Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle} {q : ProjectivePlane}
    (hm : m ≠ northBall 0) (hq : q ≠ chartInv 2 0)
    (e : turnedLeft u₁ u₂ m = turnedRight u₁ u₂ q) :
    ∃ w, w ≠ 0 ∧ m = northBall w ∧ q = chartInv 2 (EuclideanGeometry.inversion 0 1 w) := by
  obtain ⟨x, rfl⟩ : ∃ x, northBall x = m := by
    by_cases h0 : scale (base m) = 0
    · obtain ⟨η, rfl⟩ := exists_southBall_eq h0 hm
      rw [h.turnedLeft_southBall_zero] at e
      by_cases hq1 : q ∈ affine 1
      · obtain ⟨p, rfl⟩ := exists_twistCoord hq1
        rw [turnedRight_chartInv_one] at e
        exact absurd e.symm (h.ne_affinePoint (by decide) (northBall_ne_southBall_zero _) η)
      · obtain ⟨y, hy, -⟩ := h.exists_turnedRight_eq hq hq1
        rw [hy] at e
        have e' := h.injOn₂ (ne_centre_of_mem (by decide) (chartInv_mem_affine 0 _))
          (ne_centre_of_mem (by decide) (chartInv_mem_affine 1 _)) e
        change affinePoint 0 η 0 = affinePoint 1 y 0 at e'
        rw [affinePoint_eq_mk, affinePoint_eq_mk] at e'
        obtain ⟨a, ha⟩ := mk_eq_mk_iff.1 e'
        have hη : η ≠ 0 := fun h' => by
          have := congrFun ha 1
          simp [vec_zero, vec_one, h'] at this
          have := congrFun ha 0
          simp_all [vec_zero, vec_one]
        exact ⟨toR4 (η⁻¹, 0), by rw [northBall_eq_southBall (inv_ne_zero hη), inv_inv]⟩
    · by_cases hq1 : q ∈ affine 1
      · obtain ⟨p, rfl⟩ := exists_twistCoord hq1
        rw [turnedRight_chartInv_one] at e
        have e' := h.injOn₁ (fibrewise_inv_ne h0) (northBall_ne_southBall_zero _)
          ((if_neg h0).symm.trans e)
        obtain ⟨⟨w, ζ⟩, rfl⟩ := toR4.surjective p
        rw [swapCoord_toR4] at e'
        refine ⟨toR4 (ζ * shrink w, w), fibrewiseDiffeo.toPartialEquiv.injOn ?_ h0 ?_⟩
        all_goals have hw : shrink w ≠ 0 := fun hw0 => h0 (by
          have := congrArg (fun m => scale (base m)) e'
          simpa [base_fibrewise, scale_base_northBall, hw0] using this)
        · show scale (base (northBall _)) ≠ 0
          rw [scale_base_northBall, ContinuousLinearEquiv.symm_apply_apply]
          exact hw
        · show fibrewise _ _ = fibrewise _ m
          rw [e', fibrewise_inv_northBall, mul_div_cancel_right₀ _ hw]
      · obtain ⟨y, hy, -⟩ := h.exists_turnedRight_eq hq hq1
        exact absurd (((if_neg h0).symm.trans e).trans hy)
          (h.ne_affinePoint (by decide) (fibrewise_inv_ne h0) y)
  have hx : x ≠ 0 := fun e' => hm (by rw [e'])
  refine ⟨x, hx, rfl, h.injOn_turnedRight hq ?_ (e.symm.trans (h.turned_glue hx))⟩
  exact fun e' => hx ((EuclideanGeometry.inversion_eq_center one_ne_zero).1
    ((chartFun_chartInv 2 _).symm.trans ((congrArg (chartFun 2) e').trans
      (chartFun_chartInv 2 _))))

/-- The two images cover. -/
theorem turned_cover (h : IsCentreGluing ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) southBall u₁ u₂) (x : X) :
    (∃ a, a ≠ northBall 0 ∧ turnedLeft u₁ u₂ a = x) ∨
      ∃ b, b ≠ chartInv 2 0 ∧ turnedRight u₁ u₂ b = x := by
  have hn0 : scale (base (northBall (0 : EuclideanSpace ℝ (Fin 4)))) = 0 := by
    rw [scale_base_northBall, map_zero, shrink_eq_zero_iff]
    rfl
  rcases h.cover x with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · by_cases h0 : scale (base a) = 0
    · obtain ⟨ζ, rfl⟩ := exists_northBall_eq h0 ha
      exact Or.inr ⟨chartInv 1 (twistCoord (toR4 (0, ζ))),
        ne_centre_of_mem (by decide) (chartInv_mem_affine 1 _), by
        rw [turnedRight_chartInv_one, swapCoord_toR4]⟩
    · have h0' : scale (base (fibrewise id a)) ≠ 0 := h0
      exact Or.inl ⟨fibrewise id a, fun e => h0' (by rw [e, hn0]), (if_neg h0').trans
        (congrArg u₁ (fibrewise_fibrewise (fun c hc => inv_mul_cancel₀ hc) h0))⟩
  · rcases mem_affine_zero_or_one hb with hb0 | hb1
    · refine Or.inl ⟨southBall (twistCoord.symm (chartFun 0 b)),
        southBall_ne_northBall_zero _, ?_⟩
      rw [h.turnedLeft_southBall, Diffeomorph.apply_symm_apply, chartInv_chartFun hb0]
    · refine Or.inr ⟨chartInv 0 (flipCoord (chartFun 1 b)),
        ne_centre_of_mem (by decide) (chartInv_mem_affine 0 _), ?_⟩
      rw [h.turnedRight_chartInv_zero, show flipCoord (flipCoord (chartFun 1 b)) = _ from
        flipFun_flipFun _, chartInv_chartFun hb1]

/-- The second map of the cylinder is a local diffeomorphism off the north pole over `c = 0`. -/
theorem isLocalDiffeomorphAt_turnedLeft
    (h : IsCentreGluing ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) southBall u₁ u₂)
    {m : Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hm : m ≠ northBall 0) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) (𝓡∂ 4) ∞ (turnedLeft u₁ u₂) m := by
  by_cases h0 : scale (base m) = 0
  · obtain ⟨η, rfl⟩ := exists_southBall_eq h0 hm
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorph_southBall _)
      (IsLocalDiffeomorphAt.comp _ _ (twistCoord.isLocalDiffeomorph _)
        (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_chartInv 0 _)
          (h.smooth₂ _ (ne_centre_of_mem (by decide) (chartInv_mem_affine 0 _)))))
      (Eventually.of_forall fun p => h.turnedLeft_southBall p)
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp _ _ (⟨fibrewiseDiffeo, h0, fun _ _ => rfl⟩ :
        IsLocalDiffeomorphAt _ _ ∞ (fibrewise fun c => c⁻¹) m)
        (h.smooth₁ _ (fibrewise_inv_ne h0))) ?_
    filter_upwards [fibrewiseDiffeo.open_source.mem_nhds h0] with y hy
    exact (if_neg hy).symm

/-- The second map of the plane is a local diffeomorphism off the centre of the chart `2`. -/
theorem isLocalDiffeomorphAt_turnedRight
    (h : IsCentreGluing ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) southBall u₁ u₂) {q : ProjectivePlane}
    (hq : q ≠ chartInv 2 0) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡∂ 4) ∞ (turnedRight u₁ u₂) q := by
  rcases mem_affine_zero_or_one hq with hq0 | hq1
  · rw [← chartInv_chartFun hq0]
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorph_chartInv 0 _)
      (IsLocalDiffeomorphAt.comp _ _ (flipCoord.isLocalDiffeomorph _)
        (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_chartInv 1 _)
          (h.smooth₂ _ (ne_centre_of_mem (by decide) (chartInv_mem_affine 1 _)))))
      (Eventually.of_forall fun p => h.turnedRight_chartInv_zero p)
  · obtain ⟨p, rfl⟩ := exists_twistCoord hq1
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (isLocalDiffeomorph_chartInv 1 (twistCoord p))
      (j' := fun x => u₁ (northBall (swapCoord (twistCoord.symm x)))) ?_ ?_
    · exact IsLocalDiffeomorphAt.comp _ _ (twistCoord.symm.isLocalDiffeomorph _)
        (IsLocalDiffeomorphAt.comp _ _ (swapCoord.toDiffeomorph.isLocalDiffeomorph _)
          (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_northBall _)
            (h.smooth₁ _ (northBall_ne_southBall_zero _))))
    · refine Eventually.of_forall fun x => ?_
      obtain ⟨x, rfl⟩ : ∃ y, twistCoord y = x :=
        ⟨twistCoord.symm x, twistCoord.apply_symm_apply x⟩
      rw [turnedRight_chartInv_one, Diffeomorph.symm_apply_apply]

/-- The second pair of maps is a gluing at the north pole. -/
theorem turned (h : IsCentreGluing ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) southBall u₁ u₂) :
    IsCentreGluing ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) northBall (turnedLeft u₁ u₂)
      (turnedRight u₁ u₂) where
  injOn₁ := h.injOn_turnedLeft
  injOn₂ := h.injOn_turnedRight
  glue _ hx := h.turned_glue hx
  eq_iff _ _ := h.turned_eq_iff
  cover := h.turned_cover
  smooth₁ _ := h.isLocalDiffeomorphAt_turnedLeft
  smooth₂ _ := h.isLocalDiffeomorphAt_turnedRight

section orientation

variable [IsManifold (𝓡∂ 4) 1 X] {o : Manifold.Orientation (𝓡∂ 4) X}
  {oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))}

/-- The second map of the cylinder preserves orientation. -/
theorem preservesAt_turnedLeft
    (h : IsCentreGluing ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) southBall u₁ u₂)
    (hs : (Manifold.Orientation.ofModel (𝓡 4) oE).Preserves
      ((Manifold.Orientation.icc 0 1).prod
        ((Manifold.sphereOrientation 2).prod Surface.circleOrientation)) southBall)
    (ho : ∀ m, m ≠ southBall 0 → ((Manifold.Orientation.icc 0 1).prod
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation)).PreservesAt o u₁ m)
    (m : Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) (hm : m ≠ northBall 0) :
    ((Manifold.Orientation.icc 0 1).prod
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation)).PreservesAt o
        (turnedLeft u₁ u₂) m := by
  set oM := (Manifold.Orientation.icc 0 1).prod
    ((Manifold.sphereOrientation 2).prod Surface.circleOrientation)
  have hF : ∀ m, scale (base m) ≠ 0 → IsLocalDiffeomorphAt ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1)))
      ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) ∞ (fibrewise fun c => c⁻¹) m :=
    fun m hm => ⟨fibrewiseDiffeo, hm, fun _ _ => rfl⟩
  have hsd : ∀ p, MDifferentiableAt (𝓡 4) ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) southBall p :=
    fun p => (isLocalDiffeomorph_southBall p).contMDiffAt.mdifferentiableAt (by simp)
  have hb : scale (base (southBall (toR4 (1, 0)))) ≠ 0 := by
    rw [scale_base_southBall, ContinuousLinearEquiv.symm_apply_apply]
    exact mt shrink_eq_zero_iff.1 one_ne_zero
  -- near `(1, 0)` the inverse dilation is the linear map `(w, η) ↦ (w, c η)` to first order
  have h₀ : oM.PreservesAt oM (fibrewise fun c => c⁻¹) (southBall (toR4 (1, 0))) := by
    let P : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun p =>
      toR4 ((toR4.symm p).1, (toR4.symm p).2 * shrink (toR4.symm p).1)
    let L : ℂ × ℂ →L[ℝ] ℂ × ℂ := (ContinuousLinearMap.id ℝ ℂ).prodMap
      (shrinkFactor 1 • ContinuousLinearMap.id ℝ ℂ)
    have hP : HasFDerivAt P ((toR4 : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
        (L.comp (toR4.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ))) (toR4 (1, 0)) := by
      have hσ : DifferentiableAt ℝ (fun z : ℂ × ℂ => shrink z.1) (1, 0) :=
        (contDiff_shrink.differentiable (by simp)).differentiableAt.comp _ differentiableAt_fst
      have hin : HasFDerivAt (fun z : ℂ × ℂ => (z.1, z.2 * shrink z.1)) L (1, 0) := by
        refine (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.mul hσ.hasFDerivAt)).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun v => Prod.ext rfl ?_
        simp [L, shrink, Complex.real_smul]
      exact toR4.hasFDerivAt.comp _ (HasFDerivAt.comp
        (g := fun z : ℂ × ℂ => (z.1, z.2 * shrink z.1))
        (toR4 (1, 0)) (by rwa [ContinuousLinearEquiv.symm_apply_apply]) toR4.symm.hasFDerivAt)
    have hdet : 0 < LinearMap.det (((toR4 : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
        (L.comp (toR4.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ))) :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
      refine lt_of_lt_of_eq ?_
        (LinearMap.det_conj (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) toR4.toLinearEquiv).symm
      rw [show (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) = (LinearMap.id : ℂ →ₗ[ℝ] ℂ).prodMap
          (shrinkFactor 1 • LinearMap.id) from rfl, LinearMap.det_prodMap, LinearMap.det_id,
        LinearMap.det_smul, LinearMap.det_id, one_mul, mul_one]
      exact pow_pos (shrinkFactor_pos _) _
    refine Manifold.Orientation.PreservesAt.of_comp_right (hs _) ?_
      ((hF _ hb).contMDiffAt.mdifferentiableAt (by simp)) (hsd _)
    refine (Manifold.Orientation.PreservesAt.comp (hs _)
      (preservesAt_ofModel_of_det_pos oE hP hdet) (hsd _)
      hP.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq ?_
    have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 4) | (toR4.symm p).1 ≠ 0} :=
      isOpen_ne_fun (continuous_fst.comp toR4.symm.continuous) continuous_const
    filter_upwards [hopen.mem_nhds (show (toR4.symm (toR4 (1, 0))).1 ≠ 0 by simp)] with p hp
    obtain ⟨⟨w, η⟩, rfl⟩ := toR4.surjective p
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hp
    simp only [Function.comp_apply, P, ContinuousLinearEquiv.symm_apply_apply]
    exact (fibrewise_inv_southBall hp η).symm
  have hne : ∀ m, scale (base m) ≠ 0 → oM.PreservesAt o (turnedLeft u₁ u₂) m := fun m hm => by
    have h1 : oM.PreservesAt oM (fibrewise fun c => c⁻¹) m :=
      h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_scale_ne
        hF hb hm
    have hne' : fibrewise (fun c => c⁻¹) m ≠ southBall 0 := fun e => hm (by
      rw [← base_fibrewise (fun c => c⁻¹), e, scale_base_southBall, map_zero, shrink_eq_zero_iff]
      rfl)
    refine (Manifold.Orientation.PreservesAt.comp (ho _ hne') h1
      ((h.smooth₁ _ hne').contMDiffAt.mdifferentiableAt (by simp))
      ((hF m hm).contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [fibrewiseDiffeo.open_source.mem_nhds hm] with y hy
    exact (if_neg hy).symm
  by_cases h0 : scale (base m) = 0
  · obtain ⟨η, rfl⟩ := exists_southBall_eq h0 hm
    have hld : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ (turnedLeft u₁ u₂ ∘ southBall) := fun p =>
      IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_southBall p)
        (h.turned.smooth₁ _ (southBall_ne_northBall_zero p))
    have hpos := Manifold.Orientation.preserves_of_connected hld (x₀ := toR4 (1, 0))
      (Manifold.Orientation.PreservesAt.comp (hne _ hb) (hs _)
        ((h.turned.smooth₁ _ (southBall_ne_northBall_zero _)).contMDiffAt.mdifferentiableAt
          (by simp)) (hsd _))
    exact Manifold.Orientation.PreservesAt.of_comp_right (hs _) (hpos _)
      ((h.turned.smooth₁ _ hm).contMDiffAt.mdifferentiableAt (by simp)) (hsd _)
  · exact hne m h0

/-- The second map of the plane preserves orientation. -/
theorem preservesAt_turnedRight
    (h : IsCentreGluing ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) southBall u₁ u₂)
    (hs : (Manifold.Orientation.ofModel (𝓡 4) oE).Preserves
      ((Manifold.Orientation.icc 0 1).prod
        ((Manifold.sphereOrientation 2).prod Surface.circleOrientation)) southBall)
    (ho : ∀ m, m ≠ southBall 0 → ((Manifold.Orientation.icc 0 1).prod
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation)).PreservesAt o u₁ m)
    {oS : Manifold.Orientation (𝓡 4) ProjectivePlane}
    (hS : (Manifold.Orientation.ofModel (𝓡 4) oE).Reverses oS (chartInv 2))
    (q : ProjectivePlane) (hq : q ≠ chartInv 2 0) : oS.PreservesAt o (turnedRight u₁ u₂) q := by
  have hn := preserves_northBall hs
  have ht := h.turned
  -- the point `[1 : 1 : 1]` of the neck
  set x₀ : EuclideanSpace ℝ (Fin 4) := toR4 (1, 1)
  set y₀ : EuclideanSpace ℝ (Fin 4) := EuclideanGeometry.inversion 0 1 x₀
  have hx₀ : x₀ ≠ 0 := fun e => by simpa [x₀] using congrArg toR4.symm e
  have hy₀ : y₀ ≠ 0 := fun e => hx₀ ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 e)
  have hc2 : ∀ y, MDifferentiableAt (𝓡 4) (𝓡 4) (chartInv 2) y := fun _ =>
    (contMDiff_chartInv 2).mdifferentiableAt (by simp)
  have hP : chartInv 2 y₀ ≠ chartInv 2 0 := fun e => hy₀
    ((chartFun_chartInv 2 _).symm.trans ((congrArg (chartFun 2) e).trans (chartFun_chartInv 2 _)))
  have hnb : northBall (EuclideanGeometry.inversion 0 1 y₀) ≠ northBall 0 := fun e =>
    hy₀ ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 (injective_northBall e))
  have h₀ : oS.PreservesAt o (turnedRight u₁ u₂) (chartInv 2 y₀) := by
    have hvd := (ht.smooth₁ _ hnb).contMDiffAt.mdifferentiableAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    have hnd := (isLocalDiffeomorph_northBall (EuclideanGeometry.inversion 0 1 y₀)).contMDiffAt
      |>.mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    have h1 : (Manifold.Orientation.ofModel (𝓡 4) oE).PreservesAt (-o)
        ((turnedLeft u₁ u₂ ∘ northBall) ∘ EuclideanGeometry.inversion 0 1) y₀ :=
      Manifold.Orientation.PreservesAt.comp_inversion hy₀
        (Manifold.Orientation.PreservesAt.comp (h.preservesAt_turnedLeft hs ho _ hnb) (hn _)
          hvd hnd) (hvd.comp _ hnd)
    have h2 : (Manifold.Orientation.ofModel (𝓡 4) oE).PreservesAt (-o)
        (turnedRight u₁ u₂ ∘ chartInv 2) y₀ := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hy₀] with y hy
      have hy' : EuclideanGeometry.inversion 0 1 y ≠ (0 : EuclideanSpace ℝ (Fin 4)) := fun e =>
        hy ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 e)
      simp only [Function.comp_apply]
      rw [h.turned_glue hy', EuclideanGeometry.inversion_inversion _ one_ne_zero]
    exact Manifold.Orientation.preservesAt_neg_neg_iff.1
      (Manifold.Orientation.PreservesAt.of_comp_right (hS y₀) h2
        ((ht.smooth₂ _ hP).contMDiffAt.mdifferentiableAt (by simp)) (hc2 _))
  have hmem : ∀ k : Fin 3, chartInv 2 y₀ ∈ affine k := fun k => by
    simp only [y₀, Manifold.inversion_eq_div_sq_smul, map_smul, chartInv, mk_mem_affine, vec_two]
    fin_cases k <;> simp [x₀, hx₀]
  have key : ∀ k : Fin 3, k ≠ 2 → ∀ q ∈ affine k, oS.PreservesAt o (turnedRight u₁ u₂) q :=
    fun k hk q hq => h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      (show IsPreconnected (affine k) by
        have e : range (chartInv k) = affine k := Subset.antisymm
          (range_subset_iff.2 (chartInv_mem_affine k))
          (fun p hp => ⟨_, chartInv_chartFun hp⟩)
        exact e ▸ isPreconnected_range (continuous_chartInv k))
      (fun p hp => ht.smooth₂ p (ne_centre_of_mem hk hp)) (hmem k) hq
  rcases mem_affine_zero_or_one hq with hq0 | hq1
  · exact key 0 (by decide) q hq0
  · exact key 1 (by decide) q hq1

end orientation

end Kirby.ProjectivePlane.IsCentreGluing
