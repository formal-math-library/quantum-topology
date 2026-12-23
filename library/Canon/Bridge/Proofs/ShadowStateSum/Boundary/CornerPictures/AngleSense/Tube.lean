/-
The sense of the angle round a tube beside a picture that preserves orientation.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.OrientationSign
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.UsedPicture
import Canon.Bridge.Proofs.Manifold.LocalDegree
import Canon.Lemmas.Topology.OrientationPreserving
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.Waypoint
import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation

/-!
# The sense of the angle round a tube

Let a picture of a part of an oriented three-manifold preserve orientation and map a wall of the
part to the rim of a tube, the place along the arc depending on one coordinate of the wall and the
angle, up to a shift depending on that one, on the other.  The picture continues across the wall
into the tube, so in positive coordinates, of which the second points out of the part, the place
falls exactly when the angle rises.

## Main results

* `Canon.CraneYetter.preservingAt_tubeCoord`: place, radius and angle are positive coordinates;
* `Canon.CraneYetter.strictAntiOn_iff_strictMonoOn_of_tube`: the sense of the angle.
-/

open Set Metric Filter Topology Function Module
open scoped Manifold

noncomputable section

namespace Canon.CraneYetter

open SphereThree

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The point of the tube of an arc with the place and the two coordinates in the cross section. -/
def tubeSpace (B : BlockArcs) (j : Fin 10) (v : R3) : R3 :=
  ribbonTube (B.arc j) (v 0, ⟨v 1, v 2⟩)

/-- Place, radius less one and angle to place and point of the cross section. -/
def tubePolar (u : R3) : R3 :=
  !₂[u 0, (1 + u 1) * Real.cos (u 2), (1 + u 1) * Real.sin (u 2)]

/-- A map with positive Jacobian preserves the standard orientation. -/
theorem preservingAt_of_det_pos {f : R3 → R3} {U : Set R3} (hU : IsOpen U) {x : R3} (hx : x ∈ U)
    (hf : ContinuousOn f U) (hi : InjOn f U) {D : R3 →L[ℝ] R3} (hD : HasFDerivAt f D x)
    (h : 0 < Matrix.det (Matrix.of fun i k : Fin 3 => D (EuclideanSpace.single k 1) i)) :
    IsTopologicallyOrientationPreservingAt (standardOrientation 3) (standardOrientation 3) f x := by
  refine isTopologicallyOrientationPreservingAt_of_preservesOrientation hU hx hf hi
    hD.differentiableAt.mdifferentiableAt ?_
  rw [show differential (𝓡 3) (𝓡 3) f x = D from hD.hasMFDerivAt.mfderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  have e : LinearMap.det D.toLinearMap =
      Matrix.det (Matrix.of fun i k : Fin 3 => D (EuclideanSpace.single k 1) i) := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    congr 1
  exact e ▸ h

/-- Polar coordinates of positive radius with angles less than two apart are unique. -/
theorem eq_of_tubePolar_eq {v w : R3} (hv : -1 < v 1) (hw : -1 < w 1) (hlo : -2 < v 2 - w 2)
    (hhi : v 2 - w 2 < 2) (e : tubePolar v = tubePolar w) : v = w := by
  have e0 := congrArg (fun x : R3 => x 0) e
  have e1 := congrArg (fun x : R3 => x 1) e
  have e2 := congrArg (fun x : R3 => x 2) e
  simp [tubePolar] at e0 e1 e2
  have hpv : 0 < 1 + v 1 := by linarith
  have hpw : 0 < 1 + w 1 := by linarith
  have hsq : (1 + v 1) ^ 2 = (1 + w 1) ^ 2 := by
    linear_combination ((1 + v 1) * Real.cos (v 2) + (1 + w 1) * Real.cos (w 2)) * e1 +
      ((1 + v 1) * Real.sin (v 2) + (1 + w 1) * Real.sin (w 2)) * e2 -
      (1 + v 1) ^ 2 * Real.sin_sq_add_cos_sq (v 2) + (1 + w 1) ^ 2 * Real.sin_sq_add_cos_sq (w 2)
  have h1 : v 1 = w 1 := by
    have := (sq_eq_sq₀ hpv.le hpw.le).1 hsq
    linarith
  rw [h1] at e1 e2
  have hc2 := mul_left_cancel₀ hpw.ne' e1
  have hs2 := mul_left_cancel₀ hpw.ne' e2
  have hang : Real.sin (v 2 - w 2) = 0 := by rw [Real.sin_sub, hs2, hc2]; ring
  have h2 : v 2 = w 2 := by
    rw [← sub_eq_zero]
    exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.two_le_pi])
      (by linarith [Real.two_le_pi])).1 hang
  ext i
  fin_cases i <;> assumption

/-- Polar coordinates are continuous. -/
theorem continuous_tubePolar : Continuous tubePolar := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The polar coordinates of a tube are positive. -/
theorem preservingAt_tubePolar {u : R3} (hu : u 1 ∈ Ioo (-1 : ℝ) 1) :
    IsTopologicallyOrientationPreservingAt (standardOrientation 3) (standardOrientation 3)
      tubePolar u := by
  set U : Set R3 := {v | v 1 ∈ Ioo (-1 : ℝ) 1 ∧ v 2 ∈ Ioo (u 2 - 1) (u 2 + 1)}
  have hU : IsOpen U := (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
    ).inter (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hc := continuous_tubePolar
  have hd : ∀ i, HasFDerivAt (fun v : R3 => v i) (EuclideanSpace.proj (𝕜 := ℝ) i : R3 →L[ℝ] ℝ) u :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i : R3 →L[ℝ] ℝ).hasFDerivAt
  set P₀ : R3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  set P₁ : R3 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
  set P₂ : R3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hdd : ∀ i : Fin 3, HasFDerivAt (fun v => tubePolar v i)
      (![P₀, (1 + u 1) • (-Real.sin (u 2)) • P₂ + Real.cos (u 2) • P₁,
        (1 + u 1) • Real.cos (u 2) • P₂ + Real.sin (u 2) • P₁] i) u := by
    intro i
    fin_cases i
    · exact (hd 0).congr_of_eventuallyEq (Eventually.of_forall fun v => by simp [tubePolar])
    · exact (((hd 1).const_add 1).mul (hd 2).cos).congr_of_eventuallyEq
        (Eventually.of_forall fun v => by simp [tubePolar])
    · exact (((hd 1).const_add 1).mul (hd 2).sin).congr_of_eventuallyEq
        (Eventually.of_forall fun v => by simp [tubePolar])
  set D : R3 →L[ℝ] R3 :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm : (Fin 3 → ℝ) →L[ℝ] R3).comp
      (ContinuousLinearMap.pi ![P₀, (1 + u 1) • (-Real.sin (u 2)) • P₂ + Real.cos (u 2) • P₁,
        (1 + u 1) • Real.cos (u 2) • P₂ + Real.sin (u 2) • P₁])
  have hD : HasFDerivAt tubePolar D u := by
    have h := (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm :
      (Fin 3 → ℝ) →L[ℝ] R3).hasFDerivAt).comp u (hasFDerivAt_pi.2 hdd)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun v => by
      ext i
      simp [tubePolar])
  refine preservingAt_of_det_pos hU ⟨hu, by constructor <;> linarith⟩ hc.continuousOn
    (fun v hv w hw e => eq_of_tubePolar_eq hv.1.1 hw.1.1 (by linarith [hv.2.1, hw.2.2])
      (by linarith [hv.2.2, hw.2.1]) e) hD ?_
  have hpos : 0 < 1 + u 1 := by linarith [hu.1]
  have key : Matrix.det (Matrix.of fun i k : Fin 3 => D (EuclideanSpace.single k 1) i) =
      1 + u 1 := by
    simp [Matrix.det_fin_three, D, P₀, P₁, P₂]
    linear_combination (1 + u 1) * Real.sin_sq_add_cos_sq (u 2)
  rw [key]
  exact hpos

/-- A tube is injective on the cylinder of radius three halves. -/
theorem injOn_tubeSpace (B : BlockArcs) (j : Fin 10) :
    InjOn (tubeSpace B j) {v | ‖(⟨v 1, v 2⟩ : ℂ)‖ < 3 / 2} := fun v hv w hw e => by
  obtain ⟨-, h⟩ := B.ribbonTube_inj j j _ _ hv.le hw.le e
  obtain ⟨h0, h12⟩ := Prod.ext_iff.1 h
  have h1 := congrArg Complex.re h12
  have h2 := congrArg Complex.im h12
  ext i
  fin_cases i <;> assumption

/-- A tube is smooth in its coordinates. -/
theorem continuous_tubeSpace (B : BlockArcs) (j : Fin 10) : Continuous (tubeSpace B j) :=
  (contDiff_ribbonTube B j).continuous.comp
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).prodMk
      (Complex.equivRealProdCLM.symm.continuous.comp
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).prodMk
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)))

/-- Along the arc, left of its shadow and towards the eye is a positive frame. -/
theorem preservingAt_tubeSpace (B : BlockArcs) (j : Fin 10) {v : R3}
    (hv : ‖(⟨v 1, v 2⟩ : ℂ)‖ < 3 / 2) :
    IsTopologicallyOrientationPreservingAt (standardOrientation 3) (standardOrientation 3)
      (tubeSpace B j) v := by
  set U : Set R3 := {w | ‖(⟨w 1, w 2⟩ : ℂ)‖ < 3 / 2}
  let ι : R3 →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    ((EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3)))
  have hι : ∀ w, ι w = ⟨w 1, w 2⟩ := fun w => rfl
  have hUe : U = ι ⁻¹' ball 0 (3 / 2) := by ext w; simp [U, hι]
  have hU : IsOpen U := hUe ▸ isOpen_ball.preimage ι.continuous
  have hUc : IsPreconnected U :=
    hUe ▸ ((convex_ball (0 : ℂ) _).linear_preimage ι.toLinearMap).isPreconnected
  set o : R3 := !₂[(1 / 2 : ℝ), 0, 0]
  have ho : o ∈ U := by
    simp [U, o, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  have hoz : ((o 0, (⟨o 1, o 2⟩ : ℂ)) : ℝ × ℂ) = (1 / 2, 0) := by
    simp [o, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  refine (preservingAt_of_det_pos hU ho (continuous_tubeSpace B j).continuousOn
    (injOn_tubeSpace B j) (D := (fderiv ℝ (ribbonTube (B.arc j)) (1 / 2, 0)).comp
      ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).prod ι)) ?_ ?_).of_isPreconnected hU hUc
        (continuous_tubeSpace B j).continuousOn (injOn_tubeSpace B j) ho hv
  · have hT := (((contDiff_ribbonTube B j).differentiable (by simp)) (1 / 2, 0)).hasFDerivAt
    rw [← hoz] at hT ⊢
    exact hT.comp o ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).prod ι).hasFDerivAt
  · have hT := (((contDiff_ribbonTube B j).differentiable (by simp)) (1 / 2, 0)).hasFDerivAt
    set T := fderiv ℝ (ribbonTube (B.arc j)) (1 / 2, 0)
    have harc : HasDerivAt (B.arc j) (deriv (B.arc j) (1 / 2)) (1 / 2) :=
      ((B.contDiff_arc j).differentiable (by simp) _).hasDerivAt
    have hT0 : T (1, 0) = deriv (B.arc j) (1 / 2) := by
      have h := hT.comp_hasDerivAt (1 / 2 : ℝ)
        ((hasDerivAt_id (1 / 2 : ℝ)).prodMk (hasDerivAt_const (1 / 2 : ℝ) (0 : ℂ)))
      exact h.unique (harc.congr_of_eventuallyEq
        (Eventually.of_forall fun s => by simp [ribbonTube]))
    have hT1 : T (0, 1) = tubeRadius • shadowNormal (deriv (B.arc j) (1 / 2)) := by
      have h := hT.comp_hasDerivAt_of_eq (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp)
        (by simp)
      simp only [Complex.ofReal_one, id] at h
      refine h.unique ?_
      have := (((hasDerivAt_id (0 : ℝ)).smul_const (tubeRadius • shadowNormal
        (deriv (B.arc j) (1 / 2)))).const_add (B.arc j (1 / 2)))
      rw [one_smul] at this
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun t => by
        simp [ribbonTube, smul_smul, mul_comm])
    have hT2 : T (0, Complex.I) = tubeRadius • (!₂[0, 0, 1] : R3) := by
      have h := hT.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).prodMk
        ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I)) (by simp)
      simp only [Complex.ofReal_one, one_mul, id] at h
      refine h.unique ?_
      have := (((hasDerivAt_id (0 : ℝ)).smul_const (tubeRadius • (!₂[0, 0, 1] : R3))).const_add
        (B.arc j (1 / 2)))
      rw [one_smul] at this
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun t => by
        simp [ribbonTube, smul_smul, mul_comm])
    have e0 : ι (EuclideanSpace.single (0 : Fin 3) 1) = 0 := by
      rw [hι]; apply Complex.ext <;> simp
    have e1 : ι (EuclideanSpace.single (1 : Fin 3) 1) = 1 := by
      rw [hι]; apply Complex.ext <;> simp
    have e2 : ι (EuclideanSpace.single (2 : Fin 3) 1) = Complex.I := by
      rw [hι]; apply Complex.ext <;> simp
    set d := deriv (B.arc j) (1 / 2)
    have hd : 0 < d 0 ^ 2 + d 1 ^ 2 := by
      rcases B.shadow_regular j (1 / 2) with e | e <;> positivity
    have hs := Real.sqrt_pos.2 hd
    have key : Matrix.det (Matrix.of fun i k : Fin 3 =>
        (T.comp ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).prod ι))
          (EuclideanSpace.single k 1) i) =
        tubeRadius ^ 2 * (√(d 0 ^ 2 + d 1 ^ 2))⁻¹ * (d 0 ^ 2 + d 1 ^ 2) := by
      simp [Matrix.det_fin_three, e0, e1, e2, hT0, hT1, hT2, shadowNormal]
      ring
    rw [key]
    have : 0 < tubeRadius := by norm_num [tubeRadius]
    positivity

/-- **Place, radius and angle are positive coordinates of the sphere.** -/
theorem preservingAt_tubeCoord (B : BlockArcs) (j : Fin 10) {u : R3}
    (hu : u 1 ∈ Ioo (-1 : ℝ) (1 / 2)) :
    IsTopologicallyOrientationPreservingAt (standardOrientation 3) (ManifoldOrientation.sphere 3)
      (fun u => toSphereThree (tubeSpace B j (tubePolar u))) u := by
  have hs : IsTopologicallyOrientationPreserving (standardOrientation 3)
      (ManifoldOrientation.sphere 3) toSphereThree :=
    isTopologicallyOrientationPreserving_of_mdifferentiable
      (contMDiff_toSphereThree.mdifferentiable (by simp)) preservesOrientationAt_toSphereThree
  set U : Set R3 := {v | v 1 ∈ Ioo (-1 : ℝ) (1 / 2) ∧ v 2 ∈ Ioo (u 2 - 1) (u 2 + 1)}
  have hU : IsOpen U := (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
    ).inter (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have huU : u ∈ U := ⟨hu, by constructor <;> linarith⟩
  have hp := continuous_tubePolar
  have hnorm : ∀ v : R3, v 1 ∈ Ioo (-1 : ℝ) (1 / 2) →
      ‖(⟨tubePolar v 1, tubePolar v 2⟩ : ℂ)‖ < 3 / 2 := fun v hv => by
    have e : (⟨tubePolar v 1, tubePolar v 2⟩ : ℂ) = (1 + v 1 : ℝ) *
        Complex.exp ((v 2 : ℂ) * Complex.I) := by
      apply Complex.ext <;>
        simp [tubePolar, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [hv.1])]
    linarith [hv.2]
  have hinj : InjOn tubePolar U := fun v hv w hw e => eq_of_tubePolar_eq hv.1.1 hw.1.1
    (by linarith [hv.2.1, hw.2.2]) (by linarith [hv.2.2, hw.2.1]) e
  set V : Set R3 := {v | ‖(⟨v 1, v 2⟩ : ℂ)‖ < 3 / 2}
  have hV : IsOpen V := isOpen_lt (Continuous.norm (Complex.equivRealProdCLM.symm.continuous.comp
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))) continuous_const
  have h1 := (isTopologicallyOrientationPreservingAt_comp_iff hU huU hp.continuousOn hinj hV
    (hnorm u hu) (continuous_tubeSpace B j).continuousOn (injOn_tubeSpace B j)
    (preservingAt_tubePolar ⟨hu.1, by linarith [hu.2]⟩)).2
      (preservingAt_tubeSpace B j (hnorm u hu))
  exact (isTopologicallyOrientationPreservingAt_comp_iff hU huU
    ((continuous_tubeSpace B j).comp hp).continuousOn
    ((injOn_tubeSpace B j).comp hinj fun v hv => hnorm v hv.1) isOpen_univ (mem_univ _)
    hs.1.continuousOn toSphereThree_injective.injOn h1).2 (hs.at _)

end Canon.CraneYetter
