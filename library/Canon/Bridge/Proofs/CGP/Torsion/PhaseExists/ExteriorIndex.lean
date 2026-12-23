/-
The index of the plane part of a field at a point of its zero locus.
-/
import Canon.Knot.Tube
import Canon.Lemmas.EulerStructure.Locus.PlaneTurn
import Canon.Lemmas.Knot.MeridianLinking
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.QuaternionFrame
import Canon.Other.Proofs.Lemmas.FiniteType.PositiveTriple

/-!
# The index of the plane part at the locus

Let two fields on the sphere be read by their coordinates `U`, `W` in the quaternion frame, `W`
being zero at a point of a knot with a tube, `U` nonzero there.  When the derivative of `W` is
positive on the planes transverse to the knot, in the orientation given by `U`, the ratio of the
part of `W` orthogonal to `U` to a vector of that plane winds once round small meridian circles.

## Main results

* `CGP.ExteriorCharge.det_mfderiv_stereoInv_pos`: the orientation of `stereoInv` in the frame.
* `CGP.ExteriorCharge.eventually_div_mem_slitPlane`: a zero with positive linearisation.
* `CGP.ExteriorCharge.eventually_ratio_mem_slitPlane`: the index at the locus.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter SmoothEulerStructure.Locus

noncomputable section

namespace CGP.ExteriorCharge

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A family of linear maps which is continuous at a point, applied to a function which vanishes
there, has there as derivative the map at the point applied to the derivative. -/
theorem hasFDerivAt_apply_of_eq_zero {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Q : X → Y →L[ℝ] Z} {f : X → Y} {f' : X →L[ℝ] Y} {x : X} (hQ : ContinuousAt Q x)
    (hf : HasFDerivAt f f' x) (h0 : f x = 0) :
    HasFDerivAt (fun y => Q y (f y)) ((Q x).comp f') x := by
  have h1 : HasFDerivAt (fun y => Q x (f y)) ((Q x).comp f') x :=
    (Q x).hasFDerivAt.comp x hf
  refine HasFDerivAt.of_isLittleO ?_
  have e : ∀ y, Q y (f y) - Q x (f x) - ((Q x).comp f') (y - x) =
      (Q y - Q x) (f y) + (Q x (f y) - Q x (f x) - ((Q x).comp f') (y - x)) := fun y => by
    simp only [sub_apply]
    abel
  simp only [e]
  refine Asymptotics.IsLittleO.add ?_ h1.isLittleO
  have hQ' : (fun y => ‖Q y - Q x‖) =o[𝓝 x] fun _ => (1 : ℝ) :=
    (Asymptotics.isLittleO_one_iff ℝ).2 (tendsto_iff_norm_sub_tendsto_zero.1 hQ)
  have hf' : (fun y => ‖f y‖) =O[𝓝 x] fun y => ‖y - x‖ := by
    refine (Asymptotics.IsBigO.norm_norm ?_)
    simpa [h0] using hf.isBigO_sub
  refine Asymptotics.IsLittleO.of_norm_right ((Asymptotics.IsBigO.of_bound 1
    (Eventually.of_forall fun y => ?_)).trans_isLittleO ((hQ'.mul_isBigO hf').congr_right
      fun y => one_mul _))
  rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (Q y - Q x).le_opNorm _

/-- A zero of a function on the plane with positive Jacobian: on small circles the quotient by
some multiple of the variable has positive real part. -/
theorem eventually_div_mem_slitPlane {F : ℂ → ℂ} {M : ℂ →L[ℝ] ℂ} (hF : HasFDerivAt F M 0)
    (h0 : F 0 = 0)
    (hdet : 0 < (M 1).re * (M Complex.I).im - (M 1).im * (M Complex.I).re) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z : ℂ, ‖z‖ = ε →
      F z / (c * z) ∈ Complex.slitPlane := by
  set c : ℂ := (M 1 - Complex.I * M Complex.I) / 2 with hc
  set d : ℂ := (M 1 + Complex.I * M Complex.I) / 2 with hd
  have hM : ∀ z : ℂ, M z = c * z + d * (starRingEnd ℂ) z := fun z => by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by
      simp [Complex.real_smul, Complex.re_add_im]]
    rw [map_add, map_smul, map_smul, hc, hd]
    apply Complex.ext <;> simp <;> ring
  have hdc : ‖d‖ < ‖c‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hc, hd]
    simp [Complex.normSq_apply]
    nlinarith
  have hc0 : c ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (norm_nonneg _) hdc)
  refine ⟨c, hc0, ?_⟩
  have hη : 0 < (‖c‖ - ‖d‖) / 2 := by linarith
  have hsmall := hF.isLittleO.def hη
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hsmall
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε z hz
  have hz0 : z ≠ 0 := by
    rw [← norm_pos_iff, hz]
    exact hε.1
  have hb := hball (show dist z 0 < r by simpa [hz] using hε.2)
  rw [sub_zero, h0, sub_zero, hM] at hb
  refine Or.inl ?_
  have e : F z / (c * z) = 1 + (F z - c * z) / (c * z) := by
    rw [sub_div, div_self (mul_ne_zero hc0 hz0), add_sub_cancel]
  rw [e, Complex.add_re, Complex.one_re]
  have hlt : ‖(F z - c * z) / (c * z)‖ < 1 := by
    rw [norm_div, norm_mul, div_lt_one (mul_pos (norm_pos_iff.2 hc0) (norm_pos_iff.2 hz0))]
    have h1 : ‖F z - c * z‖ ≤
        ‖F z - (c * z + d * (starRingEnd ℂ) z)‖ + ‖d * (starRingEnd ℂ) z‖ :=
      le_of_eq_of_le (congrArg norm (by ring)) (norm_add_le _ _)
    rw [norm_mul, Complex.norm_conj] at h1
    have := norm_pos_iff.2 hz0
    nlinarith
  have := (abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm _) hlt)).1
  linarith

/-- The linear map `w ↦ ratio u e (planePart u w)`. -/
private def planeRatio (u e : E3) : E3 →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    ((innerSL ℝ ((‖e‖ ^ 2)⁻¹ • (e - (⟪e, u⟫ / ‖u‖ ^ 2) • u))).prod
      (innerSL ℝ ((‖u‖ * ‖e‖ ^ 2)⁻¹ • cross u e)))

private theorem planeRatio_apply (u e w : E3) :
    planeRatio u e w = ratio u e (planePart u w) := by
  have h : ⟪cross u e, u⟫ = 0 := by rw [real_inner_comm]; exact inner_cross_left u e
  apply Complex.ext <;>
    simp [planeRatio, ratio, planePart, inner_sub_right, inner_smul_right, h] <;> ring

private theorem det_planeRatio {u e : E3} (hu : u ≠ 0) (he : e ≠ 0) (h : ⟪u, e⟫ = 0) (a b : E3) :
    (planeRatio u e a).re * (planeRatio u e b).im -
        (planeRatio u e a).im * (planeRatio u e b).re =
      Canon.tripleProduct u a b / (‖u‖ * ‖e‖ ^ 2) := by
  have h' : ⟪e, u⟫ = 0 := by rw [real_inner_comm]; exact h
  have := norm_ne_zero_iff.2 hu
  have := norm_ne_zero_iff.2 he
  simp [planeRatio, h']
  field_simp
  simp [PiLp.inner_apply, Fin.sum_univ_three] at h
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, cross, cross_apply, PiLp.inner_apply,
    Canon.tripleProduct, Matrix.det_fin_three]
  linear_combination ((a 0 * b 2 * e 1) - (a 0 * b 1 * e 2) + (a 1 * b 0 * e 2) -
    (a 1 * b 2 * e 0) - (a 2 * b 0 * e 1) + (a 2 * b 1 * e 0)) * h

private theorem continuousAt_planeRatio {u e : ℂ → E3} (hu : ContinuousAt u 0)
    (he : ContinuousAt e 0) (hne : u 0 ≠ 0) (he0 : e 0 ≠ 0) :
    ContinuousAt (fun z => planeRatio (u z) (e z)) 0 := by
  have hn1 : ‖u 0‖ ≠ 0 := norm_ne_zero_iff.2 hne
  have hn2 : ‖e 0‖ ≠ 0 := norm_ne_zero_iff.2 he0
  refine continuousAt_clm_apply.2 fun w => ?_
  show ContinuousAt (fun z => Complex.equivRealProdCLM.symm
    (⟪(‖e z‖ ^ 2)⁻¹ • (e z - (⟪e z, u z⟫ / ‖u z‖ ^ 2) • u z), w⟫,
      ⟪(‖u z‖ * ‖e z‖ ^ 2)⁻¹ • cross (u z) (e z), w⟫)) 0
  refine Complex.equivRealProdCLM.symm.continuous.continuousAt.comp' (ContinuousAt.prodMk ?_ ?_)
  · exact (((he.norm.pow 2).inv₀ (pow_ne_zero 2 hn2)).smul
      (he.sub (((he.inner hu).div (hu.norm.pow 2) (pow_ne_zero 2 hn1)).smul hu))).inner
        continuousAt_const
  · exact (((hu.norm.mul (he.norm.pow 2)).inv₀ (mul_ne_zero hn1 (pow_ne_zero 2 hn2))).smul
      (continuous_cross.continuousAt.comp' (hu.prodMk he))).inner continuousAt_const

/-- The triple product of the images under a linear map. -/
theorem tripleProduct_map (L : E3 →L[ℝ] E3) (a b c : E3) :
    Canon.tripleProduct (L a) (L b) (L c) =
      LinearMap.det (L : E3 →ₗ[ℝ] E3) * Canon.tripleProduct a b c := by
  rw [← Canon.basisFun_det_eq_tripleProduct, ← Canon.basisFun_det_eq_tripleProduct,
    show (![L a, L b, L c] : Fin 3 → E3) = (L : E3 →ₗ[ℝ] E3) ∘ ![a, b, c] from
      funext fun i => by fin_cases i <;> rfl, Module.Basis.det_comp]

/-- The differential of the inverse stereographic projection, read in the quaternion frame. -/
def stereoFrame (y : E3) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    ((Manifold.quatFrame (Knot.stereoInv y)).symm.toLinearMap ∘ₗ
      (mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv y).toLinearMap)

/-- The inverse stereographic projection is positive in the quaternion frame. -/
theorem det_mfderiv_stereoInv_pos (y : E3) :
    0 < LinearMap.det (stereoFrame y : E3 →ₗ[ℝ] E3) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  obtain ⟨A, hA, hAo⟩ := (Manifold.Orientation.preserves_iff _ _ Knot.stereoInv).1
    Knot.preserves_stereoInv y
  let A' : E3 ≃ₗ[ℝ] E3 := A.trans (Manifold.quatFrame (Knot.stereoInv y)).symm
  have hA' : (stereoFrame y : E3 →ₗ[ℝ] E3) = A' := LinearMap.ext fun a =>
    (congrArg (Manifold.quatFrame (Knot.stereoInv y)).symm (hA a).symm : _)
  rw [hA']
  let x₀o : _root_.Orientation ℝ E3 (Fin (Module.finrank ℝ E3)) :=
    (Manifold.Orientation.euclidean 3).toFun y
  refine (Orientation.map_eq_iff_det_pos x₀o A' (Fintype.card_fin _)).1 ?_
  refine (Manifold.Orientation.map_trans_apply A
    (Manifold.quatFrame (Knot.stereoInv y)).symm _).trans ?_
  rw [hAo, ← Manifold.quatFrame_orientation, ← Orientation.map_symm]
  exact Equiv.symm_apply_apply _ _

/-- **The index at the locus.**  At a point of the zero locus of a field the ratio of its part
orthogonal to a second field to a vector of that plane winds once round small meridian circles of
a positive tube, when the field is positive across the locus. -/
theorem eventually_ratio_mem_slitPlane {C : Knot.Link (𝓡 3) E3 1} (D : Knot.Tube C)
    (hD : 0 < D.coreFrameDet 0)
    {U W : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → E3} {v : E3} {W₃ : E3 → E3}
    (hv : mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (C 0 0) v =
      Manifold.quatFrame (Knot.stereoInv (C 0 0)) (U (Knot.stereoInv (C 0 0))))
    (hU : ContinuousAt U (Knot.stereoInv (C 0 0)))
    (hU0 : U (Knot.stereoInv (C 0 0)) ≠ 0)
    (hW : ∀ᶠ y in 𝓝 (C 0 0), mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv y (W₃ y) =
      Manifold.quatFrame (Knot.stereoInv y) (W (Knot.stereoInv y)))
    (hW₀ : W₃ (C 0 0) = 0) (hWd : DifferentiableAt ℝ W₃ (C 0 0))
    (hpos : ∀ a b, 0 < Canon.tripleProduct (deriv (C 0) 0) a b →
      0 < Canon.tripleProduct v (fderiv ℝ W₃ (C 0 0) a) (fderiv ℝ W₃ (C 0 0) b))
    {e : ℂ → E3} (he : ContinuousAt e 0) (he0 : e 0 ≠ 0)
    (heU : inner ℝ (U (Knot.stereoInv (C 0 0))) (e 0) = (0 : ℝ)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z : ℂ, ‖z‖ = ε →
      ratio (U (Knot.stereoInv (D 0 (0, z)))) (e z)
        (planePart (U (Knot.stereoInv (D 0 (0, z))))
          (W (Knot.stereoInv (D 0 (0, z))))) / (c * z) ∈ Complex.slitPlane := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  set G : E3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := Knot.stereoInv
  have hGs : ContMDiff (𝓡 3) (𝓡 3) ∞ G := Knot.contMDiff_stereoInv
  -- the differential in the quaternion frame
  let Q : E3 → E3 →L[ℝ] E3 := stereoFrame
  have hQ : ∀ y a, Q y a = (Manifold.quatFrame (G y)).symm (mfderiv (𝓡 3) (𝓡 3) G y a) :=
    fun _ _ => rfl
  let Ψ : E3 → EuclideanSpace ℝ (Fin 4) := fun y => (G y : EuclideanSpace ℝ (Fin 4))
  have hΨ : ContDiff ℝ ∞ Ψ :=
    contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (n := 3)).comp hGs)
  have hQc : Continuous Q := by
    refine continuous_clm_apply.2 fun a => ?_
    have e : (fun y => Q y a) = fun y => WithLp.toLp 2 fun i => ⟪fderiv ℝ Ψ y a,
        Manifold.quatMul (Ψ y) (EuclideanSpace.single i 1)⟫ := by
      funext y
      ext i
      rw [hQ, Manifold.quatFrame_symm_apply]
      refine congrArg (fun X => ⟪X, _⟫) ?_
      rw [← mfderiv_eq_fderiv]
      exact (congrArg (fun L => L a) (mfderiv_comp y
        ((contMDiff_coe_sphere (m := ∞) (n := 3)).mdifferentiableAt (by simp))
        (hGs.mdifferentiableAt (by simp)))).symm
    rw [e]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      ((hΨ.continuous_fderiv (by simp)).clm_apply continuous_const).inner
        (Manifold.continuous_quatMul.comp (hΨ.continuous.prodMk continuous_const)))
  have hQpos : 0 < LinearMap.det (Q (C 0 0) : E3 →ₗ[ℝ] E3) := det_mfderiv_stereoInv_pos _
  -- the two fields on the disc
  have hDd : ContDiff ℝ ∞ (D 0) := D.contDiff_apply 0
  have hD0 : D 0 ((0 : ℝ), (0 : ℂ)) = C 0 0 := D.core 0 0
  set y : ℂ → E3 := fun z => D 0 (0, z)
  have hy0 : y 0 = C 0 0 := hD0
  have hyd : HasFDerivAt y ((fderiv ℝ (D 0) (0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) 0 := by
    have h1 : HasFDerivAt (D 0) (fderiv ℝ (D 0) (0, 0)) (ContinuousLinearMap.inr ℝ ℝ ℂ 0) := by
      simpa using (hDd.differentiable (by simp) (0, 0)).hasFDerivAt
    exact h1.comp (0 : ℂ) (ContinuousLinearMap.inr ℝ ℝ ℂ).hasFDerivAt
  have hyc : ContinuousAt y 0 := hyd.continuousAt
  have hw : HasFDerivAt (fun z => W (G (y z))) (((Q (C 0 0)).comp (fderiv ℝ W₃ (C 0 0))).comp
      ((fderiv ℝ (D 0) (0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))) 0 := by
    have h1 := hasFDerivAt_apply_of_eq_zero hQc.continuousAt hWd.hasFDerivAt hW₀
    have h2 : HasFDerivAt (fun x => W (G x)) ((Q (C 0 0)).comp (fderiv ℝ W₃ (C 0 0))) (C 0 0) :=
      h1.congr_of_eventuallyEq (hW.mono fun x hx => by
        show W (G x) = Q x (W₃ x)
        rw [hQ]
        exact ((LinearEquiv.symm_apply_eq _).2 hx).symm)
    exact HasFDerivAt.comp (0 : ℂ) (show HasFDerivAt (fun x => W (G x))
      ((Q (C 0 0)).comp (fderiv ℝ W₃ (C 0 0))) (y 0) by rw [hy0]; exact h2) hyd
  have hw0 : W (G (y 0)) = 0 := by
    rw [hy0]
    exact (LinearEquiv.map_eq_zero_iff _).1 ((hW.self_of_nhds.symm.trans
      (congrArg _ hW₀)).trans (map_zero _))
  set u : ℂ → E3 := fun z => U (G (y z))
  have hu : ContinuousAt u 0 :=
    ContinuousAt.comp_of_eq hU (hGs.continuous.continuousAt.comp hyc) (congrArg G hy0)
  have hu0 : u 0 = U (G (C 0 0)) := congrArg (fun x => U (G x)) hy0
  have hne : u 0 ≠ 0 := hu0 ▸ hU0
  have hperp : ⟪u 0, e 0⟫ = 0 := hu0 ▸ heU
  have hP : ContinuousAt (fun z => planeRatio (u z) (e z)) 0 :=
    continuousAt_planeRatio hu he hne he0
  have hF := hasFDerivAt_apply_of_eq_zero hP hw hw0
  have hcore : deriv (C 0) 0 = fderiv ℝ (D 0) (0, 0) (1, 0) := by
    have h1 : HasDerivAt (fun t : ℝ => D 0 (t, 0)) (fderiv ℝ (D 0) (0, 0) (1, 0)) 0 :=
      (hDd.differentiable (by simp) (0, 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ)))
    rw [show (fun t : ℝ => D 0 (t, 0)) = C 0 from funext fun t => D.core 0 t] at h1
    exact h1.deriv
  obtain ⟨c, hc, hev⟩ := eventually_div_mem_slitPlane hF (by simp only [hw0, map_zero]) (by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    have hUQ : u 0 = Q (C 0 0) v := by
      rw [hu0, hQ]
      exact ((congrArg _ hv).trans (LinearEquiv.symm_apply_apply _ _)).symm
    rw [det_planeRatio hne he0 hperp, hUQ, tripleProduct_map]
    refine div_pos (mul_pos hQpos (hpos _ _ ?_)) (mul_pos (hUQ ▸ norm_pos_iff.2 hne)
      (pow_pos (norm_pos_iff.2 he0) 2))
    rw [hcore]
    refine lt_of_lt_of_eq hD ?_
    simp [Knot.Tube.coreFrameDet, GaussLinking.det3, Knot.coords3_apply, Canon.tripleProduct,
      Matrix.det_fin_three]
    ring)
  exact ⟨c, hc, hev.mono fun ε hε z hz => by
    rw [← planeRatio_apply]
    exact hε z hz⟩

end CGP.ExteriorCharge
