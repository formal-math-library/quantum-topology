/-
The normal operator of the cylinder over a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Cylinder
import Canon.Lemmas.EmbeddedContact.Index.FramedFlow
import Canon.Lemmas.FloerApplications.Taubes.Frames.NormalCoefficient
import Canon.Lemmas.FloerApplications.Taubes.Frames.Quotient
import Canon.Lemmas.FloerApplications.Taubes.Frames.TangentFields
import Canon.Lemmas.FloerApplications.Taubes.ScalarFraming
import Canon.Lemmas.FloerApplications.Taubes.TwistCylinderPoint
import Canon.Lemmas.FloerApplications.Taubes.Frames.AdaptedTube
import Canon.Lemmas.FloerApplications.Taubes.Frames.Naturality

/-!
# The normal operator of the cylinder over a closed orbit

Let `ψ` be a section of the contact planes of area one along a closed orbit.  Normal sections of the
cylinder over the orbit are functions times `ψ`, and in the coordinate `s + i t` of the cylinder the
normal operator on functions is `∂ₛ + i ∂ₜ + A t` for the loop `A` of the orbit.

## Main results

* `EmbeddedContact.normalOperator_orbitCylinder`: the operator.
-/

open Complex Filter Manifold3 Set Topology FarFloer.Taubes
open Canon.Models.RiemannSphereOnePoint
open EmbeddedContact.StandardTube (hasMFDerivAt_of_coe)
open FarFloer.Taubes.TwistCylinder (expPoint expPoint_log)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {γ : ℝ → M} {T : ℝ}
  {Ψ : ℝ × ℂ → M} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

attribute [local instance] sphereChartedSpace

/-- The operator on functions in the coordinate of the cylinder. -/
theorem cylinderOperator_comp_expPoint (A : ℝ → ℂ →L[ℝ] ℂ) {f : ℂ → ℂ} {w : ℂ} (h₀ : w ≠ 0)
    (hf : DifferentiableAt ℝ f w) : cylinderOperator (fun _ => A) (fun s t => f (expPoint s t))
      (Real.log ‖w‖ / (2 * Real.pi)) (w.arg / (2 * Real.pi)) =
        fderiv ℝ f w (2 * Real.pi * w) + I * fderiv ℝ f w (I * (2 * Real.pi * w)) +
          A (w.arg / (2 * Real.pi)) (f w) := by
  set s := Real.log ‖w‖ / (2 * Real.pi)
  set t := w.arg / (2 * Real.pi)
  have hw : expPoint s t = w := expPoint_log h₀
  have h1 : HasFDerivAt f (fderiv ℝ f w) (expPoint s t) := hw.symm ▸ hf.hasFDerivAt
  have h2 := h1.comp_hasDerivAt s
    ((((hasDerivAt_id s).ofReal_comp.add_const (t * I)).const_mul ((2 * Real.pi : ℝ) : ℂ)).cexp)
  have h3 := h1.comp_hasDerivAt t
    (((((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (s : ℂ)).const_mul
      ((2 * Real.pi : ℝ) : ℂ)).cexp)
  have h4 : deriv (fun s => f (expPoint s t)) s = _ := h2.deriv
  have h5 : deriv (fun t => f (expPoint s t)) t = _ := h3.deriv
  have h6 : exp (2 * Real.pi * (s + t * I)) = w := by
    rw [← hw, expPoint]
    push_cast
    rfl
  rw [cylinderOperator, h4, h5, hw]
  simp only [id, ofReal_one, mul_one, one_mul, h6, ofReal_mul, ofReal_ofNat]
  have h7 : w * (2 * Real.pi) = 2 * Real.pi * w := mul_comm _ _
  have h8 : w * (2 * Real.pi * I) = I * (2 * Real.pi * w) := by ring
  rw [h7, h8]

section Frame

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
  (hψα : ∀ x, α x (fun _ => ψ x) = 0)

include hψα in
/-- The complex multiples of the section. -/
theorem complexLine_frame (x : M) (c : ℂ) : complexLine α J x (0, ψ x) c =
    (0, c.re • ψ x + c.im • J x (ψ x)) := by
  have h1 : contactCovector α x (ψ x) = 0 := (contactCovector_apply x _).trans (hψα x)
  have h2 : complexStructure α J x (0, ψ x) = (0, J x (ψ x)) := by
    refine Prod.ext ?_ ?_
    · exact (congrArg Neg.neg h1).trans neg_zero
    · exact (congrArg (· + _) (zero_smul ℝ _)).trans (zero_add _)
  rw [complexLine_apply, h2]
  exact Prod.ext (show c.re * 0 + c.im * 0 = (0 : ℝ) by simp) rfl

include hα hJ hψα

/-- The multiples of the section are orthogonal to the Reeb vector and to the direction of the
line. -/
theorem metricForm_complexLine_frame (x : M) (a b : ℝ) (c : ℂ) :
    metricForm α J x (a, b • reebVector α x) (complexLine α J x (0, ψ x) c) = 0 := by
  have hS := isStableStructure_of_isContactForm hα hJ
  have key (u w : Space) (hu : contactCovector α x u = 0) (hw : contactCovector α x w = 0) :
      metricForm α J x (a, b • reebVector α x) (0, c.re • u + c.im • w) = 0 := by
    have h1 : contactCovector α x (c.re • u + c.im • w) = 0 := by
      rw [map_add, map_smul, map_smul, hu, hw, smul_zero, smul_zero, add_zero]
    refine (metricForm_apply _ _ _).trans ?_
    rw [h1, mul_zero, mul_zero, zero_add, zero_add, ContinuousAlternatingMap.vecCons_smul]
    exact (congrArg (b • ·) (hS.extDeriv_field x _)).trans (smul_zero b)
  rw [complexLine_frame hψα]
  exact key _ _ ((contactCovector_apply x _).trans (hψα x))
    ((contactCovector_apply x _).trans (hS.form_complex x _))

end Frame

section Operator

variable (hα : IsContactForm o α) (hγ : IsReebOrbit α γ T) {w : ℂ} (h₀ : w ≠ 0)
include hα hγ h₀

/-- The differential of the cylinder. -/
theorem curveDeriv_orbitCylinder (h : ℂ) :
    curveDeriv (orbitCylinder γ T) (w : OnePoint ℂ) (2 * Real.pi * w * h) =
      (T * h.re, (T * h.im) • reebVector α ((orbitCylinder γ T).map (w : OnePoint ℂ)).2) := by
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : (T / (2 * Real.pi * w) * (2 * Real.pi * w * h) : ℂ) = (T : ℝ) * h := by field_simp
  have h2 : ((orbitCylinder γ T).map (w : OnePoint ℂ)).2 = γ (cylinderLog T w w).im :=
    congrArg Prod.snd (eventually_orbitCylinder_map hγ.1 hγ.2.2.1 h₀).self_of_nhds
  refine Prod.ext ?_ ?_
  · refine (heightDeriv_orbitCylinder hγ.1 hγ.2.2.1 h₀ _).trans ?_
    rw [h1, re_ofReal_mul]
  · refine (projDeriv_orbitCylinder hγ.1 hγ.2.2.1 hγ.2.1.1 h₀ _).trans ?_
    rw [h1, im_ofReal_mul, h2]
    refine congrArg (fun R : Space => (T * h.im) • R) ?_
    exact (Reeb.existsUnique_isReebVector hα _).unique (hγ.2.1.2 _) (isReebVector_reebVector hα _)

variable (hJ : IsCompatibleStructure α J) (hψα : ∀ x, α x (fun _ => ψ x) = 0)
include hJ hψα

/-- The multiples of the section are normal to the cylinder. -/
theorem normalPart_complexLine_frame (c : ℂ) :
    normalPart α J (orbitCylinder γ T) (w : OnePoint ℂ)
      (complexLine α J ((orbitCylinder γ T).map (w : OnePoint ℂ)).2
        (0, ψ ((orbitCylinder γ T).map (w : OnePoint ℂ)).2) c) =
      complexLine α J ((orbitCylinder γ T).map (w : OnePoint ℂ)).2
        (0, ψ ((orbitCylinder γ T).map (w : OnePoint ℂ)).2) c := by
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine (normalPart_eq_self_iff hα hJ (isHolomorphicAt_orbitCylinder hJ hγ h₀) (fun h =>
    one_ne_zero (eq_zero_of_deriv_orbitCylinder hγ h₀ (congrArg Prod.fst h)
      (congrArg Prod.snd h)))).2 fun h => ?_
  have h1 : h = 2 * Real.pi * w * (h / (2 * Real.pi * w)) := by field_simp
  rw [h1, curveDeriv_orbitCylinder hα hγ h₀]
  exact metricForm_complexLine_frame hα hJ hψα _ _ _ c

variable (hK : Ends.IsTube (complexStructure α J) γ T Ψ K) (hd : ∀ (θ : ℝ) (h : ℂ),
  Ends.modelDeriv Ψ (θ, 0) (0, h) = frameVector J ψ (γ (T * θ)) h)
include hK hd

/-- **The normal operator of the cylinder** on functions. -/
theorem normalOperator_orbitCylinder {f : OnePoint ℂ → ℂ}
    (hf : DifferentiableAt ℝ (fun w : ℂ => f w) w) :
    normalOperator α J (fun _ : Unit => orbitCylinder γ T) 0 (frameSection α J (orbitCylinder γ T)
      (fun z => (0, ψ ((orbitCylinder γ T).map z).2)) f) () (w : OnePoint ℂ) (2 * Real.pi * w) =
    complexLine α J ((orbitCylinder γ T).map (w : OnePoint ℂ)).2
      (0, ψ ((orbitCylinder γ T).map (w : OnePoint ℂ)).2)
      (cylinderOperator (fun _ => Ends.normalTerm K)
        (fun s t => f (expPoint s t)) (Real.log ‖w‖ / (2 * Real.pi)) (w.arg / (2 * Real.pi))) := by
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hd (θ : ℝ) (h : ℂ) : Ends.modelDeriv Ψ (θ, 0) (0, h) =
      h.re • ψ (Ψ (θ, 0)) + h.im • J _ (ψ (Ψ (θ, 0))) := by
    rw [hd, hK.map_zero]
    rfl
  let v := orbitCylinder γ T
  let z : v.Domain := (w : OnePoint ℂ)
  let a (p : ℝ × ℝ × ℂ) : ℝ := T * p.1
  let W (x : v.Domain) : ℝ × ℝ × ℂ := cylinderMap (cylinderLog 1 w (chartZero x))
  let ξ (x : v.Domain) : ℝ × ℝ × ℂ := (0, 0, f x)
  let η (x : v.Domain) : ℝ × Space := complexLine α J (v.map x).2 (0, ψ (v.map x).2) (f x)
  let df : ℂ →L[ℝ] ℂ := fderiv ℝ (fun w : ℂ => f w) w
  let dξ : ℂ →L[ℝ] ℝ × ℝ × ℂ := (0 : ℂ →L[ℝ] ℝ).prod ((0 : ℂ →L[ℝ] ℝ).prod df)
  let dL : ℂ →L[ℝ] ℂ := ((1 : ℝ) / (2 * Real.pi * w) : ℂ) • ContinuousLinearMap.id ℝ ℂ
  have hW (x : v.Domain) : (W x).2 = ((W x).2.1, 0) := rfl
  have hmap : ∀ᶠ y in 𝓝 z, v.map y = (a (W y), Ψ (W y).2) := by
    have h1 : ∀ᶠ y : ℂ in 𝓝 w, v.map (y : OnePoint ℂ) = (a (W (y : OnePoint ℂ)),
        Ψ (W (y : OnePoint ℂ)).2) := by
      filter_upwards [eventually_orbitCylinder_map hγ.1 hγ.2.2.1 h₀] with y hy
      have h2 : cylinderLog T w y = (T : ℝ) * cylinderLog 1 w y := by
        simp only [cylinderLog, ofReal_one]
        ring
      refine hy.trans ?_
      simp only [W, a, chartZero_coe, h2, cylinderMap, re_ofReal_mul, im_ofReal_mul]
      exact Prod.ext rfl (hK.map_zero _).symm
    exact OnePoint.isOpenEmbedding_coe.map_nhds_eq w ▸ eventually_map.2 h1
  have hda (q x : ℝ × ℝ × ℂ) : fderiv ℝ a q x = T * x.1 :=
    DFunLike.congr_fun (T • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).hasFDerivAt.fderiv x
  have hdΨ (q x : ℝ × ℝ × ℂ) : Ends.modelDeriv (fun p : ℝ × ℝ × ℂ => Ψ p.2) q x =
      Ends.modelDeriv Ψ q.2 x.2 := by
    have h1 := ((hK.contMDiff.mdifferentiable (by simp) q.2).hasMFDerivAt.comp q
      (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).hasMFDerivAt).mfderiv
    exact congrArg (fun L : ℝ × ℝ × ℂ →L[ℝ] Space => L x) h1
  have hdL (c : ℂ) : dL (2 * Real.pi * w * c) = c := by
    simp only [dL, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ofReal_one]
    field_simp
  have hdW : HasFDerivAt (fun y : ℂ => W (y : OnePoint ℂ)) (cylinderMap.comp dL) w := by
    refine (cylinderMap.hasFDerivAt.comp w
      (((hasDerivAt_cylinderLog (T := 1) h₀).hasFDerivAt.restrictScalars ℝ).congr_fderiv
        (ContinuousLinearMap.ext fun h => mul_comm _ _))).congr_of_eventuallyEq
          (.of_forall fun y => ?_)
    simp only [W, chartZero_coe]
    rfl
  have key := linearisedEquation_eq (v := v) (z := z) (a := a) (Ψ := fun p => Ψ p.2)
    (K := fun p => K p.2) (w := W) (ξ := ξ) hα hJ (η := η)
    ((contDiff_const.mul contDiff_fst).contDiffAt)
    ((hK.contMDiff.comp contDiff_snd.contMDiff).contMDiffAt)
    ((hK.isTubeStructure.contDiff.differentiable (by simp)).comp differentiable_snd _)
    (by
      have h1 : Tendsto (fun q : ℝ × ℝ × ℂ => q.2.2) (𝓝 (W z)) (𝓝 0) :=
        (continuous_snd.comp continuous_snd).tendsto' _ _ (congrArg Prod.snd (hW z))
      filter_upwards [h1.eventually hK.eventually_comp] with q hq x
      simp only [hda, hdΨ]
      exact (DFunLike.congr_fun (hq q.2.1) x).symm) hmap (by
      filter_upwards [hmap] with y hy
      rw [hda, hdΨ, hW, hd, ← hW, mul_zero]
      simp only [η]
      rw [complexLine_frame hψα, hy]
      rfl) (hasMFDerivAt_of_coe hdW.hasMFDerivAt) (dξ := dξ)
    (hasMFDerivAt_of_coe ((hasFDerivAt_const (0 : ℝ) w).prodMk
      ((hasFDerivAt_const (0 : ℝ) w).prodMk hf.hasFDerivAt)).hasMFDerivAt) (fun h => by
      have h1 (c : ℂ) : cylinderMap c = c.re • (1, 0, 0) + c.im • (0, 1, 0) := by
        simp [cylinderMap]
      have h2 : dL (I * h) = I * dL h := by
        simp only [dL, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        ring
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h2, hW, h1, h1, map_add,
        map_smul, map_smul, hK.isTubeStructure.apply_height, hK.isTubeStructure.apply_angle]
      simp) (2 * Real.pi * w)
  set θ := w.arg / (2 * Real.pi)
  have hWz : (W z).2 = (θ, 0) := by
    have h1 : cylinderLog 1 w (chartZero (w : OnePoint ℂ)) = ((2 * Real.pi)⁻¹ : ℝ) * log w := by
      rw [chartZero_coe, cylinderLog, div_self h₀, log_one]
      push_cast
      ring
    refine Prod.ext ?_ rfl
    change (cylinderLog 1 w (chartZero (w : OnePoint ℂ))).im = θ
    rw [h1, im_ofReal_mul, log_im, ← div_eq_inv_mul]
  have hvz : (v.map z).2 = Ψ (θ, 0) := hWz ▸ congrArg Prod.snd hmap.self_of_nhds
  set C := cylinderOperator (fun _ => Ends.normalTerm K) (fun s t => f (expPoint s t))
    (Real.log ‖w‖ / (2 * Real.pi)) θ with hC
  set X := dξ (2 * Real.pi * w) + K (W z).2 (dξ (I * (2 * Real.pi * w))) +
    fderiv ℝ (fun p : ℝ × ℝ × ℂ => K p.2) (W z) (ξ z) (cylinderMap.comp dL (I * (2 * Real.pi * w)))
  have hX : X.2 = X.2.1 • (1, 0) + (0, C) := by
    have h1 : fderiv ℝ (fun p : ℝ × ℝ × ℂ => K p.2) (W z) (ξ z) = fderiv ℝ K (θ, 0) (0, f z) := by
      have h1 := ((hK.isTubeStructure.contDiff.differentiable (by simp) (W z).2).hasFDerivAt.comp
        (W z) (hasFDerivAt_snd (𝕜 := ℝ) (p := W z))).fderiv
      rw [hWz] at h1
      exact congrArg (fun L : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ => L (ξ z)) h1
    have h2 : cylinderMap.comp dL (I * (2 * Real.pi * w)) = (0, 1, 0) := by
      rw [ContinuousLinearMap.comp_apply, mul_comm, hdL]
      simp [cylinderMap]
    have h3 : K (W z).2 (dξ (I * (2 * Real.pi * w))) = (0, 0, I * df (I * (2 * Real.pi * w))) := by
      rw [hWz]
      exact hK.isTubeStructure.apply_normal θ _
    have h4 : X.2.2 = C := by
      rw [hC, cylinderOperator_comp_expPoint _ h₀ hf]
      simp only [X, h1, h2, h3]
      rfl
    rw [← h4]
    simp
  have hX' : (T * X.1, Ends.modelDeriv Ψ (θ, 0) X.2) =
      curveDeriv v z (2 * Real.pi * w * (X.1 + X.2.1 * I)) +
        complexLine α J (v.map z).2 (0, ψ (v.map z).2) C := by
    have h2 : ((X.1 : ℂ) + X.2.1 * I).re = X.1 := by simp
    have h3 : ((X.1 : ℂ) + X.2.1 * I).im = X.2.1 := by simp
    rw [curveDeriv_orbitCylinder hα hγ h₀, h2, h3, complexLine_frame hψα, hvz]
    conv_lhs => rw [hX, map_add, map_smul, (hK.modelDeriv_eq θ 0).1, hd, smul_smul, mul_comm X.2.1]
    exact Prod.ext (add_zero _).symm rfl
  have hop : normalOperator α J (fun _ : Unit => v) 0 (fun _ => η) () z (2 * Real.pi * w) =
      normalPart α J v z (linearisedEquation α J v η z (2 * Real.pi * w)) := by
    simp [normalOperator, normalEquation, show z ∉ v.punctures from
      mem_interior_orbitCylinder.2 ⟨w, h₀, rfl⟩]
  refine hop.trans ?_
  rw [key, hda, hdΨ, hWz]
  refine (congrArg (normalPart α J v z) hX').trans ?_
  rw [map_add, normalPart_curveDeriv hα hJ (isHolomorphicAt_orbitCylinder hJ hγ h₀) (fun h =>
    one_ne_zero (eq_zero_of_deriv_orbitCylinder hγ h₀ (congrArg Prod.fst h) (congrArg Prod.snd h))),
    zero_add, normalPart_complexLine_frame hα hγ h₀ hJ hψα]

end Operator

end EmbeddedContact
