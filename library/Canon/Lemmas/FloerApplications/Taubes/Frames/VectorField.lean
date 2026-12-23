/-
Vector fields without zeros on an immersed curve.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.ContactWedge
import Canon.Lemmas.FloerApplications.Taubes.Frames.EndLift
import Canon.Lemmas.FloerApplications.Taubes.Frames.FrameOperator
import Canon.Lemmas.FloerApplications.Taubes.Frames.NormalPlanes
import Canon.Lemmas.FloerApplications.Taubes.Surface.EndFunctions

/-!
# Vector fields on an immersed curve

A tangent vector of an immersed curve and a normal vector have a determinant.  In frames of the
normal planes and of the contact planes it is a complex number, and it is not zero.  So the
functions without zeros are the vector fields without zeros, and the turns of the vector field at
the punctures are the differences of the turns of the frames.

## Main definitions

* `FarFloer.Taubes.tangentDeterminant α J v e e'`: the determinant.

## Main results

* `FarFloer.Taubes.exists_function_ne_zero`: functions without zeros with given values near the
  punctures.
* `FarFloer.Taubes.exists_isSurfaceField`: vector fields without zeros.
-/

universe u

open Complex EmbeddedContact EmbeddedContact.Ends Filter Manifold3 Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u}

/-- The first vector field of a chart. -/
theorem exists_coordinateField {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℂ) ω D] (z₀ : D) :
    have := HeegaardFloer.SmoothEmbedding.isManifold_real D
    ∃ Y : D → ℂ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
        (fun z => (⟨z, Y z⟩ : TangentBundle 𝓘(ℝ, ℂ) D)) (chartAt ℂ z₀).source ∧
      ∀ z ∈ (chartAt ℂ z₀).source, ∃ d : ℂ, d * Y z = 1 ∧
        HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀) z (d • ContinuousLinearMap.id ℝ ℂ) := by
  intro _
  have hd (y : D) (hy : y ∈ (chartAt ℂ z₀).source) := exists_hasMFDerivAt_chart hy
  choose! d hd0 hd using hd
  refine ⟨fun z => (d z)⁻¹, ?_, fun z hz => ⟨d z, mul_inv_cancel₀ (hd0 z hz), hd z hz⟩⟩
  let e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀
  refine (e.contMDiffOn_section_baseSet_iff (E := TangentSpace 𝓘(ℝ, ℂ)) (IB := 𝓘(ℝ, ℂ)) (n := ∞)
    (s := fun z => ((d z)⁻¹ : ℂ))).2 ((contMDiffOn_const (c := (1 : ℂ))).congr fun z hz => ?_)
  have h1 : tangentCoordChange 𝓘(ℝ, ℂ) z z₀ z = d z • ContinuousLinearMap.id ℝ ℂ :=
    (mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, ℂ)) hz).symm.trans (hd z hz).mfderiv
  exact (congrArg (fun L : ℂ →L[ℝ] ℂ => L (d z)⁻¹) h1).trans (mul_inv_cancel₀ (hd0 z hz))

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {z : v.Domain}
  {e e' : v.Domain → ℝ × Space}

theorem contactPart_of_reebPart_eq_zero {w : ℝ × Space} (hw : reebPart α (v.map z).2 w = 0) :
    contactPart α v z w = w := by
  rw [reebPart_apply] at hw
  have h1 : w.1 = 0 := by simpa using congrArg re hw
  have h2 : contactCovector α (v.map z).2 w.2 = 0 := by simpa using congrArg im hw
  rw [show w = (0, w.2) from Prod.ext h1 rfl]
  exact contactPart_of_eq_zero h2

variable (α J v e e') in
/-- The determinant of a tangent vector of the curve and the vector `e`: their combination in the
contact plane, as a multiple of `e'`. -/
def tangentDeterminant (z : v.Domain) (h : ℂ) : ℂ :=
  quotientMap α J (v.map z).2 (e' z) (contactWedge α J (v.map z).2 (e z) (curveDeriv v z h))

section Pointwise

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (hz : v.IsHolomorphicAt α J z)
include hα hJ hz

theorem complexLine_curveDeriv (c h : ℂ) :
    complexLine α J (v.map z).2 (curveDeriv v z h) c = curveDeriv v z (c * h) := by
  rw [curveDeriv_eq_complexLine hα hJ hz, complexLine_complexLine hα hJ,
    ← curveDeriv_eq_complexLine hα hJ hz]

theorem tangentDeterminant_mul (c h : ℂ) :
    tangentDeterminant α J v e e' z (c * h) = c * tangentDeterminant α J v e e' z h := by
  rw [tangentDeterminant, ← complexLine_curveDeriv hα hJ hz, contactWedge_complexLine hα hJ,
    quotientMap_complexLine hα hJ]
  rfl

/-- The determinant does not vanish for an immersed curve and normal vectors. -/
theorem tangentDeterminant_ne_zero (hz' : z ∈ v.interior) (hi : Function.Injective (curveDeriv v z))
    (hn : normalPart α J v z (e z) = e z) (hn0 : e z ≠ 0) (he' : contactPart α v z (e' z) = e' z)
    (he0 : e' z ≠ 0) {h : ℂ} (hh : h ≠ 0) : tangentDeterminant α J v e e' z h ≠ 0 := by
  have h0 {h : ℂ} (hh : h ≠ 0) : curveDeriv v z h ≠ 0 := fun h1 =>
    hh (hi (h1.trans (map_zero _).symm))
  intro h1
  have hQ := isLineField_contactPart (v := v) hα hJ
  have h2 := hQ.complexLine_quotientMap hα hJ hz' he' he0
    (contactPart_of_reebPart_eq_zero (reebPart_contactWedge hα hJ _ (e z) (curveDeriv v z h)))
  rw [show quotientMap α J (v.map z).2 (e' z) _ = 0 from h1, map_zero] at h2
  obtain ⟨c, hc⟩ := exists_eq_complexLine hα hJ _ _ _ (h0 hh) h2.symm
  rw [hc, complexLine_curveDeriv hα hJ hz, normalPart_curveDeriv hα hJ hz (h0 one_ne_zero),
    ← complexLine_curveDeriv hα hJ hz, ← hc] at hn
  exact hn0 hn.symm

end Pointwise

/-- The product of smooth complex functions is smooth. -/
theorem contMDiffOn_complex_mul {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] {f g : D → ℂ}
    {U : Set D} (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f U)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g U) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => f z * g z) U :=
  (contDiff_mul : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1 * p.2).contMDiff.comp_contMDiffOn
    (hf.prodMk_space hg)

/-- The determinant is smooth. -/
theorem contMDiffOn_tangentDeterminant [T1Space v.Domain] [IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain]
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior)
    (he : IsSmoothAlong v e v.interior) (he' : IsSmoothAlong v e' v.interior)
    (he0 : ∀ z ∈ v.interior, e' z ≠ 0) {U : Set v.Domain} (hU : IsOpen U) (hUv : U ⊆ v.interior)
    {Y : v.Domain → ℂ} (hY : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      (fun z => (⟨z, Y z⟩ : TangentBundle 𝓘(ℝ, ℂ) v.Domain)) U) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => tangentDeterminant α J v e e' z (Y z)) U :=
  (he'.mono hUv).contMDiffOn_quotientMap hα hJ hU (fun z hz => he0 z (hUv hz))
    ((he.mono hUv).contactWedge hα hJ hU (isSmoothAlong_curveDeriv hU (hv.mono hUv) hY))

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- **Functions with values near the punctures** that have positive real parts are the restrictions
of a smooth function without zeros. -/
theorem exists_function_ne_zero [T2Space v.Domain] [IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain]
    {h : v.Domain → v.Domain → ℂ} (hh : ∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p,
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (h p) z ∧ 0 < (h p z).re) :
    ∃ g : v.Domain → ℂ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g v.interior ∧
      (∀ z ∈ v.interior, g z ≠ 0) ∧ ∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p, g z = h p z := by
  classical
  have h1 (p : v.Domain) (hp : p ∈ v.punctures) : ∃ χ : v.Domain → ℝ,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ ∧ χ =ᶠ[𝓝 p] 1 ∧ (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
        (∀ z ∈ tsupport χ, z ≠ p → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (h p) z ∧ 0 < (h p z).re) ∧
          ∀ q ∈ v.punctures, q ≠ p → χ =ᶠ[𝓝 q] 0 := by
    have h1 := ((v.punctures.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds
      (show p ∈ ((v.punctures.erase p : Finset v.Domain) : Set v.Domain)ᶜ by simp))
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ)) p).mem_iff.1
      (inter_mem h1 (eventually_nhdsWithin_iff.1 (hh p hp)))
    refine ⟨f, f.contMDiff, f.eventuallyEq_one, fun z => f.mem_Icc, fun z hz hzp => (hf hz).2 hzp,
      fun q hq hqp => notMem_tsupport_iff_eventuallyEq.1 fun h => (hf h).1 ?_⟩
    simpa using ⟨hq, hqp⟩
  choose! χ hχ h2 h3 h4 h5 using h1
  let f (p : v.Domain) : v.Domain → ℂ := fun z => 1 + χ p z • (h p z - 1)
  have hf (p : v.Domain) (hp : p ∈ v.punctures) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f p) v.interior ∧
      ∀ z ∈ v.interior, f p z ≠ 0 := by
    refine ⟨fun z hz => ?_, fun z hz h0 => ?_⟩
    · by_cases hz' : z ∈ tsupport (χ p)
      · exact (contMDiffAt_const.add ((hχ p hp z).smul ((h4 p hp z hz' fun h => hz (h ▸ hp)).1.sub
          contMDiffAt_const))).contMDiffWithinAt
      · refine (contMDiffAt_const.congr_of_eventuallyEq (f₁ := f p) (f := fun _ => (1 : ℂ))
          ?_).contMDiffWithinAt
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz'] with y hy
        simp [f, hy]
    · have h6 := congrArg re h0
      have h7 := h3 p hp z
      simp only [f, add_re, one_re, smul_re, sub_re, smul_eq_mul, zero_re] at h6
      by_cases hz' : χ p z = 0
      · simp [hz'] at h6
      · have h8 := (h4 p hp z (subset_tsupport _ hz') fun h => hz (h ▸ hp)).2
        have h9 : 0 < χ p z := lt_of_le_of_ne h7.1 (Ne.symm hz')
        nlinarith [h7.2, mul_pos h9 h8]
  have h6 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (∏ p ∈ v.punctures, f p) v.interior ∧
      ∀ z ∈ v.interior, (∏ p ∈ v.punctures, f p) z ≠ 0 :=
    Finset.prod_induction f (fun g => ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g v.interior ∧
      ∀ z ∈ v.interior, g z ≠ 0) (fun a b ha hb => ⟨contMDiffOn_complex_mul ha.1 hb.1,
        fun z hz => mul_ne_zero (ha.2 z hz) (hb.2 z hz)⟩)
      ⟨contMDiffOn_const, fun _ _ => one_ne_zero⟩ hf
  refine ⟨∏ p ∈ v.punctures, f p, h6.1, h6.2, fun p hp => ?_⟩
  have h7 : ∀ᶠ z in 𝓝 p, ∀ q ∈ v.punctures, q ≠ p → f q z = 1 := by
    refine (Filter.eventually_all_finset _).2 fun q hq => ?_
    by_cases hqp : q = p
    · exact .of_forall fun _ h => (h hqp).elim
    · filter_upwards [h5 q hq p hp (Ne.symm hqp)] with z hz _
      simp [f, hz]
  filter_upwards [nhdsWithin_le_nhds h7, nhdsWithin_le_nhds (h2 p hp)] with z h8 h9
  rw [Finset.prod_apply, Finset.prod_eq_single_of_mem p hp h8]
  simp [f, h9]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem endCoordinateDeriv_apply {p : v.Domain} {d : ℂ}
    (hd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p) z (d • ContinuousLinearMap.id ℝ ℂ)) (s : ℤˣ)
    (h : ℂ) : endCoordinateDeriv v p s z h =
      -((s : ℤ) / (2 * Real.pi)) * (chartAt ℂ p z - chartAt ℂ p p)⁻¹ * (d * h) := by
  unfold endCoordinateDeriv
  rw [hd.mfderiv]
  rfl

/-- The differential of the inverse of a chart. -/
theorem hasMFDerivAt_chart_symm {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℂ) ω D] {z₀ : D} {w d : ℂ} (hw : w ∈ (chartAt ℂ z₀).target) (hd0 : d ≠ 0)
    (hd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀) ((chartAt ℂ z₀).symm w)
      (d • ContinuousLinearMap.id ℝ ℂ)) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀).symm w (d⁻¹ • ContinuousLinearMap.id ℝ ℂ) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D := HeegaardFloer.SmoothEmbedding.isManifold_real D
  let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀).symm w
  have hL : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀).symm w L :=
    (((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt
      ((chartAt ℂ z₀).open_target.mem_nhds hw)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 : (d • ContinuousLinearMap.id ℝ ℂ).comp L = ContinuousLinearMap.id ℝ ℂ := by
    refine hasMFDerivAt_unique (HasMFDerivAt.comp _ hd hL)
      ((hasMFDerivAt_id _).congr_of_eventuallyEq ?_)
    filter_upwards [(chartAt ℂ z₀).open_target.mem_nhds hw] with w hw
    exact (chartAt ℂ z₀).right_inv hw
  refine hL.congr_mfderiv (ContinuousLinearMap.ext fun w : ℂ => ?_)
  exact (eq_inv_mul_iff_mul_eq₀ hd0).2 (congrArg (fun L : ℂ →L[ℝ] ℂ => L w) h1)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The differential of the coordinate of an end. -/
theorem hasMFDerivAt_endMap [IsManifold 𝓘(ℂ) ω v.Domain] {p : v.Domain} {s : ℤˣ} {ζ : ℂ}
    (h : chartAt ℂ p p + exp (-(2 * Real.pi * (s : ℤ) * ζ)) ∈ (chartAt ℂ p).target) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (endMap v p s) ζ
      ((endCoordinateDeriv v p s (endMap v p s ζ) 1)⁻¹ • ContinuousLinearMap.id ℝ ℂ) := by
  set c := chartAt ℂ p
  have hz : endMap v p s ζ = c.symm (c p + exp (-(2 * Real.pi * (s : ℤ) * ζ))) := endMap_eq v p s ζ
  have hzs : endMap v p s ζ ∈ c.source := hz ▸ c.map_target h
  have hcz : c (endMap v p s ζ) = c p + exp (-(2 * Real.pi * (s : ℤ) * ζ)) := by
    rw [hz, c.right_inv h]
  obtain ⟨d, hd0, hd⟩ := exists_hasMFDerivAt_chart hzs
  have hE : HasDerivAt (fun ζ => c p + exp (-(2 * Real.pi * (s : ℤ) * ζ)))
      (-(2 * Real.pi * (s : ℤ)) * exp (-(2 * Real.pi * (s : ℤ) * ζ))) ζ :=
    ((((hasDerivAt_id ζ).const_mul (2 * Real.pi * (s : ℤ) : ℂ)).fun_neg.cexp).const_add
      _).congr_deriv (by simp; ring)
  have h1 := (hasMFDerivAt_chart_symm h hd0 (hz ▸ hd)).comp ζ
    (hE.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
  have hs : ((s : ℤ) : ℂ) * (s : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have hs0 : ((s : ℤ) : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hs
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h2 : (endCoordinateDeriv v p s (endMap v p s ζ) 1)⁻¹ =
      d⁻¹ * (-(2 * Real.pi * (s : ℤ)) * exp (-(2 * Real.pi * (s : ℤ) * ζ))) := by
    rw [endCoordinateDeriv_apply hd, hcz, add_sub_cancel_left]
    field_simp
    linear_combination hs
  refine (h1.congr_of_eventuallyEq (.of_forall fun ζ' => endMap_eq v p s ζ')).congr_mfderiv ?_
  rw [h2]
  exact ContinuousLinearMap.ext fun w : ℂ =>
    (congrArg (d⁻¹ * ·) (mul_comm w _)).trans (mul_assoc d⁻¹ _ w).symm

section Ends

variable {σ : v.Domain → ℤˣ} {k k' : v.Domain → ℤ} {ψ : (x : M) → TangentSpace (𝓡 3) x}

/-- The determinant near the punctures. -/
theorem tangentDeterminant_eq (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hz : v.IsHolomorphicAt α J z) {w : ℝ × Space} {u u' : ℂ} (hw : reebPart α (v.map z).2 w = 0)
    (hw0 : w ≠ 0) (he : e z = complexLine α J (v.map z).2 (normalPart α J v z w) u)
    (he' : e' z = complexLine α J (v.map z).2 w u') {h : ℂ} (hh : h ≠ 0) :
    tangentDeterminant α J v e e' z h =
      reebPart α (v.map z).2 (curveDeriv v z h) * (u * u'⁻¹) := by
  rw [tangentDeterminant, he, he', contactWedge_complexLine_left hα hJ,
    contactWedge_normalPart hα hJ hz hh, contactWedge_of_reebPart_eq_zero _ _ _ hw,
    quotientMap_complexLine_left hα hJ, quotientMap_complexLine hα hJ,
    quotientMap_complexLine hα hJ, quotientMap_self hα hJ _ hw0]
  ring

/-- The image of the first vector field of an end off the contact planes. -/
theorem contMDiffAt_reebPart_end (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hv : v.IsCurve α J) {p : v.Domain} (s : ℤˣ) (hz : z ∈ (chartAt ℂ p).source) (hzp : z ≠ p)
    (hz' : z ∈ v.interior) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => reebPart α (v.map z).2
      (curveDeriv v z (endCoordinateDeriv v p s z 1)⁻¹)) z := by
  have : T2Space v.Domain := hv.2.1
  have : IsManifold 𝓘(ℂ) ω v.Domain := hv.2.2.2.1
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  obtain ⟨Y, hY, hd⟩ := exists_coordinateField p
  have hU : IsOpen ((chartAt ℂ p).source ∩ v.interior) :=
    (chartAt ℂ p).open_source.inter isOpen_punctured
  have h1 := (isSmoothAlong_curveDeriv hU (hv.2.2.2.2.1.mono inter_subset_right)
    (hY.mono inter_subset_left)).contMDiffOn_reebPart hα hU
  have h2 := contMDiffOn_complex_mul (contMDiffOn_const (c := (-(2 * Real.pi * (s : ℤ)) : ℂ)))
    (((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := p)).sub
      (contMDiffOn_const (c := chartAt ℂ p p))).mono (inter_subset_left (t := v.interior)))
  refine ((contMDiffOn_complex_mul h2 h1).contMDiffAt
    (hU.mem_nhds ⟨hz, hz'⟩)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds ⟨hz, hz'⟩, isOpen_ne.mem_nhds hzp] with y ⟨hy, hy'⟩ hyp
  obtain ⟨d, hdY, hd⟩ := hd y hy
  rw [← reebPart_complexLine hα hJ, complexLine_curveDeriv hα hJ (hv.2.2.2.2.2.1 y hy')]
  congr 2
  have h0 : chartAt ℂ p y - chartAt ℂ p p ≠ 0 := fun h =>
    hyp ((chartAt ℂ p).injOn hy (mem_chart_source ℂ p) (sub_eq_zero.1 h))
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs : ((s : ℤ) : ℂ) * (s : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  refine inv_eq_of_mul_eq_one_left ?_
  rw [endCoordinateDeriv_apply hd]
  field_simp
  linear_combination (s : ℤ) ^ 2 * hdY + hs

/-- The first vector field of an end raises the height. -/
theorem eventually_reebPart_end [T2Space M] (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hv : v.IsCurve α J) {p : v.Domain} {s : ℤˣ} {C : Set M}
    {m : ℕ}
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hp : v.IsEnd α p s C m) (hC : IsFrameOn α ψ C) :
    ∀ᶠ z in 𝓝[≠] p, 0 < (reebPart α (v.map z).2
      (curveDeriv v z (endCoordinateDeriv v p s z 1)⁻¹)).re := by
  have : T2Space v.Domain := hv.2.1
  have : IsManifold 𝓘(ℂ) ω v.Domain := hv.2.2.2.1
  obtain ⟨γ, T, θ, Ψ, K, U, R, -, hT, hK, hU⟩ :=
    exists_isTube_isEndLift hα hn hJ hv hψ hψα hp hC
  obtain ⟨R', hR'⟩ := exists_endMap s (eventually_mem_interior p)
  have hζ : Tendsto (endCoordinate v p s) (𝓝[≠] p) (comap (fun ζ : ℂ => (s : ℤ) * ζ.re) atTop) :=
    tendsto_comap_iff.2 (tendsto_re_endCoordinate p s)
  have h1 : Tendsto (fun z => (fderiv ℝ U (endCoordinate v p s z) 1).1) (𝓝[≠] p) (𝓝 1) := by
    have h2 : Continuous fun L : ℂ →L[ℝ] ℝ × ℝ × ℂ => (L 1).1 :=
      continuous_fst.comp (continuous_id.clm_apply continuous_const)
    exact (h2.tendsto' cylinderMap 1 (by simp [cylinderMap])).comp (hU.tendsto_fderiv.comp hζ)
  filter_upwards [h1.eventually_const_lt zero_lt_one,
    (tendsto_re_endCoordinate p s).eventually_gt_atTop R,
    (tendsto_re_endCoordinate p s).eventually_gt_atTop R', self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))]
    with z h1 h2 h3 h4 h5
  have hz : endMap v p s (endCoordinate v p s z) = z := endMap_endCoordinate s h5 h4
  obtain ⟨h6, -, h7⟩ := hR' _ h3
  have h8 := hU.curveDeriv_endMap ((hv.2.2.2.2.1.contMDiffAt (isOpen_punctured.mem_nhds
    h7)).mdifferentiableAt (by simp)) (hasMFDerivAt_endMap h6) h2 hK.contMDiff 1
  rw [hz, mul_one] at h8
  have h9 (a b : ℝ) : ((a : ℂ) + b * I).re = a := by simp
  rw [h8, reebPart_apply, h9]
  exact mul_pos hT h1

/-- **Vector fields on an immersed curve** without zeros. -/
theorem exists_isSurfaceField [T2Space M] {C : v.Domain → Set M} {m : v.Domain → ℕ}
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hv : v.IsCurve α J) (hi : ∀ z ∈ v.interior, Function.Injective (curveDeriv v z))
    (hC : ∀ p ∈ v.punctures, v.IsEnd α p (σ p) (C p) (m p) ∧ IsFrameOn α ψ (C p))
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (he : IsLineFrame α J ψ v (normalPart α J v) σ k e)
    (he' : IsLineFrame α J ψ v (contactPart α v) σ k' e') :
    ∃ X, IsSurfaceField v σ (k' - k) X := by
  have : T2Space v.Domain := hv.2.1
  have : IsManifold 𝓘(ℂ) ω v.Domain := hv.2.2.2.1
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  let S (p z : v.Domain) : ℂ := (endCoordinateDeriv v p (σ p) z 1)⁻¹
  obtain ⟨g, hg, hg0, hgp⟩ := exists_function_ne_zero (v := v)
    (h := fun p z => reebPart α (v.map z).2 (curveDeriv v z (S p z))) fun p hp => by
      filter_upwards [eventually_reebPart_end hα hn hJ hv hψ hψα (hC p hp).1 (hC p hp).2,
        eventually_mem_interior p, self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))]
        with z h1 h2 h3 h4
      exact ⟨contMDiffAt_reebPart_end hα hJ hv (σ p) h4 h3 h2, h1⟩
  have hδ {z : v.Domain} (hz : z ∈ v.interior) {h : ℂ} (hh : h ≠ 0) :
      tangentDeterminant α J v e e' z h ≠ 0 :=
    tangentDeterminant_ne_zero hα hJ (hv.2.2.2.2.2.1 z hz) hz (hi z hz) (he.apply_eq z hz)
      (he.ne_zero z hz) (he'.apply_eq z hz) (he'.ne_zero z hz) hh
  refine ⟨fun z => g z * (tangentDeterminant α J v e e' z 1)⁻¹, fun z₀ => ?_, fun z hz =>
    mul_ne_zero (hg0 z hz) (inv_ne_zero (hδ hz one_ne_zero)), fun p hp => ?_⟩
  · obtain ⟨Y, hY, hd⟩ := exists_coordinateField z₀
    have hU : IsOpen ((chartAt ℂ z₀).source ∩ v.interior) :=
      (chartAt ℂ z₀).open_source.inter isOpen_punctured
    have h1 := contMDiffOn_tangentDeterminant hα hJ hv.2.2.2.2.1 he.isSmoothAlong he'.isSmoothAlong
      he'.ne_zero hU inter_subset_right (hY.mono inter_subset_left)
    have h2 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ z₀).symm
        ((chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' v.interior) :=
      contMDiffOn_chart_symm.mono inter_subset_left
    have h3 := contMDiffOn_iff_contDiffOn.1
      (h1.comp h2 fun w hw => ⟨(chartAt ℂ z₀).map_target hw.1, hw.2⟩)
    have h4 := contMDiffOn_iff_contDiffOn.1 (hg.comp h2 fun w hw => hw.2)
    have hd' (w : ℂ) (hw : w ∈ (chartAt ℂ z₀).target) := hd _ ((chartAt ℂ z₀).map_target hw)
    refine (h4.mul (h3.inv fun w hw => hδ hw.2 ?_)).congr fun w hw => ?_
    · obtain ⟨d, hdY, -⟩ := hd' w hw.1
      exact right_ne_zero_of_mul_eq_one hdY
    · obtain ⟨d, hdY, hd⟩ := hd' w hw.1
      have h5 := tangentDeterminant_mul (e := e) (e' := e') hα hJ (hv.2.2.2.2.2.1 _ hw.2)
        (Y ((chartAt ℂ z₀).symm w)) 1
      rw [mul_one] at h5
      unfold fieldInChart
      rw [hd.mfderiv]
      change d * (g _ * (tangentDeterminant α J v e e' _ 1)⁻¹) =
        g _ * (tangentDeterminant α J v e e' _ (Y _))⁻¹
      rw [h5, mul_inv, ← eq_inv_of_mul_eq_one_left hdY]
      exact mul_left_comm _ _ _
  · filter_upwards [he.eventually_eq p hp, he'.eventually_eq p hp, hgp p hp, self_mem_nhdsWithin,
      eventually_mem_interior p,
      nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))]
      with z h1 h2 h3 h4 h5 h6
    obtain ⟨w, hw⟩ : ∃ w : Space, w = ψ (v.map z).2 := ⟨_, rfl⟩
    rw [← hw] at h1 h2
    have hψ1 : contactCovector α (v.map z).2 w = 0 := by
      rw [hw]
      exact (EmbeddedContact.contactCovector_apply _ _).trans (hψα _)
    have hψ2 : reebPart α (v.map z).2 (0, w) = 0 := by simp [reebPart_apply, hψ1]
    rw [contactPart_of_eq_zero hψ1] at h2
    have hψ3 : ((0, w) : ℝ × Space) ≠ 0 := fun h => he'.ne_zero z h5 (by
      simp [h2, h, complexLine_apply])
    have hJz := hv.2.2.2.2.2.1 z h5
    have h7 := tangentDeterminant_eq hα hJ hJz hψ2 hψ3 h1 h2 one_ne_zero
    obtain ⟨d, hd0, hd⟩ := exists_hasMFDerivAt_chart h6
    have h8 (h : ℂ) : endCoordinateDeriv v p (σ p) z h = endCoordinateDeriv v p (σ p) z 1 * h := by
      rw [endCoordinateDeriv_apply hd, endCoordinateDeriv_apply hd]
      ring
    have h9 := complexLine_curveDeriv hα hJ hJz (S p z) 1
    rw [mul_one] at h9
    rw [← h9, reebPart_complexLine hα hJ] at h3
    have h10 : reebPart α (v.map z).2 (curveDeriv v z 1) ≠ 0 := fun h => hg0 z h5 (by
      rw [h3, h, mul_zero])
    have h11 : endCoordinateDeriv v p (σ p) z 1 ≠ 0 := fun h => hg0 z h5 (by
      simp [h3, S, h])
    rw [h8, h7, h3]
    have h12 : endTurn v p (σ p) ((k' - k) p) z =
        endTurn v p (σ p) (k' p) z * (endTurn v p (σ p) (k p) z)⁻¹ := by
      rw [endTurn, endTurn, endTurn, ← exp_neg, ← exp_add, Pi.sub_apply]
      congr 1
      push_cast
      ring
    have h13 (k : ℤ) : endTurn v p (σ p) k z ≠ 0 := exp_ne_zero _
    have h14 := h13 (k p)
    have h15 := h13 (k' p)
    rw [h12]
    simp only [S]
    field_simp

end Ends

end FarFloer.Taubes
