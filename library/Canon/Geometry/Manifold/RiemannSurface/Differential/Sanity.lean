import Canon.Geometry.Manifold.RiemannSurface.Differential
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

open Filter Set
open scoped Real Topology ComplexConjugate

namespace RiemannSurfaceDifferential.Sanity

open Complex (MeromorphicOneForm)

/-- Complex conjugation is complex-differentiable at no point. -/
theorem not_differentiableAt_conj (z : ℂ) : ¬ DifferentiableAt ℂ (conj : ℂ → ℂ) z := by
  intro h
  have h2 : HasFDerivAt (conj : ℂ → ℂ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z := by
    convert Complex.conjCLE.hasFDerivAt (x := z) using 1 <;> rfl
  have h3 := (h.hasFDerivAt.restrictScalars ℝ).unique h2
  have hI : fderiv ℂ (conj : ℂ → ℂ) z Complex.I = -Complex.I := by
    simpa using DFunLike.congr_fun h3 Complex.I
  have h1 : fderiv ℂ (conj : ℂ → ℂ) z 1 = 1 := by
    simpa using DFunLike.congr_fun h3 1
  have hsmul := map_smul (fderiv ℂ (conj : ℂ → ℂ) z) Complex.I (1 : ℂ)
  rw [smul_eq_mul, smul_eq_mul, mul_one, hI, h1, mul_one] at hsmul
  norm_num [Complex.ext_iff] at hsmul

/-- A form whose normalised circle integrals around `z₀` are all `c` has residue `c`. -/
theorem residue_eq_of_forall {U : Set ℂ} (ω : MeromorphicOneForm U) (z₀ c : ℂ)
    (h : ∀ r : ℝ, 0 < r → (2 * π * Complex.I)⁻¹ * ∮ z in C(z₀, r), ω.coeff z = c) :
    ω.residue z₀ = c := by
  show limUnder (𝓝[>] (0 : ℝ)) _ = c
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (h r hr).symm

/-- A pointwise-false property does not hold off a discrete subset of `ℂ`. -/
theorem not_eventually_codiscreteWithin_univ (P : ℂ → Prop) (hP : ∀ z, ¬ P z) :
    ¬ ∀ᶠ z in codiscreteWithin (univ : Set ℂ), P z := by
  intro h
  have hmem : (∅ : Set ℂ) ∈ codiscreteWithin (univ : Set ℂ) := by
    filter_upwards [h] with z hz using hP z hz
  rw [mem_codiscreteWithin] at hmem
  have h0 := hmem 0 (mem_univ 0)
  rw [sdiff_empty, disjoint_principal_right, compl_univ] at h0
  exact (inferInstance : (𝓝[≠] (0 : ℂ)).NeBot).ne (empty_mem_iff_bot.mp h0)

/-- The form `dz` on `ℂ`. -/
def dzForm : MeromorphicOneForm univ := ⟨fun _ => 1, fun z _ => MeromorphicAt.const 1 z⟩

/-- The form `dz/z` on `ℂ`. -/
noncomputable def invForm : MeromorphicOneForm univ :=
  ⟨fun z => z⁻¹, fun z _ => (MeromorphicAt.id z).inv⟩

/-- The form `dz/z²` on `ℂ`. -/
noncomputable def invSqForm : MeromorphicOneForm univ :=
  ⟨fun z => z ^ (-2 : ℤ), fun z _ => (MeromorphicAt.id z).zpow (-2)⟩

/-- The form `dz/z` on `ℂ^× = ℂ ∖ {0}`. -/
noncomputable def invFormPunctured : MeromorphicOneForm ({0}ᶜ : Set ℂ) :=
  ⟨fun z => z⁻¹, fun z _ => (MeromorphicAt.id z).inv⟩

theorem order_inv_zero : meromorphicOrderAt (fun z : ℂ => z⁻¹) 0 = ((-1 : ℤ) : WithTop ℤ) := by
  have h : (fun z : ℂ => z⁻¹) = (· - (0 : ℂ)) ^ (-1 : ℤ) := by
    funext z
    simp
  rw [h]
  exact meromorphicOrderAt_zpow_id_sub_const

theorem integral_inv (r : ℝ) (hr : 0 < r) : (∮ z in C(0, r), z⁻¹) = 2 * π * Complex.I := by
  simpa using
    circleIntegral.integral_sub_inv_of_mem_ball (c := 0) (w := 0) (Metric.mem_ball_self hr)

/-- Residue of `dz/z` at `0`, for any domain of definition. -/
theorem residue_inv {U : Set ℂ} (ω : MeromorphicOneForm U) (h : ω.coeff = fun z => z⁻¹) :
    ω.residue 0 = 1 :=
  residue_eq_of_forall ω 0 1 fun r hr => by
    rw [h, integral_inv r hr, inv_mul_cancel₀ Complex.two_pi_I_ne_zero]

/-- Residue of `(z - 0)^n dz`, `n ≠ -1`, at any point. -/
theorem residue_zpow {U : Set ℂ} (ω : MeromorphicOneForm U) (n : ℤ) (hn : n ≠ -1)
    (h : ω.coeff = fun z => (z - 0) ^ n) (P : ℂ) : ω.residue P = 0 :=
  residue_eq_of_forall ω P 0 fun r _ => by
    rw [h, circleIntegral.integral_sub_zpow_of_ne hn, mul_zero]

/-- `dz/z` is a meromorphic 1-form on `ℂ^×` with a simple pole at `0` and residue `1`. -/
theorem invFormPunctured_test :
    invFormPunctured.order 0 = ((-1 : ℤ) : WithTop ℤ) ∧ invFormPunctured.residue 0 = 1 :=
  ⟨order_inv_zero, residue_inv _ rfl⟩

/-- Instance: `dz/z` is a meromorphic 1-form on all of `ℂ` (a pole at `0` is allowed). -/
theorem exists_form_inv_univ : ∃ ω : MeromorphicOneForm univ, ω.coeff = fun z => z⁻¹ :=
  ⟨invForm, rfl⟩

/-- Non-instance: `z̄ dz` is not a meromorphic 1-form on `ℂ` (its coefficient is nowhere
holomorphic). -/
theorem not_exists_form_conj : ¬ ∃ ω : MeromorphicOneForm univ, ω.coeff = conj := by
  rintro ⟨ω, hω⟩
  have hm := ω.meromorphicOn 0 (mem_univ 0)
  rw [hω] at hm
  obtain ⟨z, hz⟩ := hm.eventually_analyticAt.exists
  exact not_differentiableAt_conj z hz.differentiableAt

/-- Degenerate: on `U = ∅` every function is the coefficient of a meromorphic 1-form. -/
theorem exists_form_empty (f : ℂ → ℂ) : ∃ ω : MeromorphicOneForm (∅ : Set ℂ), ω.coeff = f :=
  ⟨⟨f, fun _ h => h.elim⟩, rfl⟩

/-- `d` of the coordinate is `dz`. -/
theorem d_id_coeff :
    (MeromorphicOneForm.d (U := univ) id MeromorphicOn.id).coeff = fun _ => 1 := by
  funext z
  exact (hasDerivAt_id (x := z)).deriv

/-- `d(1/z) = -dz/z²`. -/
theorem d_inv_coeff :
    (MeromorphicOneForm.d (U := univ) (fun z => z⁻¹) invForm.meromorphicOn).coeff =
      fun z => -(z ^ 2)⁻¹ := by
  funext z
  exact deriv_inv

/-- Characterisation (exact forms have no residue), easiest instance: `d(1/z)` has residue `0`
at `0`. -/
theorem residue_d_inv :
    (MeromorphicOneForm.d (U := univ) (fun z => z⁻¹) invForm.meromorphicOn).residue 0 = 0 :=
  residue_eq_of_forall _ 0 0 fun r _ => by
    have h : (MeromorphicOneForm.d (U := univ) (fun z => z⁻¹) invForm.meromorphicOn).coeff =
        fun z => (-1) * (z - 0) ^ (-2 : ℤ) := by
      rw [d_inv_coeff]
      funext z
      simp
    rw [h, circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_zpow_of_ne (by decide : (-2 : ℤ) ≠ -1), mul_zero, mul_zero]

/-- Degenerate: `d` of a constant is the zero form. -/
theorem d_const_coeff (c : ℂ) :
    (MeromorphicOneForm.d (U := univ) (fun _ => c) (MeromorphicOn.const c)).coeff = fun _ => 0 := by
  funext z
  exact deriv_const z c

/-- Pulling `dz/z` back along `z ↦ z²` gives `2 dz/z` (the residue doubles). -/
theorem pullback_sq_invForm :
    (MeromorphicOneForm.pullback (U := univ) (fun z => z ^ 2) (fun z _ => by fun_prop)
      (mapsTo_univ _ _) invForm).coeff = fun z => 2 * z⁻¹ := by
  funext z
  have hd : deriv (fun z : ℂ => z ^ 2) z = 2 * z :=
    (hasDerivAt_pow 2 z).deriv.trans (by norm_num)
  show (z ^ 2)⁻¹ * deriv (fun z : ℂ => z ^ 2) z = 2 * z⁻¹
  rw [hd]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [sq, mul_inv, show z⁻¹ * z⁻¹ * (2 * z) = 2 * z⁻¹ * (z⁻¹ * z) by ring,
      inv_mul_cancel₀ hz, mul_one]

/-- Pulling `dz/z` back along `z ↦ z + 1` gives `dz/(z + 1)` (the coefficient is evaluated at
`w(z)`). -/
theorem pullback_add_one_invForm :
    (MeromorphicOneForm.pullback (U := univ) (fun z => z + 1) (fun z _ => by fun_prop)
      (mapsTo_univ _ _) invForm).coeff = fun z => (z + 1)⁻¹ := by
  funext z
  show (z + 1)⁻¹ * deriv (fun z : ℂ => z + 1) z = (z + 1)⁻¹
  rw [show deriv (fun z : ℂ => z + 1) z = 1 from ((hasDerivAt_id (x := z)).add_const 1).deriv,
    mul_one]

/-- Degenerate: the pullback of any form along a constant map is `0`, even when the constant is a
pole of the form. -/
theorem pullback_const_coeff (ω : MeromorphicOneForm univ) (c : ℂ) :
    (MeromorphicOneForm.pullback (U := univ) (fun _ => c) (fun _ _ => analyticAt_const)
      (mapsTo_univ _ _) ω).coeff = fun _ => 0 := by
  funext z
  show ω.coeff c * deriv (fun _ : ℂ => c) z = 0
  rw [deriv_const, mul_zero]

/-- A form on `ℂ` gives a form on the Riemann surface `ℂ` with its identity chart. -/
def ofComplex (ω : MeromorphicOneForm univ) : RiemannSurface.MeromorphicOneForm ℂ where
  localForm _ := ⟨ω.coeff, ω.meromorphicOn.mono_set (subset_univ _)⟩
  pullback_eq := by
    rintro ⟨e, he⟩ ⟨e', he'⟩
    rw [chartedSpaceSelf_atlas] at he he'
    subst he he'
    exact Eventually.of_forall fun z => by simp

theorem order_ofComplex (ω : MeromorphicOneForm univ) (P : ℂ) :
    (ofComplex ω).order P = meromorphicOrderAt ω.coeff P := rfl

theorem residue_ofComplex (ω : MeromorphicOneForm univ) (P : ℂ) :
    (ofComplex ω).residue P = ω.residue P := rfl

/-- Degenerate: every space charted over `ℂ` carries a meromorphic 1-form (the zero form). -/
theorem nonempty_form (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] :
    Nonempty (RiemannSurface.MeromorphicOneForm X) :=
  ⟨⟨fun _ => ⟨fun _ => 0, MeromorphicOn.const 0⟩,
    fun _ _ => Eventually.of_forall fun _ => by simp only [zero_mul]⟩⟩

/-- `ℂ` with the atlas `{z, z' = 2z}`. -/
def ScaledPlane : Type := ℂ

instance : TopologicalSpace ScaledPlane := inferInstanceAs (TopologicalSpace ℂ)

/-- `z ↦ 2z` as a homeomorphism. -/
noncomputable def scaleHomeo : ℂ ≃ₜ ℂ where
  toFun z := 2 * z
  invFun z := z / 2
  left_inv z := by ring
  right_inv z := by ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The chart `z` of `ScaledPlane`. -/
noncomputable def idChart : OpenPartialHomeomorph ScaledPlane ℂ :=
  (Homeomorph.refl ℂ).toOpenPartialHomeomorph

/-- The chart `z' = 2z` of `ScaledPlane`. -/
noncomputable def scaleChart : OpenPartialHomeomorph ScaledPlane ℂ :=
  scaleHomeo.toOpenPartialHomeomorph

noncomputable instance : ChartedSpace ℂ ScaledPlane where
  atlas := {idChart, scaleChart}
  chartAt _ := idChart
  mem_chart_source _ := mem_univ _
  chart_mem_atlas _ := Or.inl rfl

theorem idChart_mem : idChart ∈ atlas ℂ ScaledPlane := Or.inl rfl

theorem scaleChart_mem : scaleChart ∈ atlas ℂ ScaledPlane := Or.inr rfl

theorem idChart_ne_scaleChart : idChart ≠ scaleChart := by
  intro h
  have h1 : (idChart : ScaledPlane → ℂ) (1 : ℂ) = scaleChart (1 : ℂ) := by rw [h]
  change (1 : ℂ) = 2 * 1 at h1
  norm_num at h1

open Classical in
/-- The constant coefficient `1` in the chart `z`, `1/2` in the chart `z'`. -/
noncomputable def scaledCoeff (e : OpenPartialHomeomorph ScaledPlane ℂ) : ℂ :=
  if e = idChart then 1 else 1 / 2

theorem scaledCoeff_id : scaledCoeff idChart = 1 := if_pos rfl

theorem scaledCoeff_scale : scaledCoeff scaleChart = 1 / 2 := if_neg idChart_ne_scaleChart.symm

theorem trans_id_id : (idChart.symm.trans idChart : ℂ → ℂ) = fun z => z := rfl

theorem trans_scale_id : (scaleChart.symm.trans idChart : ℂ → ℂ) = fun z => z / 2 := rfl

theorem trans_id_scale : (idChart.symm.trans scaleChart : ℂ → ℂ) = fun z => 2 * z := rfl

theorem trans_scale_scale : (scaleChart.symm.trans scaleChart : ℂ → ℂ) = fun z => 2 * (z / 2) :=
  rfl

theorem deriv_div_two (z : ℂ) : deriv (fun z : ℂ => z / 2) z = 1 / 2 :=
  ((hasDerivAt_id (x := z)).div_const 2).deriv

theorem scaled_transition (e e' : OpenPartialHomeomorph ScaledPlane ℂ)
    (he : e ∈ atlas ℂ ScaledPlane) (he' : e' ∈ atlas ℂ ScaledPlane) (z : ℂ) :
    scaledCoeff e' = scaledCoeff e * deriv (e'.symm.trans e) z := by
  have d1 : deriv (fun z : ℂ => z) z = 1 := (hasDerivAt_id (x := z)).deriv
  have d3 : deriv (fun z : ℂ => 2 * z) z = 2 :=
    ((hasDerivAt_id (x := z)).const_mul 2).deriv.trans (mul_one 2)
  have d4 : deriv (fun z : ℂ => 2 * (z / 2)) z = 1 :=
    (((hasDerivAt_id (x := z)).div_const 2).const_mul 2).deriv.trans (by norm_num)
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · rw [trans_id_id, scaledCoeff_id, d1, mul_one]
  · rw [trans_scale_id, scaledCoeff_id, scaledCoeff_scale, deriv_div_two, one_mul]
  · rw [trans_id_scale, scaledCoeff_id, scaledCoeff_scale, d3]
    norm_num
  · rw [trans_scale_scale, scaledCoeff_scale, d4, mul_one]

/-- Instance: `dz` is `dz` in the chart `z` and `(1/2) dz'` in the chart `z' = 2z`; these glue to a
form on `ScaledPlane`. -/
theorem exists_form_dz_half_dz' : ∃ ω : RiemannSurface.MeromorphicOneForm ScaledPlane,
    (ω.localForm ⟨idChart, idChart_mem⟩).coeff = (fun _ => 1) ∧
      (ω.localForm ⟨scaleChart, scaleChart_mem⟩).coeff = fun _ => 1 / 2 := by
  refine ⟨⟨fun e => ⟨fun _ => scaledCoeff e.1, MeromorphicOn.const _⟩, ?_⟩, ?_, ?_⟩
  · rintro ⟨e, he⟩ ⟨e', he'⟩
    exact Eventually.of_forall fun z => scaled_transition e e' he he' _
  · funext _
    exact scaledCoeff_id
  · funext _
    exact scaledCoeff_scale

/-- Non-instance: `dz` in the chart `z` and `dz'` in the chart `z' = 2z` do not glue (forms, unlike
functions, transform with the derivative of the transition). -/
theorem not_exists_form_dz_dz' : ¬ ∃ ω : RiemannSurface.MeromorphicOneForm ScaledPlane,
    (ω.localForm ⟨idChart, idChart_mem⟩).coeff = (fun _ => 1) ∧
      (ω.localForm ⟨scaleChart, scaleChart_mem⟩).coeff = fun _ => 1 := by
  rintro ⟨ω, h1, h2⟩
  have h : (ω.localForm ⟨scaleChart, scaleChart_mem⟩).coeff
      =ᶠ[codiscreteWithin (scaleChart.symm.trans idChart).source]
      fun z => (ω.localForm ⟨idChart, idChart_mem⟩).coeff ((scaleChart.symm.trans idChart) z) *
        deriv (scaleChart.symm.trans idChart) z :=
    ω.pullback_eq ⟨idChart, idChart_mem⟩ ⟨scaleChart, scaleChart_mem⟩
  have hsrc : (scaleChart.symm.trans idChart).source = univ := by
    ext z
    exact ⟨fun _ => mem_univ z, fun _ => ⟨mem_univ _, mem_univ _⟩⟩
  rw [hsrc] at h
  exact not_eventually_codiscreteWithin_univ _ (fun z hz => by
    simp only [h1, h2, trans_scale_id, deriv_div_two] at hz
    norm_num at hz) h

/-- The order of `dz/z` on `ℂ` at `0` is `-1`, read in the chart. -/
theorem order_ofComplex_invForm : (ofComplex invForm).order 0 = ((-1 : ℤ) : WithTop ℤ) :=
  order_inv_zero

/-- Instance: `dz` on `ℂ` is of the first kind (order `0` everywhere). -/
theorem isFirstKind_dz : (ofComplex dzForm).IsFirstKind := fun P => by
  classical
  rw [order_ofComplex, show dzForm.coeff = fun _ => (1 : ℂ) from rfl, meromorphicOrderAt_const]
  simp

/-- Degenerate: the zero form on `ℂ` is of the first kind (order `⊤` everywhere). -/
theorem isFirstKind_zero :
    (ofComplex ⟨fun _ => 0, fun z _ => MeromorphicAt.const 0 z⟩).IsFirstKind := fun P => by
  classical
  change 0 ≤ meromorphicOrderAt (fun _ : ℂ => (0 : ℂ)) P
  rw [meromorphicOrderAt_const]
  simp

/-- Non-instance: `dz/z` on `ℂ` is not of the first kind (a pole at `0`). -/
theorem not_isFirstKind_invForm : ¬ (ofComplex invForm).IsFirstKind := fun h => by
  have h0 := h 0
  rw [order_ofComplex_invForm] at h0
  exact absurd (WithTop.coe_nonneg.mp h0) (by norm_num)

/-- The residue of `dz/z` on `ℂ` at `0` is `1`, read in the chart. -/
theorem residue_ofComplex_invForm : (ofComplex invForm).residue 0 = 1 :=
  residue_inv invForm rfl

/-- Instance: `dz/z²` on `ℂ` is of the second kind (a double pole at `0`, residue `0`). -/
theorem isSecondKind_invSqForm : (ofComplex invSqForm).IsSecondKind := fun P _ => by
  rw [residue_ofComplex]
  exact residue_zpow invSqForm (-2) (by decide) (by funext z; simp [invSqForm]) P

/-- Characterisation (first kind implies second kind), easiest instance: `dz` on `ℂ`. -/
theorem isSecondKind_dz : (ofComplex dzForm).IsSecondKind := fun P _ => by
  rw [residue_ofComplex]
  exact residue_zpow dzForm 0 (by decide) (by funext z; simp [dzForm]) P

/-- Non-instance: `dz/z` on `ℂ` is not of the second kind (residue `1` at its pole `0`). -/
theorem not_isSecondKind_invForm : ¬ (ofComplex invForm).IsSecondKind := fun h => by
  have h0 := h 0 (by
    rw [order_ofComplex_invForm]
    exact WithTop.coe_lt_coe.mpr (by norm_num))
  rw [residue_ofComplex_invForm] at h0
  exact one_ne_zero h0

/-- Instance: `dz/z` on `ℂ` is of the third kind. -/
theorem isThirdKind_invForm : (ofComplex invForm).IsThirdKind := not_isSecondKind_invForm

/-- Non-instance: `dz/z²` on `ℂ` has a pole but is not of the third kind. -/
theorem not_isThirdKind_invSqForm : ¬ (ofComplex invSqForm).IsThirdKind :=
  fun h => h isSecondKind_invSqForm

/-- Non-instance: `dz` on `ℂ` is not of the third kind. -/
theorem not_isThirdKind_dz : ¬ (ofComplex dzForm).IsThirdKind := fun h => h isSecondKind_dz

/-- For `U` open, two forms are the same form iff their coefficients agree on a punctured
neighbourhood of every point of `U`. -/
theorem sameForm_iff_of_isOpen {U : Set ℂ} (hU : IsOpen U) (ω η : MeromorphicOneForm U) :
    ω.SameForm η ↔ ∀ z ∈ U, ω.coeff =ᶠ[𝓝[≠] z] η.coeff := by
  constructor
  · intro h z hz
    have hmem : {w | ω.coeff w = η.coeff w} ∈ codiscreteWithin U := h
    have h1 := mem_codiscreteWithin.mp hmem z hz
    rw [disjoint_principal_right] at h1
    have hUz : U ∈ 𝓝[≠] z := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz)
    filter_upwards [h1, hUz] with w hw hwU
    by_contra hne
    exact hw ⟨hwU, hne⟩
  · intro h
    show {w | ω.coeff w = η.coeff w} ∈ codiscreteWithin U
    rw [mem_codiscreteWithin]
    intro z hz
    rw [disjoint_principal_right]
    filter_upwards [h z hz] with w hw
    exact fun hmem => hmem.2 hw

/-- ⸢The same form⸣ is an equivalence relation on the forms on `U`. -/
theorem sameForm_equivalence (U : Set ℂ) :
    Equivalence (MeromorphicOneForm.SameForm (U := U)) :=
  ⟨fun _ => Filter.EventuallyEq.refl _ _, fun h => Filter.EventuallyEq.symm h,
    fun h₁ h₂ => Filter.EventuallyEq.trans h₁ h₂⟩

/-- The order does not see the difference: for `U` open, related forms have the same order at
every point of `U`. -/
theorem order_eq_of_sameForm {U : Set ℂ} (hU : IsOpen U) {ω η : MeromorphicOneForm U}
    (h : ω.SameForm η) {z₀ : ℂ} (hz : z₀ ∈ U) : ω.order z₀ = η.order z₀ :=
  meromorphicOrderAt_congr ((sameForm_iff_of_isOpen hU ω η).mp h z₀ hz)

/-- The residue does not see the difference: for `U` open, related forms have the same residue
at every point of `U`. -/
theorem residue_eq_of_sameForm {U : Set ℂ} (hU : IsOpen U) {ω η : MeromorphicOneForm U}
    (h : ω.SameForm η) {z₀ : ℂ} (hz : z₀ ∈ U) : ω.residue z₀ = η.residue z₀ := by
  have h0 : {w | ω.coeff w = η.coeff w} ∈ 𝓝[≠] z₀ :=
    (sameForm_iff_of_isOpen hU ω η).mp h z₀ hz
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp h0
  have hev : (fun r : ℝ => (2 * π * Complex.I)⁻¹ * ∮ z in C(z₀, r), ω.coeff z) =ᶠ[𝓝[>] (0 : ℝ)]
      fun r : ℝ => (2 * π * Complex.I)⁻¹ * ∮ z in C(z₀, r), η.coeff z := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)]
      with r hr0 hr1
    have hr0' : (0 : ℝ) < r := hr0
    have hr1' : r < ε := hr1
    have hI : (∮ z in C(z₀, r), ω.coeff z) = ∮ z in C(z₀, r), η.coeff z :=
      circleIntegral.integral_congr hr0'.le fun w hw =>
        hball ⟨Metric.mem_ball.mpr ((Metric.mem_sphere.mp hw).trans_lt hr1'),
          fun hwz => hr0'.ne' ((Metric.mem_sphere.mp hw).symm.trans
            (by rw [hwz, dist_self] : dist w z₀ = 0))⟩
    simp only [hI]
  exact congrArg lim (Filter.map_congr hev)

/-- ⸢The same form⸣ is an equivalence relation on the forms on a charted space. -/
theorem surface_sameForm_equivalence (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] :
    Equivalence (RiemannSurface.MeromorphicOneForm.SameForm (X := X)) :=
  ⟨fun _ _ => Filter.EventuallyEq.refl _ _, fun h e => Filter.EventuallyEq.symm (h e),
    fun h₁ h₂ e => Filter.EventuallyEq.trans (h₁ e) (h₂ e)⟩

/-- On a charted space related forms have the same order at every point. -/
theorem surface_order_eq_of_sameForm {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {ω η : RiemannSurface.MeromorphicOneForm X} (h : ω.SameForm η) (P : X) :
    ω.order P = η.order P :=
  order_eq_of_sameForm (chartAt ℂ P).open_target (h ⟨chartAt ℂ P, chart_mem_atlas ℂ P⟩)
    (mem_chart_target ℂ P)

/-- On a charted space related forms have the same residue at every point. -/
theorem surface_residue_eq_of_sameForm {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {ω η : RiemannSurface.MeromorphicOneForm X} (h : ω.SameForm η) (P : X) :
    ω.residue P = η.residue P :=
  residue_eq_of_sameForm (chartAt ℂ P).open_target (h ⟨chartAt ℂ P, chart_mem_atlas ℂ P⟩)
    (mem_chart_target ℂ P)

/-- `z⁻¹` and its copy with the value `7` at `0` agree on a punctured neighbourhood of every
point. -/
theorem inv_eventuallyEq_update (z : ℂ) :
    (fun w : ℂ => w⁻¹) =ᶠ[𝓝[≠] z] Function.update (fun w : ℂ => w⁻¹) 0 7 := by
  have h0 : ({0}ᶜ : Set ℂ) ∈ 𝓝[≠] z := by
    by_cases hz : z = 0
    · rw [hz]
      exact self_mem_nhdsWithin
    · exact mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hz)
  filter_upwards [h0] with w hw
  have hw' : w ≠ 0 := hw
  simp [hw']

/-- The form `dz/z` on `ℂ` with the value `7` of its coefficient at the pole `0`. -/
noncomputable def invFormSeven : MeromorphicOneForm univ :=
  ⟨Function.update (fun z : ℂ => z⁻¹) 0 7, fun z _ =>
    ((MeromorphicAt.id z).inv : MeromorphicAt (fun w : ℂ => w⁻¹) z).congr
      (inv_eventuallyEq_update z)⟩

/-- Instance: `dz/z` and its copy with another value at the pole are the same form. -/
theorem invForm_sameForm_invFormSeven : invForm.SameForm invFormSeven :=
  (sameForm_iff_of_isOpen isOpen_univ invForm invFormSeven).mpr
    fun z _ => inv_eventuallyEq_update z

/-- Non-instance: they are not equal as terms (`=` is finer than ⸢the same form⸣). -/
theorem invForm_ne_invFormSeven : invForm ≠ invFormSeven := fun h => by
  have h0 := congrFun (congrArg MeromorphicOneForm.coeff h) 0
  simp [invForm, invFormSeven] at h0

/-- Non-instance: `dz` and the zero form are not the same form. -/
theorem not_sameForm_dz_zero :
    ¬ dzForm.SameForm (⟨fun _ => 0, MeromorphicOn.const 0⟩ : MeromorphicOneForm univ) := fun h =>
  not_eventually_codiscreteWithin_univ (fun _ => (1 : ℂ) = 0) (fun _ => one_ne_zero) h

/-- The copy has the order of `dz/z` at the pole, by `order_eq_of_sameForm`. -/
theorem order_invFormSeven : invFormSeven.order 0 = ((-1 : ℤ) : WithTop ℤ) := by
  rw [← order_eq_of_sameForm isOpen_univ invForm_sameForm_invFormSeven (mem_univ 0)]
  exact order_inv_zero

/-- Forms on `ℂ` that are the same form give the same form on the Riemann surface `ℂ`. -/
theorem ofComplex_sameForm {ω η : MeromorphicOneForm univ} (h : ω.SameForm η) :
    (ofComplex ω).SameForm (ofComplex η) := by
  rintro ⟨e, he⟩
  rw [chartedSpaceSelf_atlas] at he
  subst he
  exact h

/-- Instance and non-instance on the Riemann surface `ℂ`: `dz/z` and its copy are the same form
and are not equal. -/
theorem ofComplex_invForm_sameForm_ne :
    (ofComplex invForm).SameForm (ofComplex invFormSeven) ∧
      ofComplex invForm ≠ ofComplex invFormSeven := by
  refine ⟨ofComplex_sameForm invForm_sameForm_invFormSeven, fun h => ?_⟩
  have h0 := congrFun (congrArg (fun α : RiemannSurface.MeromorphicOneForm ℂ =>
    (α.localForm ⟨chartAt ℂ (0 : ℂ), chart_mem_atlas ℂ (0 : ℂ)⟩).coeff) h) 0
  simp [ofComplex, invForm, invFormSeven] at h0

end RiemannSurfaceDifferential.Sanity
