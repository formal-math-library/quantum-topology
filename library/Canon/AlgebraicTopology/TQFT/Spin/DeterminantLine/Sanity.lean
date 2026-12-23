import Canon.AlgebraicTopology.TQFT.Spin.DeterminantLine
import Canon.Geometry.Manifold.RiemannSurface.CovariantDerivative
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Complex

open Bundle CauchyRiemann ComplexConjugate ContinuousLinearMap
open scoped Manifold ContDiff TensorProduct Topology

noncomputable section

namespace DeterminantLineSanity

section DetLine

/-- Over a field every top exterior power `⋀^{dim V} V` is a line (`⋀⁰ V = K` when `V`
is infinite-dimensional). -/
theorem finrank_detLine_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V] :
    Module.finrank K (Module.detLine K V) = 1 := by
  by_cases h : Module.Finite K V
  · exact (exteriorPower.finrank_eq (R := K) (M := V) (n := Module.finrank K V)).trans
      (Nat.choose_self _)
  · show Module.finrank K (⋀[K]^(Module.finrank K V) V) = 1
    rw [Module.finrank_of_not_finite h]
    exact (exteriorPower.zeroEquiv K V).finrank_eq.trans (Module.finrank_self K)

/-- Characterisation: `det D = (det ker D)^* ⊗ det coker D` is a line for every linear map,
whatever the dimensions of `ker D` and `coker D`. Fails if a factor is `ker D` or `coker D` itself
rather than its top exterior power (the zero map `K² → K²` would give a 4-dimensional space).
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem finrank_detLine {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (D : V →ₗ[K] W) : Module.finrank K D.detLine = 1 := by
  have h₁ := finrank_detLine_one (K := K) (V := LinearMap.ker D)
  have h₂ := finrank_detLine_one (K := K) (V := W ⧸ LinearMap.range D)
  have := Module.finite_of_finrank_eq_succ h₁
  have := Module.finite_of_finrank_eq_succ h₂
  unfold LinearMap.detLine
  rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq, h₁, h₂]

/-- `L^{0,1} v = ½ (L v + i L(i v))`, the definition of `antilinearPart` unfolded. -/
theorem antilinearPart_apply {EM R : Type*} [NormedAddCommGroup EM] [NormedSpace ℂ EM]
    [NormedAddCommGroup R] [NormedSpace ℂ R] (L : EM →L[ℝ] R) (v : EM) :
    antilinearPart L v = (2 : ℂ)⁻¹ • (L v + Complex.I • L (Complex.I • v)) := rfl

/-- On `ℂ`, `dz` is complex-linear, so its `(0,1)`-part vanishes. Fails if
`antilinearPart` is the complex-linear part or the identity.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem antilinearPart_id : antilinearPart (ContinuousLinearMap.id ℝ ℂ) = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [antilinearPart, LinearMap.coe_mk, AddHom.coe_mk, smul_apply, add_apply, comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, zero_apply]
  linear_combination (2⁻¹ * v) * Complex.I_mul_I

/-- On `ℂ`, `dz̄` (conjugation) is its own `(0,1)`-part. Fails if `antilinearPart` is
the complex-linear part (which kills `dz̄`) or misses the factor `½`.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem antilinearPart_conj :
    antilinearPart (Complex.conjCLE : ℂ →L[ℝ] ℂ) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [antilinearPart, LinearMap.coe_mk, AddHom.coe_mk, smul_apply, add_apply, comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    smul_eq_mul, map_mul, Complex.conj_I]
  linear_combination (-(2⁻¹ * conj v)) * Complex.I_mul_I

/-- Characterisation (`mfderiv` is the chart derivative): on `ℂ`,
`∂̄_A s (v) = ½ (L v + i L(i v))` for `L = ds + ρ(A) s`. Fails if `∂̄_A` forgets the
`(0,1)`-projection or the coupling term.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem delBarCoupled_eq {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    (ρ : 𝔤 →L[ℝ] ℂ →L[ℂ] ℂ) (A : ℂ → ℂ →L[ℝ] 𝔤) (s : ℂ → ℂ) (x v : ℂ) :
    delBarCoupled 𝓘(ℝ, ℂ) ρ A s x v = 2⁻¹ * (fderiv ℝ s x v + ρ (A x v) (s x) +
      Complex.I * (fderiv ℝ s x (Complex.I * v) + ρ (A x (Complex.I * v)) (s x))) := by
  rw [delBarCoupled, ← mfderiv_eq_fderiv]; rfl

/-- Test (Wirtinger, trivial gauge field on `ℂ`): `∂̄ z = 0` and `∂̄ z̄ = dz̄`. Fails if `∂̄`
is the full derivative `d` or the `(1,0)`-part `∂`.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem delBarCoupled_id_conj (x v : ℂ) :
    delBarCoupled 𝓘(ℝ, ℂ) (0 : ℝ →L[ℝ] ℂ →L[ℂ] ℂ) (fun _ ↦ 0) id x v = 0 ∧
      delBarCoupled 𝓘(ℝ, ℂ) (0 : ℝ →L[ℝ] ℂ →L[ℂ] ℂ) (fun _ ↦ 0) (conj : ℂ → ℂ) x v = conj v := by
  have hd (f : ℂ →L[ℝ] ℂ) :
      delBarCoupled 𝓘(ℝ, ℂ) (0 : ℝ →L[ℝ] ℂ →L[ℂ] ℂ) (fun _ ↦ 0) f x = antilinearPart f := by
    rw [delBarCoupled, mfderiv_eq_fderiv, f.fderiv, comp_zero, comp_zero, add_zero]
  exact ⟨(congrArg (· v) (hd (ContinuousLinearMap.id ℝ ℂ))).trans
      (congrArg (· v) antilinearPart_id),
    (congrArg (· v) (hd Complex.conjCLE)).trans (congrArg (· v) antilinearPart_conj)⟩

/-- Characterisation (agreement with Canon's Wirtinger `∂̄`, `qt-not-wirtinger-derivatives`): on
`ℂ` at the trivial gauge field, whatever the representation `ρ`, `∂̄_0 s` at `x` is
`Complex.delBar s x = s_z̄ dz̄`. Fails if `delBarCoupled` is the `(1,0)`-part, the full
derivative, or misses the factor `½`.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem delBarCoupled_zero_eq_delBar {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    (ρ : 𝔤 →L[ℝ] ℂ →L[ℂ] ℂ) (s : ℂ → ℂ) (x v : ℂ) :
    delBarCoupled 𝓘(ℝ, ℂ) ρ (fun _ ↦ 0) s x v = Complex.delBar s x v := by
  have hL (w : ℂ) : fderiv ℝ s x w = w.re * fderiv ℝ s x 1 + w.im * fderiv ℝ s x Complex.I := by
    calc fderiv ℝ s x w = fderiv ℝ s x (w.re • (1 : ℂ) + w.im • Complex.I) := by
          congr 1; apply Complex.ext <;> simp
      _ = _ := by rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  rw [delBarCoupled_eq, hL v, hL (Complex.I * v)]
  simp only [Complex.delBar, Complex.wirtingerDerivConj, LinearMap.coe_comp, Function.comp_apply,
    AlgEquiv.toLinearMap_apply, Complex.conjAe_coe, LinearMap.mulLeft_apply, zero_apply,
    map_zero, add_zero]
  apply Complex.ext <;> simp <;> ring

/-- The action `t ↦ t • id` of `ℝ` on `ℂ`. -/
def scalarAction : ℝ →L[ℝ] ℂ →L[ℂ] ℂ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℂ ℂ)

/-- Test (coupling): for the gauge field `A = dx` acting by scalars, `∂̄_A 1 = A^{0,1} = ½ dz̄`.
Fails if the coupling term `ρ(A) s` is dropped (giving `0`) or not projected to `(0,1)` (giving
`dx`).
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem delBarCoupled_const (x v : ℂ) :
    delBarCoupled 𝓘(ℝ, ℂ) scalarAction (fun _ ↦ Complex.reCLM) (fun _ ↦ 1) x v =
      2⁻¹ * conj v := by
  rw [delBarCoupled_eq]
  congr 1
  apply Complex.ext <;> simp [scalarAction]

/-- `dz̄` is a smooth `(0,1)`-form on `ℂ`. Fails if `antilinearPart` is the `(1,0)`-part
(then `dz̄` is not its own projection).
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem const_conj_mem_zeroOneForms :
    (fun _ : ℂ ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ)) ∈ zeroOneForms 𝓘(ℝ, ℂ) ℂ ℂ := by
  refine ⟨fun _ ↦ antilinearPart_conj, ?_⟩
  have h : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun p : ℂ × ℂ ↦ Complex.conjCLE p.2) :=
    contMDiff_iff_contDiff.2 (Complex.conjCLE.contDiff.comp contDiff_snd)
  rw [modelWithCornersSelf_prod] at h
  exact h.comp contMDiff_tangentBundleModelSpaceHomeomorph

/-- Non-instance: the constant form `dz` is not a `(0,1)`-form on `ℂ`. Fails if `zeroOneForms`
drops the condition `b = b^{0,1}` (all smooth `1`-forms).
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem const_id_not_mem_zeroOneForms :
    (fun _ : ℂ ↦ ContinuousLinearMap.id ℝ ℂ) ∉ zeroOneForms 𝓘(ℝ, ℂ) ℂ ℂ := by
  rintro ⟨h, -⟩
  have h0 : antilinearPart (ContinuousLinearMap.id ℝ ℂ) = ContinuousLinearMap.id ℝ ℂ := h 0
  rw [antilinearPart_id] at h0
  have := congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T 1) h0
  simp at this

/-- The discontinuous real `1`-form `1_{z = 0} dx` on `ℂ`. -/
def indicatorForm (x : ℂ) : ℂ →L[ℝ] ℝ := (if x = 0 then (1 : ℝ) else 0) • Complex.reCLM

/-- Non-instance: the discontinuous `1`-form `1_{z = 0} dx` is not a gauge field. Fails if
`gaugeFields` drops smoothness (all `𝔤`-valued `1`-forms).
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem indicatorForm_not_mem_gaugeFields : indicatorForm ∉ gaugeFields 𝓘(ℝ, ℂ) ℂ ℝ := by
  intro h
  have h' : ContMDiff 𝓘(ℝ, ℂ).tangent 𝓘(ℝ, ℝ) ∞
      fun v : TangentBundle 𝓘(ℝ, ℂ) ℂ ↦ indicatorForm v.1 v.2 := h
  have hc : Continuous fun x : ℂ ↦ indicatorForm x 1 := by
    have := (h'.continuous.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous).comp
      (continuous_id.prodMk (continuous_const (y := (1 : ℂ))))
    exact this
  have ho : IsOpen ((fun x : ℂ ↦ indicatorForm x 1) ⁻¹' {y | y ≠ 0}) := isOpen_ne.preimage hc
  have hs : (fun x : ℂ ↦ indicatorForm x 1) ⁻¹' {y | y ≠ 0} = {0} := by
    ext x
    by_cases hx : x = 0 <;> simp [indicatorForm, hx]
  rw [hs] at ho
  exact not_isOpen_singleton (0 : ℂ) ho

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℂ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {𝔤 R : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤] [NormedAddCommGroup R] [NormedSpace ℂ R]

/-- Characterisation (gauge law for constant `g = u`): `ρ(A') = u⁻¹ ρ(A) u`. Fails under the
opposite convention `ρ(A') = g ρ(A) g⁻¹ + dg g⁻¹`, or with `A` and `A'` exchanged.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem map_gaugeField_of_const [IsManifold IM 1 M] {ρ : 𝔤 →L[ℝ] R →L[ℂ] R}
    {A A' : gaugeFields IM M 𝔤} (g : GaugeTransformation IM ρ A A') (u : R →L[ℂ] R)
    (hu : ∀ x, g.toFun x = u) (x : M) (v : EM) :
    ρ ((A' : M → EM →L[ℝ] 𝔤) x v) =
      (g.invFun x).comp ((ρ ((A : M → EM →L[ℝ] 𝔤) x v)).comp u) := by
  have h := g.map_gaugeField x v
  have hg : g.toFun = fun _ ↦ u := funext hu
  have h0 : (show R →L[ℂ] R from mfderiv IM 𝓘(ℝ, R →L[ℂ] R) g.toFun x v) = 0 := by
    rw [hg, mfderiv_const] <;> rfl
  rw [h0, comp_zero, add_zero, hu] at h
  exact h

/-- The constant gauge transformation `g = c · id` of `Y × ℂ²` at the trivial gauge
field (`c ≠ 0`). -/
def constGauge {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℝ, ℂ) 1 Y]
    (c : ℂ) (hc : c ≠ 0) :
    GaugeTransformation 𝓘(ℝ, ℂ) suTwoFundamental (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)) 0 where
  toFun _ := c • ContinuousLinearMap.id ℂ (Fin 2 → ℂ)
  invFun _ := c⁻¹ • ContinuousLinearMap.id ℂ (Fin 2 → ℂ)
  invFun_comp _ := ContinuousLinearMap.ext fun w ↦ by simp [smul_smul, hc]
  comp_invFun _ := ContinuousLinearMap.ext fun w ↦ by simp [smul_smul, hc]
  contMDiff_toFun := contMDiff_const
  contMDiff_invFun := contMDiff_const
  map_gaugeField _ _ := by
    simp <;> first | exact (comp_zero _).symm | exact (zero_comp _).symm

/-- Degenerate: the identity gauge transformation of the trivial `SU(2)` gauge field on `ℂ`. -/
def idGauge : GaugeTransformation 𝓘(ℝ, ℂ) suTwoFundamental
    (0 : gaugeFields 𝓘(ℝ, ℂ) ℂ (Fin 3 → ℝ)) 0 :=
  constGauge 1 one_ne_zero

/-- Degenerate: the identity is an `SU(2)` gauge transformation. Fails if `IsSUTwoGauge` asks
for a group not containing `1`.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem isSUTwoGauge_idGauge : IsSUTwoGauge idGauge := fun _ ↦
  ⟨1, one_mem _, ContinuousLinearMap.ext fun w ↦ by simp [idGauge, constGauge]⟩

/-- Non-instance: `g = i · id` is a `U(2)`-valued gauge transformation but not an `SU(2)` one
(`det = -1`). Fails if `IsSUTwoGauge` asks for `U(2)` (or `GL(2)`) instead of `SU(2)`.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem not_isSUTwoGauge_iGauge :
    ¬ IsSUTwoGauge (constGauge (Y := ℂ) Complex.I Complex.I_ne_zero) := by
  intro h
  obtain ⟨u, hu, hgu⟩ := h 0
  have h1 : Matrix.toLin' u = Complex.I • LinearMap.id :=
    LinearMap.ext fun w ↦ (DFunLike.congr_fun hgu w).symm
  have h2 : u = Complex.I • 1 := by
    rw [← LinearMap.toMatrix'_toLin' u, h1, map_smul, LinearMap.toMatrix'_id]
  have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp hu).2
  rw [h2, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, Complex.I_sq] at hdet
  norm_num at hdet

/-- The endomorphisms of `ℂ²`. -/
abbrev End2 : Type := (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)

/-- The projection of `ℂ²` onto the `i`-th coordinate line. -/
def coordProj (i : Fin 2) : End2 :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i).smulRight (Pi.single i 1)

/-- `coordProj i` keeps the `i`-th coordinate and kills the other. -/
theorem coordProj_apply (i : Fin 2) (w : Fin 2 → ℂ) (j : Fin 2) :
    coordProj i w j = if j = i then w i else 0 := by
  by_cases h : j = i
  · subst h; simp [coordProj]
  · simp [coordProj, h]

/-- The real-linear phase `z ↦ i Re z`. -/
def phaseCLM : ℂ →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp Complex.reCLM)

/-- `phaseCLM z = i Re z`. -/
theorem phaseCLM_apply (z : ℂ) : phaseCLM z = Complex.I * z.re := by
  simp [phaseCLM]

/-- `g(z) = diag(e^{i Re z}, e^{-i Re z})`. -/
def phaseGaugeFun (z : ℂ) : End2 :=
  Complex.exp (phaseCLM z) • coordProj 0 + Complex.exp (-phaseCLM z) • coordProj 1

/-- `g(z)⁻¹ = diag(e^{-i Re z}, e^{i Re z})`. -/
def phaseGaugeInv (z : ℂ) : End2 :=
  Complex.exp (-phaseCLM z) • coordProj 0 + Complex.exp (phaseCLM z) • coordProj 1

/-- The derivative of `g`, `dg(v) = i Re v · diag(e^{i Re z}, -e^{-i Re z})`. -/
theorem hasFDerivAt_phaseGaugeFun (z : ℂ) :
    HasFDerivAt phaseGaugeFun
      ((Complex.exp (phaseCLM z) • phaseCLM).smulRight (coordProj 0) +
        (Complex.exp (-phaseCLM z) • -phaseCLM).smulRight (coordProj 1)) z :=
  (phaseCLM.hasFDerivAt.cexp.smul_const (coordProj 0)).add
    (phaseCLM.hasFDerivAt.neg.cexp.smul_const (coordProj 1))

/-- `dg(v)` evaluated. -/
theorem fderiv_phaseGaugeFun_apply (z v : ℂ) :
    fderiv ℝ phaseGaugeFun z v = (Complex.exp (phaseCLM z) * phaseCLM v) • coordProj 0 +
      -((Complex.exp (-phaseCLM z) * phaseCLM v) • coordProj 1) := by
  rw [(hasFDerivAt_phaseGaugeFun z).fderiv]
  simp

/-- The constant real `1`-form `-2 dx · e₂` on `ℂ` with values in `su(2) ≅ ℝ³`. -/
def pureGaugeForm : ℂ →L[ℝ] (Fin 3 → ℝ) := Complex.reCLM.smulRight (Pi.single 2 (-2))

/-- The pure gauge field `A' = g⁻¹ dg`, the constant form `-2 dx · e₂`. -/
def pureGaugeField : gaugeFields 𝓘(ℝ, ℂ) ℂ (Fin 3 → ℝ) :=
  ⟨fun _ ↦ pureGaugeForm, by
    have h : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℂ × ℂ ↦ pureGaugeForm p.2) :=
      contMDiff_iff_contDiff.2 (pureGaugeForm.contDiff.comp contDiff_snd)
    rw [modelWithCornersSelf_prod] at h
    exact h.comp contMDiff_tangentBundleModelSpaceHomeomorph⟩

/-- Nondegenerate: the non-constant `SU(2)` gauge transformation
`g(z) = diag(e^{i Re z}, e^{-i Re z})` of the trivial bundle `ℂ × ℂ²` (fundamental
representation), carrying the trivial gauge field `A = 0` to the pure gauge field
`A' = g⁻¹ dg = -2 dx · e₂` (`ρ(A') = i dx · σ₃`). -/
def phaseGauge : GaugeTransformation 𝓘(ℝ, ℂ) suTwoFundamental
    (0 : gaugeFields 𝓘(ℝ, ℂ) ℂ (Fin 3 → ℝ)) pureGaugeField where
  toFun := phaseGaugeFun
  invFun := phaseGaugeInv
  invFun_comp _ := by
    ext w i; fin_cases i <;> simp [phaseGaugeFun, phaseGaugeInv, coordProj_apply, ← mul_assoc,
      ← Complex.exp_add]
  comp_invFun _ := by
    ext w i; fin_cases i <;> simp [phaseGaugeFun, phaseGaugeInv, coordProj_apply, ← mul_assoc,
      ← Complex.exp_add]
  contMDiff_toFun := contMDiff_iff_contDiff.2 <|
    (phaseCLM.contDiff.cexp.smul contDiff_const).add
      (phaseCLM.contDiff.neg.cexp.smul contDiff_const)
  contMDiff_invFun := contMDiff_iff_contDiff.2 <|
    (phaseCLM.contDiff.neg.cexp.smul contDiff_const).add
      (phaseCLM.contDiff.cexp.smul contDiff_const)
  map_gaugeField x v := by
    rw [mfderiv_eq_fderiv]
    erw [fderiv_phaseGaugeFun_apply]
    ext w i; fin_cases i <;>
      simp [pureGaugeField, pureGaugeForm, suTwoFundamental, phaseGaugeFun, phaseGaugeInv,
        coordProj_apply, phaseCLM_apply, dotProduct, ← mul_assoc, Complex.exp_neg] <;>
      left <;> field_simp [Complex.exp_ne_zero]

/-- Nondegenerate: `phaseGauge` is an `SU(2)` gauge transformation
(`diag(e^{i Re z}, e^{-i Re z})` is unitary of determinant `1`). Fails if `IsSUTwoGauge` asks
for constant transformations, or for a group not containing the diagonal phases.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem isSUTwoGauge_phaseGauge : IsSUTwoGauge phaseGauge := fun x ↦ by
  refine ⟨Matrix.diagonal ![Complex.exp (phaseCLM x), Complex.exp (-phaseCLM x)], ?_, ?_⟩
  · rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, ← Complex.exp_conj,
          phaseCLM_apply, ← Complex.exp_add]
    · simp [Matrix.det_diagonal, Fin.prod_univ_two, ← Complex.exp_add]
  · ext w i
    fin_cases i <;> simp [phaseGauge, phaseGaugeFun, coordProj_apply, Matrix.mulVec_diagonal]

/-- Nondegenerate: `phaseGauge` moves the gauge field, `g · 0 = g⁻¹ dg ≠ 0`. Fails if the gauge
law drops the term `g⁻¹ dg` (then only `A' = 0` is reachable from `A = 0`).
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem pureGaugeField_ne_zero : pureGaugeField ≠ 0 := fun h ↦ by
  have := congrArg
    (fun A : gaugeFields 𝓘(ℝ, ℂ) ℂ (Fin 3 → ℝ) ↦ (A : ℂ → ℂ →L[ℝ] (Fin 3 → ℝ)) 0 1 2) h
  simp [pureGaugeField, pureGaugeForm] at this

/-- Characterisation (`𝒜/𝒢` identifies gauge-equivalent fields): the trivial gauge field and the
pure gauge field `g⁻¹ dg` of the `SU(2)` gauge transformation `phaseGauge` have the same class.
Fails if `suTwoGaugeClasses` quotients by a finer relation (e.g. `A = A'`: `pureGaugeField ≠ 0`).
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem suTwoGaugeClasses_mk_zero_eq_mk_pureGaugeField :
    suTwoGaugeClasses.mk (0 : gaugeFields 𝓘(ℝ, ℂ) ℂ (Fin 3 → ℝ)) =
      suTwoGaugeClasses.mk pureGaugeField :=
  Quot.sound ⟨phaseGauge, isSUTwoGauge_phaseGauge⟩

/-- `suTwoFundamental` is a Lie algebra map from `(ℝ³, ×)`, `ρ(e₂) = [ρ e₀, ρ e₁]`
(`e₀ × e₁ = e₂`). Fails for `ξ ↦ +(i/2) Σ ξ_k σ_k` (an anti-homomorphism) or a wrong scale.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem suTwoFundamental_bracket (v : Fin 2 → ℂ) :
    suTwoFundamental (Pi.single 2 1) v = suTwoFundamental (Pi.single 0 1)
      (suTwoFundamental (Pi.single 1 1) v) -
        suTwoFundamental (Pi.single 1 1) (suTwoFundamental (Pi.single 0 1) v) := by
  ext i; fin_cases i <;> apply Complex.ext <;>
    simp [suTwoFundamental, Matrix.mulVec, dotProduct] <;> ring

/-- Characterisation: the determinant line bundle is a line at every gauge field. Fails if the
fibre is `ker ∂̄_A` (or `coker`) rather than `det ∂̄_A`.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem finrank_detLineBundle [IsManifold IM 1 M] [CompactSpace M] (ρ : 𝔤 →L[ℝ] R →L[ℂ] R)
    (A : gaugeFields IM M 𝔤) : Module.finrank ℂ (detLineBundle IM ρ A) = 1 :=
  finrank_detLine _

/-- `det e` of an isomorphism acting as the identity is the identity. -/
theorem detLineCongr_of_forall_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] V) (he : ∀ v, e v = v) : Module.detLineCongr e = LinearEquiv.refl K _ := by
  obtain rfl : e = LinearEquiv.refl K V := LinearEquiv.ext he
  refine LinearEquiv.ext fun (x : ⋀[K]^(Module.finrank K V) V) ↦ Subtype.ext ?_
  change ExteriorAlgebra.map (LinearEquiv.refl K V).toLinearMap (x : ExteriorAlgebra K V) = x
  rw [LinearEquiv.refl_toLinearMap, ExteriorAlgebra.map_id, AlgHom.id_apply]

/-- `det e` respects composition. -/
theorem detLineCongr_trans {K V V' V'' : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] [AddCommGroup V''] [Module K V''] (e : V ≃ₗ[K] V')
    (e' : V' ≃ₗ[K] V'') :
    Module.detLineCongr (e.trans e') = (Module.detLineCongr e).trans (Module.detLineCongr e') := by
  refine LinearEquiv.ext fun (x : ⋀[K]^(Module.finrank K V) V) ↦ Subtype.ext ?_
  change ExteriorAlgebra.map (e.trans e').toLinearMap (x : ExteriorAlgebra K V) =
    ExteriorAlgebra.map e'.toLinearMap (ExteriorAlgebra.map e.toLinearMap x)
  rw [LinearEquiv.coe_trans, ← ExteriorAlgebra.map_comp_map]
  rfl

/-- `det D ≃ det D` induced by isomorphisms acting as the identity is the identity. -/
theorem linearMap_detLineCongr_of_forall_eq {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] {D : V →ₗ[K] W} (e : V ≃ₗ[K] V) (f : W ≃ₗ[K] W)
    (h : D ∘ₗ e.toLinearMap = f.toLinearMap ∘ₗ D) (he : ∀ v, e v = v) (hf : ∀ w, f w = w) :
    LinearMap.detLineCongr e f h = LinearEquiv.refl K _ := by
  obtain rfl : e = LinearEquiv.refl K V := LinearEquiv.ext he
  obtain rfl : f = LinearEquiv.refl K W := LinearEquiv.ext hf
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun φ y ↦ ?_)
  simp only [LinearMap.detLineCongr, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply]
  rw [detLineCongr_of_forall_eq _ fun v ↦ Subtype.ext rfl,
    detLineCongr_of_forall_eq _ fun x ↦ Submodule.Quotient.induction_on _ x fun _ ↦ rfl]
  rfl

/-- `det D ≃ det D''` induced by composite isomorphisms is the composite. -/
theorem linearMap_detLineCongr_trans {K V W V' W' V'' W'' : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup V'] [Module K V'] [AddCommGroup W']
    [Module K W'] [AddCommGroup V''] [Module K V''] [AddCommGroup W''] [Module K W'']
    {D : V →ₗ[K] W} {D' : V' →ₗ[K] W'} {D'' : V'' →ₗ[K] W''} (e : V ≃ₗ[K] V') (f : W ≃ₗ[K] W')
    (h : D' ∘ₗ e.toLinearMap = f.toLinearMap ∘ₗ D) (e' : V' ≃ₗ[K] V'') (f' : W' ≃ₗ[K] W'')
    (h' : D'' ∘ₗ e'.toLinearMap = f'.toLinearMap ∘ₗ D') (e'' : V ≃ₗ[K] V'') (f'' : W ≃ₗ[K] W'')
    (h'' : D'' ∘ₗ e''.toLinearMap = f''.toLinearMap ∘ₗ D) (he : ∀ v, e'' v = e' (e v))
    (hf : ∀ w, f'' w = f' (f w)) :
    LinearMap.detLineCongr e'' f'' h'' =
      (LinearMap.detLineCongr e f h).trans (LinearMap.detLineCongr e' f' h') := by
  obtain rfl : e'' = e.trans e' := LinearEquiv.ext he
  obtain rfl : f'' = f.trans f' := LinearEquiv.ext hf
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun φ y ↦ ?_)
  simp only [LinearMap.detLineCongr, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul]
  congr 1
  · refine LinearMap.ext fun z ↦ ?_
    simp only [LinearEquiv.dualMap_apply]
    rw [← LinearEquiv.trans_apply, ← detLineCongr_trans]
    congr 2
  · rw [← LinearEquiv.trans_apply, ← detLineCongr_trans]
    congr 2
    exact LinearEquiv.ext fun x ↦ Submodule.Quotient.induction_on _ x fun _ ↦ rfl

/-- Characterisation (descent, identity): a gauge transformation `g = id` from `A` to `A`
induces the identity of `det ∂̄_A`. Fails if the isomorphism along `g` is not induced by the action
`s ↦ g⁻¹ s` (e.g. a nonzero rescaling of the line).
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem detLineBundleEquiv_of_invFun_eq_id [IsManifold IM 1 M] [CompactSpace M]
    {ρ : 𝔤 →L[ℝ] R →L[ℂ] R} {A : gaugeFields IM M 𝔤} (g : GaugeTransformation IM ρ A A)
    (hg : ∀ x, g.invFun x = ContinuousLinearMap.id ℂ R) :
    g.detLineBundleEquiv = LinearEquiv.refl ℂ (detLineBundle IM ρ A) := by
  unfold GaugeTransformation.detLineBundleEquiv
  exact linearMap_detLineCongr_of_forall_eq _ _ _
    (fun s ↦ Subtype.ext (Subtype.ext (funext fun x ↦ by
      simp [GaugeTransformation.sectionsEquiv, hg])))
    (fun b ↦ Subtype.ext (funext fun x ↦ ContinuousLinearMap.ext fun v ↦ by
      simp [GaugeTransformation.formsEquiv, hg]))

/-- Characterisation (descent, composition): for gauge transformations `g : A → A'`,
`h : A' → A''` and `k = g h : A → A''` (so `k⁻¹ = h⁻¹ g⁻¹`), the isomorphism along `k` is the
composite of those along `g` and `h`. Fails if the isomorphism along `g` ignores `g`, or uses `g`
where the gauge law asks for `g⁻¹`.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem detLineBundleEquiv_trans [IsManifold IM 1 M] [CompactSpace M]
    {ρ : 𝔤 →L[ℝ] R →L[ℂ] R} {A A' A'' : gaugeFields IM M 𝔤} (g : GaugeTransformation IM ρ A A')
    (h : GaugeTransformation IM ρ A' A'') (k : GaugeTransformation IM ρ A A'')
    (hk : ∀ x, k.invFun x = (h.invFun x).comp (g.invFun x)) :
    k.detLineBundleEquiv = g.detLineBundleEquiv.trans h.detLineBundleEquiv := by
  unfold GaugeTransformation.detLineBundleEquiv
  exact linearMap_detLineCongr_trans _ _ _ _ _ _ _ _ _
    (fun s ↦ Subtype.ext (Subtype.ext (funext fun x ↦ by
      simp [GaugeTransformation.sectionsEquiv, hk])))
    (fun b ↦ Subtype.ext (funext fun x ↦ ContinuousLinearMap.ext fun v ↦ by
      simp [GaugeTransformation.formsEquiv, hk]))

section Kernel

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  [IsManifold 𝓘(ℝ, ℂ) 1 Y] {𝔤 R : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
  [NormedAddCommGroup R] [NormedSpace ℂ R]

omit [IsManifold 𝓘(ℂ) 1 Y] [IsManifold 𝓘(ℝ, ℂ) 1 Y] in
/-- A real-smooth section with vanishing `∂̄` (trivial gauge field) is holomorphic. -/
theorem mdifferentiable_of_delBarCoupled_eq_zero (ρ : 𝔤 →L[ℝ] R →L[ℂ] R) {s : Y → R}
    (hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, R) ∞ s)
    (h : ∀ x, delBarCoupled 𝓘(ℝ, ℂ) ρ (fun _ ↦ 0) s x = 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, R) s := fun x ↦ by
  have hsx := (hs.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  set L : ℂ →L[ℝ] R := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, R) s x
  have hx : antilinearPart L = 0 := by
    have := h x
    simp only [delBarCoupled, comp_zero] at this
    change antilinearPart (L + 0) = 0 at this
    rwa [add_zero] at this
  have hL (v : ℂ) : L v + Complex.I • L (Complex.I • v) = 0 := by
    have := congrArg (fun T : ℂ →L[ℝ] R ↦ (2 : ℂ) • T v) hx
    simpa [antilinearPart, smul_smul] using this
  have hLI (v : ℂ) : L (Complex.I • v) = Complex.I • L v := by
    have := congrArg (fun w ↦ (-Complex.I) • w) (hL v)
    simp only [smul_add, smul_smul, smul_zero, neg_mul, Complex.I_mul_I, neg_neg,
      one_smul] at this
    rw [← sub_eq_zero, ← this]
    module
  have hLc : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (L 1)).restrictScalars ℝ = L := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have hw : w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • (Complex.I • (1 : ℂ)) := by
      apply Complex.ext <;> simp
    simp only [coe_restrictScalars', smulRight_apply]
    conv_rhs => rw [hw, map_add, map_smul, map_smul, hLI]
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
    congr 1
    apply Complex.ext <;> simp
  have hd : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, R) x s) L
      (extChartAt 𝓘(ℝ, ℂ) x x) := by
    have := hsx.2
    rw [ModelWithCorners.Boundaryless.range_eq_univ] at this
    exact hasFDerivWithinAt_univ.1 this
  rw [mdifferentiableAt_iff, ModelWithCorners.Boundaryless.range_eq_univ,
    differentiableWithinAt_univ]
  exact ⟨hsx.1, (hasFDerivAt_of_restrictScalars ℝ hd hLc).differentiableAt⟩

/-- At the trivial gauge field the kernel of `∂̄` is the constants `R` (Liouville). -/
theorem finrank_ker_operator_zero [CompactSpace Y] [ConnectedSpace Y] (ρ : 𝔤 →L[ℝ] R →L[ℂ] R) :
    Module.finrank ℂ (LinearMap.ker (operator 𝓘(ℝ, ℂ) ρ (0 : gaugeFields 𝓘(ℝ, ℂ) Y 𝔤))) =
      Module.finrank ℂ R := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  let ev : LinearMap.ker (operator 𝓘(ℝ, ℂ) ρ (0 : gaugeFields 𝓘(ℝ, ℂ) Y 𝔤)) →ₗ[ℂ] R :=
    LinearMap.proj y₀ ∘ₗ (smoothSections 𝓘(ℝ, ℂ) Y R).subtype ∘ₗ Submodule.subtype _ ∘ₗ
      Submodule.subtype _
  have hconst (r : R) : delBarLinear 𝓘(ℝ, ℂ) ρ ((0 : gaugeFields 𝓘(ℝ, ℂ) Y 𝔤) : Y → ℂ →L[ℝ] 𝔤)
      ⟨fun _ ↦ r, contMDiff_const⟩ = 0 := by
    funext x
    change antilinearPart _ = 0
    rw [show (show ℂ →L[ℝ] R from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, R) (fun _ : Y ↦ r) x) = 0 from
      mfderiv_const]
    simp
  refine (LinearEquiv.ofBijective ev ⟨fun s t hst ↦ ?_, fun r ↦ ?_⟩).finrank_eq
  ·
    have hhol (u : LinearMap.ker (operator 𝓘(ℝ, ℂ) ρ (0 : gaugeFields 𝓘(ℝ, ℂ) Y 𝔤))) (x : Y) :
        (u : Y → R) x = (u : Y → R) y₀ := by
      have hu := congrArg Subtype.val (LinearMap.mem_ker.mp u.2)
      refine MDifferentiable.apply_eq_of_compactSpace (I := 𝓘(ℂ))
        (mdifferentiable_of_delBarCoupled_eq_zero ρ u.1.1.2 fun x ↦ congrFun hu x) x y₀
    refine Subtype.ext (Subtype.ext (Subtype.ext (funext fun x ↦ ?_)))
    rw [hhol s x, hhol t x]
    exact hst
  · refine ⟨⟨⟨⟨fun _ ↦ r, contMDiff_const⟩, ?_⟩, ?_⟩, rfl⟩
    · change delBarLinear _ _ _ _ ∈ zeroOneForms 𝓘(ℝ, ℂ) Y R
      rw [hconst]
      exact zero_mem _
    · exact LinearMap.mem_ker.mpr (Subtype.ext (hconst r))

end Kernel

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  [IsManifold 𝓘(ℝ, ℂ) 1 Y] [CompactSpace Y]

/-- On a compact connected Riemann surface, `ker ∂̄_0` in the fundamental representation
is the constant sections `ℂ²`, of dimension `2`. Fails if `∂̄` drops the `(0,1)`-projection (then
only constants survive in every representation, but `operator` is not the Cauchy–Riemann one) or
if the `SU(2)` representation space is not `ℂ²`.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem finrank_ker_operator_suTwoFundamental [ConnectedSpace Y] :
    Module.finrank ℂ (LinearMap.ker (operator 𝓘(ℝ, ℂ) suTwoFundamental
      (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)))) = 2 := by
  rw [finrank_ker_operator_zero, Module.finrank_fin_fun]

/-- Through the operator of `suTwoDetLineBundle`: on a compact connected
Riemann surface, `ker ∂̄_0` of `suTwoOperator` is the constant sections `ℂ²`, of dimension `2`
(Liouville). Fails if the `SU(2)` `(b, c)` system is in another representation (e.g. the adjoint
on `ℂ³`, dimension `3`).
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem finrank_ker_suTwoOperator_zero [ConnectedSpace Y] :
    Module.finrank ℂ (LinearMap.ker
      (suTwoOperator (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)))) = 2 :=
  (finrank_ker_operator_zero _).trans (Module.finrank_fin_fun ℂ)

/-- Characterisation: the fundamental `SU(2)` determinant line bundle is a line at every gauge
field, `dim det ∂̄_A = 1`. Fails if `suTwoDetLineBundle` is `ker ∂̄_A`, `coker ∂̄_A`, or their
tensor product without the top exterior powers.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem finrank_suTwoDetLineBundle (A : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)) :
    Module.finrank ℂ (suTwoDetLineBundle A) = 1 :=
  finrank_detLine _

end DetLine

section SOThree

/-- Characterisation: `soThreeAdjoint` is a Lie algebra map from `(ℝ³, ×)` (the Jacobi identity
`ρ(ξ × η) = [ρ ξ, ρ η]`). Fails for `ρ(ξ) = 2 ξ × ·` or `ρ(ξ) = -ξ × ·`.
Catalogue: qt-con-fundamental-determinant-line-bundle-over-a-g-for-so-3-on-a-b. -/
theorem soThreeAdjoint_bracket (ξ η : Fin 3 → ℝ) (v : Fin 3 → ℂ) :
    soThreeAdjoint (crossProduct ξ η) v =
      soThreeAdjoint ξ (soThreeAdjoint η v) - soThreeAdjoint η (soThreeAdjoint ξ v) := by
  ext i; fin_cases i <;> simp [soThreeAdjoint, cross_apply] <;> ring

/-- Test (the anomaly is four times the `SU(2)` one, at the level of the trace form):
`tr (ρ_ad e₀)² = -2 = 4 · tr (ρ_f e₀)²`. Fails under a change of normalisation of either
representation (`2 ξ × ·`, or `ξ ↦ -i Σ ξ_k σ_k`).
Catalogue: qt-con-fundamental-determinant-line-bundle-over-a-g-for-so-3-on-a-b. -/
theorem trace_soThreeAdjoint_sq_eq_four_mul :
    ∑ i : Fin 3, soThreeAdjoint (Pi.single 0 1) (soThreeAdjoint (Pi.single 0 1) (Pi.single i 1)) i =
      4 * ∑ i : Fin 2,
        suTwoFundamental (Pi.single 0 1) (suTwoFundamental (Pi.single 0 1) (Pi.single i 1)) i := by
  apply Complex.ext <;> simp [Fin.sum_univ_three, Fin.sum_univ_two, soThreeAdjoint, cross_apply,
    suTwoFundamental, Matrix.mulVec, dotProduct, Pi.single_apply] <;> norm_num

/-- The trace-level shadow of the anomaly of the spin variant: `½ tr (ρ_ad ξ)² = 2 tr (ρ_f ξ)²`
for every `ξ`, the factor `4` of the adjoint pair halved by the Pfaffian. Fails under a change of
normalisation of either representation (`2 ξ × ·`, or `ξ ↦ -i Σ ξ_k σ_k`).
Catalogue: qt-con-spin-structure-variant-of-the-so-3-determinant-line-bundle. -/
theorem half_trace_soThreeAdjoint_sq_eq_two_mul (ξ : Fin 3 → ℝ) :
    (2 : ℂ)⁻¹ * ∑ i : Fin 3, soThreeAdjoint ξ (soThreeAdjoint ξ (Pi.single i 1)) i =
      2 * ∑ i : Fin 2, suTwoFundamental ξ (suTwoFundamental ξ (Pi.single i 1)) i := by
  apply Complex.ext <;> simp [Fin.sum_univ_three, Fin.sum_univ_two, soThreeAdjoint, cross_apply,
    suTwoFundamental, Matrix.mulVec, dotProduct, Pi.single_apply] <;> ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  [IsManifold 𝓘(ℝ, ℂ) 1 Y] [CompactSpace Y]

/-- On a compact connected Riemann surface, `ker ∂̄_0` in the complexified adjoint
representation is the constant sections `ℂ³`, of dimension `3` (against `2` for `SU(2)`). Fails
if `(b, c)` are in the `SU(2)` fundamental representation instead of the adjoint.
Catalogue: qt-con-fundamental-determinant-line-bundle-over-a-g-for-so-3-on-a-b. -/
theorem finrank_ker_operator_soThreeAdjoint [ConnectedSpace Y] :
    Module.finrank ℂ (LinearMap.ker (operator 𝓘(ℝ, ℂ) soThreeAdjoint
      (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)))) = 3 := by
  rw [finrank_ker_operator_zero, Module.finrank_fin_fun]

/-- Test (through the operator of `soThreeDetLineBundle`): on a compact connected Riemann
surface, `ker ∂̄_0` of `soThreeOperator` is the constant sections `ℂ³`, of dimension `3`. Fails if
`soThreeDetLineBundle`'s `(b, c)` system is in the `SU(2)` fundamental representation on `ℂ²`
(dimension `2`) instead of the adjoint.
Catalogue: qt-con-fundamental-determinant-line-bundle-over-a-g-for-so-3-on-a-b. -/
theorem finrank_ker_soThreeOperator_zero [ConnectedSpace Y] :
    Module.finrank ℂ (LinearMap.ker
      (soThreeOperator (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)))) = 3 :=
  (finrank_ker_operator_zero _).trans (Module.finrank_fin_fun ℂ)

/-- Characterisation: the fundamental `SO(3)` line bundle is a line at every gauge field,
`dim det ∂̄_A = 1`. Fails if `soThreeDetLineBundle` is `ker ∂̄_A`, `coker ∂̄_A`, or their tensor
product without the top exterior powers.
Catalogue: qt-con-fundamental-determinant-line-bundle-over-a-g-for-so-3-on-a-b. -/
theorem finrank_soThreeDetLineBundle (A : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)) :
    Module.finrank ℂ (soThreeDetLineBundle A) = 1 :=
  finrank_detLine _

end SOThree

section Spinor

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  (L : Y → Type*) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
  [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
  [VectorBundle ℂ ℂ L] [ContMDiffVectorBundle 1 ℂ L 𝓘(ℂ)]
  {𝔤 R : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤] [NormedAddCommGroup R] [NormedSpace ℂ R]

/-- Characterisation: a spin-1/2 field `w ∈ Hom(L, R)` is determined by its reading
`ℓ ↦ w_{π ℓ} ℓ` on `L`. Fails if the fibre variable is forgotten (e.g. `w` evaluated on the zero
section, which sends every `w` to `0`).
Catalogue: qt-con-spin-structure-variant-of-the-so-3-determinant-line-bundle. -/
theorem spinorEval_injective : Function.Injective (spinorEval (R := R) L) :=
  fun _ _ h ↦ funext fun x ↦ LinearMap.ext fun l ↦ congrFun h ⟨x, l⟩

set_option maxSynthPendingDepth 3 in
/-- Characterisation: the line of a single real spin-1/2 adjoint field is a line at every gauge
field (on the empty surface `(det 0)^* = ℂ`). Fails if it is `(ker ∂̄_A)^*` rather than
`(det ker ∂̄_A)^*`.
Catalogue: qt-con-spin-structure-variant-of-the-so-3-determinant-line-bundle. -/
theorem finrank_soThreePfaffianLine [IsManifold 𝓘(ℝ, ℂ) 1 Y] [CompactSpace Y]
    [IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 (TotalSpace ℂ L)] (σ : SpinBundle L)
    (A : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)) :
    Module.finrank ℂ (soThreePfaffianLine L σ A) = 1 := by
  have h := finrank_detLine_one (K := ℂ) (V := ↥(spinorKernel L soThreeAdjoint A))
  have := Module.finite_of_finrank_eq_succ h
  exact Subspace.dual_finrank_eq.trans h

end Spinor

section TrivialLine

/-- The trivial line bundle `ℂ × ℂ → ℂ`. -/
abbrev trivialLine : ℂ → Type := Bundle.Trivial ℂ ℂ

/-- A function on the total space of `trivialLine`, smooth in the coordinates `(x, l)`. -/
theorem contMDiff_trivialLine {f : TotalSpace ℂ trivialLine → ℂ}
    (hf : ContDiff ℝ ∞ fun q : ℂ × ℂ ↦ f ⟨q.1, q.2⟩) :
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ f := fun ℓ ↦ by
  rw [contMDiffAt_iff, ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ]
  exact ⟨(hf.continuous.comp (Trivial.homeomorphProd ℂ ℂ).continuous).continuousAt,
    hf.contDiffAt⟩

/-- The derivative on the total space of `trivialLine` in the coordinates `(x, l)`. -/
theorem mfderiv_trivialLine {f : TotalSpace ℂ trivialLine → ℂ} {f' : ℂ × ℂ →L[ℝ] ℂ}
    (ℓ : TotalSpace ℂ trivialLine) (hc : Continuous fun q : ℂ × ℂ ↦ f ⟨q.1, q.2⟩)
    (hf : HasFDerivAt (fun q : ℂ × ℂ ↦ f ⟨q.1, q.2⟩) f' (ℓ.proj, ℓ.2)) :
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) f ℓ = f' := by
  refine HasMFDerivAt.mfderiv ⟨(hc.comp (Trivial.homeomorphProd ℂ ℂ).continuous).continuousAt, ?_⟩
  rw [ModelWithCorners.Boundaryless.range_eq_univ]
  exact hasFDerivWithinAt_univ.2 hf

/-- The spin-1/2 field `w x = x • id` on `trivialLine`. -/
def holSpinor : ∀ x, trivialLine x →ₗ[ℂ] ℂ := fun x ↦ (x • LinearMap.id : ℂ →ₗ[ℂ] ℂ)

/-- The spin-1/2 field `w x = x̄ • id` on `trivialLine`. -/
def conjSpinor : ∀ x, trivialLine x →ₗ[ℂ] ℂ := fun x ↦ (conj x • LinearMap.id : ℂ →ₗ[ℂ] ℂ)

/-- The spin-1/2 field `w x = id` on `trivialLine`. -/
def idSpinor : ∀ x, trivialLine x →ₗ[ℂ] ℂ := fun _ ↦ (LinearMap.id : ℂ →ₗ[ℂ] ℂ)

/-- `holSpinor` is smooth. -/
theorem holSpinor_mem : holSpinor ∈ spinorSections ℂ trivialLine :=
  contMDiff_trivialLine (contDiff_fst.mul contDiff_snd)

/-- `conjSpinor` is smooth. -/
theorem conjSpinor_mem : conjSpinor ∈ spinorSections ℂ trivialLine :=
  contMDiff_trivialLine ((Complex.conjCLE.contDiff.comp contDiff_fst).mul contDiff_snd)

/-- `idSpinor` is smooth. -/
theorem idSpinor_mem : idSpinor ∈ spinorSections ℂ trivialLine :=
  contMDiff_trivialLine contDiff_snd

/-- At the trivial gauge field, `∂̄_0 w` is the `(0,1)`-part of `d(spinorEval w)`. -/
theorem spinorDelBar_zero_apply {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    (ρ : 𝔤 →L[ℝ] ℂ →L[ℂ] ℂ) (w : spinorSections ℂ trivialLine) (ℓ : TotalSpace ℂ trivialLine) :
    spinorDelBar trivialLine ρ (fun _ ↦ 0) w ℓ =
      antilinearPart (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (spinorEval trivialLine w.1) ℓ) := by
  show antilinearPart (_ + ((apply ℂ ℂ _).restrictScalars ℝ).comp
    (ρ.comp ((0 : ℂ →L[ℝ] 𝔤).comp _))) = _
  rw [zero_comp, comp_zero, comp_zero]
  exact congrArg antilinearPart (add_zero _)

/-- On the trivial line bundle over `ℂ` at the trivial gauge field, `∂̄` kills the
fibrewise-linear, holomorphic field `w x = x • id` (`ℓ ↦ x l`). Fails if `∂̄` is the full
derivative or the `(1,0)`-part on `L`.
Catalogue: qt-con-spin-structure-variant-of-the-so-3-determinant-line-bundle. -/
theorem spinorDelBar_holSpinor {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    (ρ : 𝔤 →L[ℝ] ℂ →L[ℂ] ℂ) :
    spinorDelBar trivialLine ρ (fun _ ↦ 0) ⟨holSpinor, holSpinor_mem⟩ = 0 := by
  funext ℓ
  rw [spinorDelBar_zero_apply, mfderiv_trivialLine ℓ (continuous_fst.mul continuous_snd)
    (hasFDerivAt_fst.mul hasFDerivAt_snd)]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [antilinearPart]
  linear_combination (2⁻¹ * (ℓ.proj * v.2) + 2⁻¹ * (ℓ.snd * v.1)) * Complex.I_mul_I

/-- On the trivial line bundle over `ℂ` at the trivial gauge field, `∂̄` does not kill
the antiholomorphic field `w x = x̄ • id`. Fails if `spinorDelBar` is the zero operator or forgets
the fibre variable.
Catalogue: qt-con-spin-structure-variant-of-the-so-3-determinant-line-bundle. -/
theorem spinorDelBar_conjSpinor_ne_zero {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    (ρ : 𝔤 →L[ℝ] ℂ →L[ℂ] ℂ) :
    spinorDelBar trivialLine ρ (fun _ ↦ 0) ⟨conjSpinor, conjSpinor_mem⟩ ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun b ↦ b ⟨0, (1 : ℂ)⟩ (1, 0)) h
  simp only [Pi.zero_apply, zero_apply] at h1
  rw [spinorDelBar_zero_apply, mfderiv_trivialLine _
    ((Complex.continuous_conj.comp continuous_fst).mul continuous_snd)
    (((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp _ hasFDerivAt_fst).mul hasFDerivAt_snd)] at h1
  simp [antilinearPart] at h1

/-- `∂̄_A w` on `trivialLine`, unfolded. -/
theorem spinorDelBar_apply {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    (ρ : 𝔤 →L[ℝ] ℂ →L[ℂ] ℂ) (A : ℂ → ℂ →L[ℝ] 𝔤) (w : spinorSections ℂ trivialLine)
    (ℓ : TotalSpace ℂ trivialLine) :
    spinorDelBar trivialLine ρ A w ℓ =
      antilinearPart ((show ℂ × ℂ →L[ℝ] ℂ from
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (spinorEval trivialLine w.1) ℓ) +
          ((apply ℂ ℂ (spinorEval trivialLine w.1 ℓ)).restrictScalars ℝ).comp
            (ρ.comp ((A ℓ.proj).comp (show ℂ × ℂ →L[ℝ] ℂ from mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
              𝓘(ℝ, ℂ) (TotalSpace.proj : TotalSpace ℂ trivialLine → ℂ) ℓ)))) := rfl

/-- Test (coupling): at the gauge field `A = dx` acting by scalars, `∂̄_A` does not kill the
holomorphic field `w = id` (`∂̄_A w = (π^* A)^{0,1} w ≠ 0`). Fails for the uncoupled operator,
which kills `w`.
Catalogue: qt-con-spin-structure-variant-of-the-so-3-determinant-line-bundle. -/
theorem spinorDelBar_idSpinor_ne_zero :
    spinorDelBar trivialLine scalarAction (fun _ ↦ Complex.reCLM) ⟨idSpinor, idSpinor_mem⟩ ≠ 0 :=
  fun h ↦ by
  have h1 := congrArg (fun b ↦ b ⟨0, (1 : ℂ)⟩ (1, 0)) h
  simp only [Pi.zero_apply, zero_apply] at h1
  have hp : mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (TotalSpace.proj : TotalSpace ℂ trivialLine → ℂ)
      ⟨0, (1 : ℂ)⟩ = ContinuousLinearMap.fst ℝ ℂ ℂ :=
    mfderiv_trivialLine _ continuous_fst hasFDerivAt_fst
  have hd : mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (spinorEval trivialLine idSpinor)
      ⟨0, (1 : ℂ)⟩ = ContinuousLinearMap.snd ℝ ℂ ℂ :=
    mfderiv_trivialLine _ continuous_snd hasFDerivAt_snd
  rw [spinorDelBar_apply, hd, hp] at h1
  simp [antilinearPart, idSpinor, scalarAction, spinorEval] at h1

end TrivialLine

section PfaffianDescent

/-- `det e` of `e = c · id` is multiplication by `c ^ dim V`. -/
theorem detLineCongr_of_forall_eq_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] V) (c : K) (he : ∀ v, e v = c • v) (x : Module.detLine K V) :
    Module.detLineCongr e x = c ^ Module.finrank K V • x := by
  obtain ⟨y, hy⟩ := x
  refine Subtype.ext ?_
  change ExteriorAlgebra.map e.toLinearMap y = c ^ Module.finrank K V • y
  have hx : y ∈ Submodule.span K (Set.range (ExteriorAlgebra.ιMulti K (Module.finrank K V))) := by
    rw [ExteriorAlgebra.ιMulti_span_fixedDegree]; exact hy
  clear hy
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m, rfl⟩ := hz
    rw [ExteriorAlgebra.map_apply_ιMulti]
    have : (e.toLinearMap ∘ m) = fun i ↦ c • m i := funext fun i ↦ he (m i)
    rw [this, AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  | zero => rw [map_zero, smul_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
  | smul a b _ hb => rw [map_smul, hb, smul_comm]

/-- The dual of `det e` for `e = c · id` is multiplication by `c ^ dim V`. -/
theorem dualMap_detLineCongr_of_forall_eq_smul {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (e : V ≃ₗ[K] V) (c : K) (he : ∀ v, e v = c • v)
    (φ : Module.Dual K (Module.detLine K V)) :
    (Module.detLineCongr e).dualMap φ = c ^ Module.finrank K V • φ :=
  LinearMap.ext fun x ↦ by
    rw [LinearEquiv.dualMap_apply, detLineCongr_of_forall_eq_smul e c he, map_smul,
      LinearMap.smul_apply]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  [IsManifold 𝓘(ℝ, ℂ) 1 Y]

/-- The constant gauge transformation `g = c · id` of `Y × ℂ³` at the trivial gauge
field (`c ≠ 0`), for the adjoint representation. -/
def constGaugeAdjoint (c : ℂ) (hc : c ≠ 0) :
    GaugeTransformation 𝓘(ℝ, ℂ) soThreeAdjoint (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)) 0 where
  toFun _ := c • ContinuousLinearMap.id ℂ (Fin 3 → ℂ)
  invFun _ := c⁻¹ • ContinuousLinearMap.id ℂ (Fin 3 → ℂ)
  invFun_comp _ := ContinuousLinearMap.ext fun w ↦ by simp [smul_smul, hc]
  comp_invFun _ := ContinuousLinearMap.ext fun w ↦ by simp [smul_smul, hc]
  contMDiff_toFun := contMDiff_const
  contMDiff_invFun := contMDiff_const
  map_gaugeField _ _ := by
    simp
    exact (comp_zero _).symm

variable (L : Y → Type*) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
  [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
  [VectorBundle ℂ ℂ L] [ContMDiffVectorBundle 1 ℂ L 𝓘(ℂ)] [CompactSpace Y]
  [IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 (TotalSpace ℂ L)]

set_option maxSynthPendingDepth 3 in
/-- Characterisation (descent, identity): a gauge transformation `g = id` from `A` to `A` induces
the identity of the Pfaffian line. Fails if the isomorphism along `g` is not induced by the action
`w ↦ g⁻¹ w` on the kernel (e.g. a nonzero rescaling of the line).
Catalogue: qt-con-spin-structure-variant-of-the-so-3-determinant-line-bundle. -/
theorem pfaffianLineEquiv_of_invFun_eq_id (σ : SpinBundle L)
    {A : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)} (g : GaugeTransformation 𝓘(ℝ, ℂ) soThreeAdjoint A A)
    (hg : ∀ x, g.invFun x = ContinuousLinearMap.id ℂ (Fin 3 → ℂ)) :
    pfaffianLineEquiv L σ g = LinearEquiv.refl ℂ (soThreePfaffianLine L σ A) := by
  have hg' (x : Y) : g.toFun x = ContinuousLinearMap.id ℂ (Fin 3 → ℂ) := by
    simpa [hg] using g.comp_invFun x
  unfold pfaffianLineEquiv
  dsimp only
  rw [detLineCongr_of_forall_eq _ fun k ↦ Subtype.ext (Subtype.ext (Subtype.ext
    (funext fun x ↦ LinearMap.ext fun l ↦ by simp [hg'])))]
  rfl

set_option maxSynthPendingDepth 3 in
/-- Test (descent, scalars): the constant gauge transformation `c · id` at `A = 0` acts on the
Pfaffian line `(det ker ∂̄_0)^*` by `c ^ dim ker ∂̄_0` (`det` of `w ↦ c w` on the kernel, dualised).
Fails if the line ignores the kernel (e.g. the constant line `ℂ`, acted on trivially) or the
isomorphism along `g` is not induced by `g` on the kernel.
Catalogue: qt-con-spin-structure-variant-of-the-so-3-determinant-line-bundle. -/
theorem pfaffianLineEquiv_constGaugeAdjoint (σ : SpinBundle L) (c : ℂ) (hc : c ≠ 0)
    (φ : soThreePfaffianLine L σ 0) :
    pfaffianLineEquiv L σ (constGaugeAdjoint c hc) φ =
      c ^ Module.finrank ℂ
        (spinorKernel L soThreeAdjoint (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ))) • φ := by
  unfold pfaffianLineEquiv
  dsimp only
  exact dualMap_detLineCongr_of_forall_eq_smul _ c
    (fun k ↦ Subtype.ext (Subtype.ext (Subtype.ext (funext fun x ↦ LinearMap.ext fun l ↦ rfl)))) φ

end PfaffianDescent

section DetLineDescent

/-- `det D ≃ det D` induced by `e = a⁻¹ · id` and `f = a⁻¹ · id` is multiplication by
`a ^ dim ker D · a⁻¹ ^ dim coker D` (the dual of `det` of `a · id` on `ker D`, and `det` of
`a⁻¹ · id` on `coker D`). -/
theorem linearMap_detLineCongr_of_forall_eq_inv_smul {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] {D : V →ₗ[K] W} (e : V ≃ₗ[K] V) (f : W ≃ₗ[K] W)
    (h : D ∘ₗ e.toLinearMap = f.toLinearMap ∘ₗ D) (a : K) (ha : a ≠ 0)
    (he : ∀ v, e v = a⁻¹ • v) (hf : ∀ w, f w = a⁻¹ • w) (x : D.detLine) :
    LinearMap.detLineCongr e f h x =
      (a ^ Module.finrank K (LinearMap.ker D) *
        a⁻¹ ^ Module.finrank K (W ⧸ LinearMap.range D)) • x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]
  | tmul φ y =>
    simp only [LinearMap.detLineCongr, TensorProduct.congr_tmul]
    rw [dualMap_detLineCongr_of_forall_eq_smul _ a ?_, detLineCongr_of_forall_eq_smul _ a⁻¹ ?_,
      TensorProduct.smul_tmul_smul]
    · intro z
      refine Submodule.Quotient.induction_on _ z fun w ↦ ?_
      change Submodule.Quotient.mk (f w) = _
      rw [hf, Submodule.Quotient.mk_smul]
    · intro k
      rw [LinearEquiv.symm_apply_eq]
      refine Subtype.ext ?_
      simp [he, smul_smul, ha]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  [IsManifold 𝓘(ℝ, ℂ) 1 Y] [CompactSpace Y]

/-- Test (descent, scalars): the constant gauge transformation `c · id` at `A = 0` acts on the
fundamental `SU(2)` line `det ∂̄_0 = (det ker ∂̄_0)^* ⊗ det coker ∂̄_0` by
`c ^ dim ker ∂̄_0 · c⁻¹ ^ dim coker ∂̄_0` (`s ↦ c⁻¹ s` on sections and on forms, so `c` on the dual
of `det ker` and `c⁻¹` on `det coker`). Fails to elaborate if `suTwoDetLineBundle` is not the line
of the `SU(2)` operator (e.g. that of `soThreeOperator`, or without the cokernel factor), and fails
if the isomorphism along `g` ignores `g` or rescales a factor.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
theorem detLineBundleEquiv_constGauge (c : ℂ) (hc : c ≠ 0)
    (φ : suTwoDetLineBundle (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ))) :
    (constGauge (Y := Y) c hc).detLineBundleEquiv φ =
      (c ^ Module.finrank ℂ
          (LinearMap.ker (suTwoOperator (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)))) *
        c⁻¹ ^ Module.finrank ℂ (zeroOneForms 𝓘(ℝ, ℂ) Y (Fin 2 → ℂ) ⧸
          LinearMap.range (suTwoOperator (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ))))) • φ := by
  unfold GaugeTransformation.detLineBundleEquiv
  exact linearMap_detLineCongr_of_forall_eq_inv_smul _ _ _ c hc
    (fun s ↦ Subtype.ext (Subtype.ext (funext fun x ↦ by
      simp [GaugeTransformation.sectionsEquiv, constGauge])))
    (fun b ↦ Subtype.ext (funext fun x ↦ ContinuousLinearMap.ext fun v ↦ by
      simp [GaugeTransformation.formsEquiv, constGauge])) φ

/-- Descent on scalars: the constant gauge transformation `c · id` at `A = 0` acts on the
fundamental `SO(3)` line `det ∂̄_0 = (det ker ∂̄_0)^* ⊗ det coker ∂̄_0` by
`c ^ dim ker ∂̄_0 · c⁻¹ ^ dim coker ∂̄_0`. Fails to elaborate if `soThreeDetLineBundle` is not the
line of the adjoint operator (e.g. that of `suTwoOperator`, or without the cokernel factor), and
fails if the isomorphism along `g` ignores `g` or rescales a factor.
Catalogue: qt-con-fundamental-determinant-line-bundle-over-a-g-for-so-3-on-a-b. -/
theorem detLineBundleEquiv_constGaugeAdjoint (c : ℂ) (hc : c ≠ 0)
    (φ : soThreeDetLineBundle (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ))) :
    (constGaugeAdjoint (Y := Y) c hc).detLineBundleEquiv φ =
      (c ^ Module.finrank ℂ
          (LinearMap.ker (soThreeOperator (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)))) *
        c⁻¹ ^ Module.finrank ℂ (zeroOneForms 𝓘(ℝ, ℂ) Y (Fin 3 → ℂ) ⧸
          LinearMap.range (soThreeOperator (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ))))) • φ := by
  unfold GaugeTransformation.detLineBundleEquiv
  exact linearMap_detLineCongr_of_forall_eq_inv_smul _ _ _ c hc
    (fun s ↦ Subtype.ext (Subtype.ext (funext fun x ↦ by
      simp [GaugeTransformation.sectionsEquiv, constGaugeAdjoint])))
    (fun b ↦ Subtype.ext (funext fun x ↦ ContinuousLinearMap.ext fun v ↦ by
      simp [GaugeTransformation.formsEquiv, constGaugeAdjoint])) φ

end DetLineDescent

section TrivialBundle

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- The charts of the trivial line bundle `Y × ℂ` are products. -/
theorem extChartAt_trivial (ℓ₀ ℓ : TotalSpace ℂ (Bundle.Trivial Y ℂ)) :
    extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ℓ₀ ℓ = (extChartAt 𝓘(ℝ, ℂ) ℓ₀.proj ℓ.proj, ℓ.2) := by
  rw [FiberBundle.extChartAt]; rfl

/-- The section `y ↦ (y, 1)` of `Y × ℂ` has derivative `v ↦ (v, 0)`. -/
theorem hasMFDerivAt_trivial_one (x : Y) :
    HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun y : Y ↦ (⟨y, (1 : ℂ)⟩ : TotalSpace ℂ (Bundle.Trivial Y ℂ))) x
      (ContinuousLinearMap.inl ℝ ℂ ℂ) := by
  refine ⟨((Trivial.homeomorphProd Y ℂ).symm.continuous.comp
    (continuous_id.prodMk continuous_const)).continuousAt, ?_⟩
  rw [ModelWithCorners.Boundaryless.range_eq_univ]
  have h : writtenInExtChartAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) x
      (fun y : Y ↦ (⟨y, (1 : ℂ)⟩ : TotalSpace ℂ (Bundle.Trivial Y ℂ)))
        =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℂ) x x)]
        fun y ↦ (y, 1) := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, ℂ)) x] with y hy
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_trivial]
    rw [PartialEquiv.right_inv _ hy]
  exact hasFDerivWithinAt_univ.2
    (((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)).congr_of_eventuallyEq h)

/-- The fibre coordinate `ℓ ↦ ℓ.2` of `Y × ℂ` has derivative `(v, u) ↦ u`. -/
theorem hasMFDerivAt_trivial_snd (ℓ : TotalSpace ℂ (Bundle.Trivial Y ℂ)) :
    HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ)
      (fun ℓ : TotalSpace ℂ (Bundle.Trivial Y ℂ) ↦ (ℓ.2 : ℂ)) ℓ
      (ContinuousLinearMap.snd ℝ ℂ ℂ) := by
  refine ⟨(continuous_snd.comp (Trivial.homeomorphProd Y ℂ).continuous).continuousAt, ?_⟩
  rw [ModelWithCorners.Boundaryless.range_eq_univ]
  have h : writtenInExtChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ℓ
      (fun ℓ : TotalSpace ℂ (Bundle.Trivial Y ℂ) ↦ (ℓ.2 : ℂ)) = Prod.snd := by
    funext z
    simp only [writtenInExtChartAt, Function.comp_apply]
    rfl
  rw [h]
  exact hasFDerivWithinAt_univ.2 hasFDerivAt_snd

variable [IsManifold 𝓘(ℂ) 1 Y] [IsManifold 𝓘(ℝ, ℂ) 1 Y]

/-- For a real-linear `B` on `ℂ × ℂ`, `(B ∘ inl)^{0,1} = B^{0,1} ∘ inl`. -/
theorem antilinearPart_comp_inl {R : Type*} [NormedAddCommGroup R] [NormedSpace ℂ R]
    (B : ℂ × ℂ →L[ℝ] R) (v : ℂ) :
    antilinearPart (B.comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) v = antilinearPart B (v, 0) := by
  simp [antilinearPart, Prod.smul_mk]

set_option maxSynthPendingDepth 3 in
/-- Test (spin-1/2 kernel): on a compact connected Riemann surface `Y` with the trivial line
bundle `L = Y × ℂ` (the odd spin structure on the torus), the kernel of `∂̄_0` on spin-1/2 adjoint
fields is the constant fields `ℂ³`, of dimension `3` (Liouville). Fails if `spinorKernel` is all of
the domain of `spinorOperator` (infinite-dimensional) or the fields are in another representation.
Catalogue: qt-con-spin-structure-variant-of-the-so-3-determinant-line-bundle. -/
theorem finrank_spinorKernel_trivial_zero [CompactSpace Y] [ConnectedSpace Y] :
    Module.finrank ℂ (spinorKernel (Bundle.Trivial Y ℂ) soThreeAdjoint
      (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ))) = 3 := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let σ₁ : Y → TotalSpace ℂ (Bundle.Trivial Y ℂ) := fun y ↦ ⟨y, (1 : ℂ)⟩
  have hσ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ σ₁ := fun x ↦
    Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_id, contMDiffAt_const⟩
  have hsnd : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun ℓ : TotalSpace ℂ (Bundle.Trivial Y ℂ) ↦ (ℓ.2 : ℂ)) := fun ℓ ↦
    (Bundle.contMDiffAt_totalSpace.1 contMDiffAt_id).2
  have hD (w : spinorSections (Fin 3 → ℂ) (Bundle.Trivial Y ℂ)) (ℓ) :
      spinorDelBar (Bundle.Trivial Y ℂ) soThreeAdjoint
        ((0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)) : Y → ℂ →L[ℝ] (Fin 3 → ℝ)) w ℓ =
        antilinearPart (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 3 → ℂ)
          (spinorEval (Bundle.Trivial Y ℂ)
            (w : ∀ x, Bundle.Trivial Y ℂ x →ₗ[ℂ] (Fin 3 → ℂ))) ℓ) := by
    show antilinearPart (_ + ((apply ℂ _ _).restrictScalars ℝ).comp
      (soThreeAdjoint.comp ((0 : ℂ →L[ℝ] (Fin 3 → ℝ)).comp _))) = _
    rw [zero_comp, comp_zero, comp_zero, add_zero]
    rfl
  have hhol (w : spinorSections (Fin 3 → ℂ) (Bundle.Trivial Y ℂ))
      (hw : spinorDelBar (Bundle.Trivial Y ℂ) soThreeAdjoint
        ((0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)) : Y → ℂ →L[ℝ] (Fin 3 → ℝ)) w = 0) :
      delBarLinear 𝓘(ℝ, ℂ) soThreeAdjoint
        ((0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)) : Y → ℂ →L[ℝ] (Fin 3 → ℝ))
        ⟨fun x ↦ (w : ∀ x, Bundle.Trivial Y ℂ x →ₗ[ℂ] (Fin 3 → ℂ)) x 1,
          (w.2 : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 3 → ℂ) ∞ _).comp hσ⟩ = 0 := by
    funext x
    have hf := ((w.2 : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 3 → ℂ) ∞
      (spinorEval (Bundle.Trivial Y ℂ)
        (w : ∀ x, Bundle.Trivial Y ℂ x →ₗ[ℂ] (Fin 3 → ℂ))))).mdifferentiableAt
        (x := σ₁ x) hn
    have hs := (hf.hasMFDerivAt.comp x (hasMFDerivAt_trivial_one x)).mfderiv
    have h0 := congrFun hw (σ₁ x)
    rw [hD] at h0
    change antilinearPart ((show ℂ →L[ℝ] (Fin 3 → ℂ) from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℂ)
      (spinorEval (Bundle.Trivial Y ℂ) (w : ∀ x, Bundle.Trivial Y ℂ x →ₗ[ℂ] (Fin 3 → ℂ)) ∘ σ₁) x) +
        ((apply ℂ (Fin 3 → ℂ)
          ((w : ∀ x, Bundle.Trivial Y ℂ x →ₗ[ℂ] (Fin 3 → ℂ)) x 1)).restrictScalars ℝ).comp
            (soThreeAdjoint.comp (0 : ℂ →L[ℝ] (Fin 3 → ℝ)))) = 0
    rw [hs, comp_zero, comp_zero, add_zero]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    exact (antilinearPart_comp_inl _ v).trans (congrFun (congrArg DFunLike.coe h0) (v, 0))
  have hc (r : Fin 3 → ℂ) : (fun _ ↦ (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight r :
      ∀ x, Bundle.Trivial Y ℂ x →ₗ[ℂ] (Fin 3 → ℂ)) ∈
        spinorSections (Fin 3 → ℂ) (Bundle.Trivial Y ℂ) :=
    (contDiff_id.smul contDiff_const).contMDiff.comp hsnd
  have hcD (r : Fin 3 → ℂ) : spinorDelBar (Bundle.Trivial Y ℂ) soThreeAdjoint
      ((0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)) : Y → ℂ →L[ℝ] (Fin 3 → ℝ)) ⟨_, hc r⟩ = 0 := by
    funext ℓ
    rw [hD]
    have hd := ((((hasFDerivAt_id (ℓ.2 : ℂ)).smul_const r).hasMFDerivAt).comp ℓ
      (hasMFDerivAt_trivial_snd ℓ)).mfderiv
    rw [show spinorEval (Bundle.Trivial Y ℂ) (fun _ ↦ (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight r) =
      (fun y : ℂ ↦ id y • r) ∘ (fun ℓ : TotalSpace ℂ (Bundle.Trivial Y ℂ) ↦ (ℓ.2 : ℂ)) from rfl, hd]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change (2 : ℂ)⁻¹ • ((v.2 : ℂ) • r + Complex.I • ((Complex.I • v.2 : ℂ) • r)) = 0
    rw [smul_smul, ← add_smul, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
    simp
  have hK (k : spinorKernel (Bundle.Trivial Y ℂ) soThreeAdjoint
      (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ))) :
      spinorDelBar (Bundle.Trivial Y ℂ) soThreeAdjoint
        ((0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)) : Y → ℂ →L[ℝ] (Fin 3 → ℝ)) k.1.1 = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp k.2)
  let Φ : spinorKernel (Bundle.Trivial Y ℂ) soThreeAdjoint (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ))
      →ₗ[ℂ] LinearMap.ker (operator 𝓘(ℝ, ℂ) soThreeAdjoint
        (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ))) :=
    { toFun k := ⟨⟨⟨fun x ↦ (k.1.1 : ∀ x, Bundle.Trivial Y ℂ x →ₗ[ℂ] (Fin 3 → ℂ)) x 1,
          (k.1.1.2 : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 3 → ℂ) ∞ _).comp hσ⟩, by
            rw [Submodule.mem_comap, hhol k.1.1 (hK k)]; exact zero_mem _⟩,
        LinearMap.mem_ker.mpr (Subtype.ext (hhol k.1.1 (hK k)))⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hΦ : Function.Injective Φ := fun k k' h ↦
    Subtype.ext (Subtype.ext (Subtype.ext (funext fun x ↦ LinearMap.ext_ring
      (congrFun (congrArg (fun u : LinearMap.ker (operator 𝓘(ℝ, ℂ) soThreeAdjoint
        (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ))) ↦
          ((u.1.1 : smoothSections 𝓘(ℝ, ℂ) Y (Fin 3 → ℂ)) : Y → Fin 3 → ℂ)) h) x))))
  let Ψ : (Fin 3 → ℂ) →ₗ[ℂ]
      spinorKernel (Bundle.Trivial Y ℂ) soThreeAdjoint (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)) :=
    { toFun r := ⟨⟨⟨_, hc r⟩, by rw [Submodule.mem_comap, hcD r]; exact zero_mem _⟩,
        LinearMap.mem_ker.mpr (Subtype.ext (hcD r))⟩
      map_add' r r' := Subtype.ext (Subtype.ext (Subtype.ext (funext fun _ ↦
        LinearMap.ext fun l ↦ smul_add l r r')))
      map_smul' c r := Subtype.ext (Subtype.ext (Subtype.ext (funext fun _ ↦
        LinearMap.ext fun l ↦ smul_comm l c r))) }
  have hΨ : Function.Injective Ψ := fun r r' h ↦ by
    obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
    have := congrArg (fun u : spinorKernel (Bundle.Trivial Y ℂ) soThreeAdjoint
      (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)) ↦
        (u.1.1 : ∀ x, Bundle.Trivial Y ℂ x →ₗ[ℂ] (Fin 3 → ℂ)) y₀ (1 : ℂ)) h
    simpa [Ψ] using this
  have h3 := finrank_ker_operator_soThreeAdjoint (Y := Y)
  have : FiniteDimensional ℂ (LinearMap.ker (operator 𝓘(ℝ, ℂ) soThreeAdjoint
    (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)))) := Module.finite_of_finrank_eq_succ h3
  have : FiniteDimensional ℂ (spinorKernel (Bundle.Trivial Y ℂ) soThreeAdjoint
    (0 : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ))) := Module.Finite.of_injective Φ hΦ
  have hle := LinearMap.finrank_le_finrank_of_injective (f := Φ) hΦ
  rw [h3] at hle
  refine le_antisymm hle ?_
  have := LinearMap.finrank_le_finrank_of_injective (f := Ψ) hΨ
  rwa [Module.finrank_fin_fun] at this

example : IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 (TotalSpace ℂ (Bundle.Trivial Y ℂ)) := by
  infer_instance

end TrivialBundle

end DeterminantLineSanity
