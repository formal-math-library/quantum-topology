/-
The Hessian of a function at a critical point, by its second derivatives along curves.
-/
import Canon.Lemmas.Inertia.QuadraticForm
import Canon.Lemmas.Manifold.Morse

/-!
# The Hessian as a quadratic form on the tangent space

At a critical point `x` the second derivatives of a function `f` along the curves through `x` depend
on the velocities of the curves alone and make up a quadratic form on the tangent space, the Hessian
`d²f(x)` of Moore and Segal, p. 68.  No chart is mentioned.  The critical point is non-degenerate
when this form is, and its index is the number of negative eigenvalues of the form.

## Main definitions

* `Checks.Morse.IsHessian I f x Q`: the quadratic form `Q` is the Hessian of `f` at `x`.

## Main results

* `Checks.Morse.existsUnique_isHessian`: there is exactly one.
* `Checks.Morse.isNondegenerateCriticalPointB_iff_nondegenerate`,
  `Checks.Morse.morseIndexB_eq_sigNeg`: the two notions of the library, in terms of it.
* `Checks.Morse.morseIndexB_eq_negInertia`: the index as a number of eigenvalues of a matrix.
-/

open Filter Topology Set Manifold
open scoped Manifold

noncomputable section

namespace Checks.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℝ} {x : M}

/-- The quadratic form `Q` on the tangent space is the **Hessian** `d²f(x)`: the second derivative
of `f` along a curve through `x` is the value of `Q` at the velocity of the curve. -/
def IsHessian (I : ModelWithCorners ℝ E H) (f : M → ℝ) (x : M)
    (Q : QuadraticForm ℝ (TangentSpace I x)) : Prop :=
  ∀ γ : ℝ → M, γ 0 = x → ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ 0 →
    deriv (deriv (f ∘ γ)) 0 = Q (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ))

/-- At an interior critical point the Hessian read in the preferred chart is the Hessian. -/
theorem isHessian_chartHessianB (hx : I.IsInteriorPoint x)
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) (hc : IsCriticalPoint I f x) :
    IsHessian I f x (LinearMap.BilinMap.toQuadraticMap (chartHessianB I f x).toLinearMap₁₂) := by
  rintro γ rfl hγ
  set φ := extChartAt I (γ 0) with hφ
  have hr : range I ∈ 𝓝 (φ (γ 0)) := mem_interior_iff_mem_nhds.1 hx
  have hg : ContDiffAt ℝ 2 (f ∘ φ.symm) (φ (γ 0)) := by
    have h := (contMDiffAt_iff.1 hf).2
    rw [extChartAt_model_space_eq_id] at h
    exact h.contDiffAt hr
  have hd : fderiv ℝ (f ∘ φ.symm) (φ (γ 0)) = 0 :=
    (isCriticalPoint_iff_of_eventuallyEq (hg.differentiableAt (by norm_num)) .rfl).1 hc
  have hγ' := (contMDiffAt_iff.1 hγ).2
  rw [extChartAt_model_space_eq_id] at hγ'
  have hc : ContDiffAt ℝ 2 (φ ∘ γ) 0 := contDiffWithinAt_univ.1 (by simpa [hφ] using hγ')
  have he : f ∘ γ =ᶠ[𝓝 0] (f ∘ φ.symm) ∘ (φ ∘ γ) := by
    filter_upwards [hγ.continuousAt.eventually (extChartAt_source_mem_nhds (I := I) _)] with t ht
    exact congrArg f (φ.left_inv ht).symm
  have hv : fderiv ℝ (φ ∘ γ) 0 (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) := by
    rw [(hγ.mdifferentiableAt (by norm_num)).mfderiv, writtenInExtChartAt,
      extChartAt_model_space_eq_id, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  have hH : chartHessianB I f (γ 0) = fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) (φ (γ 0)) :=
    chartHessian_eq_of_eventuallyEq hg .rfl
  have h1 := SecondDerivative.fderiv_fderiv_comp hc hg hd (1 : ℝ) 1
  rw [SecondDerivative.fderiv_fderiv_real, mul_one, one_mul, hv] at h1
  rw [he.deriv.deriv_eq, h1, hH]
  rfl

/-- Every tangent vector at an interior point is the velocity of a curve. -/
theorem exists_curve [IsManifold I 2 M] (hx : I.IsInteriorPoint x) (v : TangentSpace I x) :
    ∃ γ : ℝ → M, γ 0 = x ∧ ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ 0 ∧
      mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = v := by
  set φ := extChartAt I x with hφ
  have ht : φ.target ∈ 𝓝 (φ x) :=
    mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hx)
  let w : E := v
  let c : ℝ → E := fun t => φ x + t • w
  have hc0 : c 0 = φ x := by simp [c]
  have hc : ContDiff ℝ 2 c := contDiff_const.add (contDiff_id.smul contDiff_const)
  have h0 : (φ.symm ∘ c) 0 = x := by
    rw [Function.comp_apply, hc0, hφ, extChartAt_to_inv]
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (φ.symm ∘ c) 0 := by
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, E)) 0 ?_ hc.contMDiff.contMDiffAt
    rw [hc0]
    exact (contMDiffOn_extChartAt_symm x).contMDiffAt ht
  have he : φ ∘ φ.symm ∘ c =ᶠ[𝓝 0] c := by
    filter_upwards [hc.continuous.continuousAt.eventually (hc0 ▸ ht)] with t ht
    exact φ.right_inv ht
  refine ⟨φ.symm ∘ c, h0, hγ, ?_⟩
  rw [(hγ.mdifferentiableAt (by norm_num)).mfderiv, writtenInExtChartAt, h0,
    extChartAt_model_space_eq_id, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  refine (congrArg (fun A : ℝ →L[ℝ] E => A 1) he.fderiv_eq).trans ?_
  have hd : HasDerivAt c ((1 : ℝ) • w) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (φ x)
  exact fderiv_apply_one_eq_deriv.trans (hd.deriv.trans (one_smul ℝ w))

/-- At an interior critical point of a function of class `C²` there is exactly one Hessian. -/
theorem existsUnique_isHessian [IsManifold I 2 M] (hx : I.IsInteriorPoint x)
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) (hc : IsCriticalPoint I f x) :
    ∃! Q : QuadraticForm ℝ (TangentSpace I x), IsHessian I f x Q := by
  refine ⟨_, isHessian_chartHessianB hx hf hc, fun Q hQ => ?_⟩
  ext v
  obtain ⟨γ, h0, hγ, hv⟩ := exists_curve hx v
  have h1 := hQ γ h0 hγ
  have h2 := isHessian_chartHessianB hx hf hc γ h0 hγ
  rw [hv] at h1 h2
  exact h1.symm.trans h2

/-- **Non-degenerate critical points.**  An interior critical point of a function of class `C²` is
non-degenerate exactly when its Hessian is a non-degenerate quadratic form. -/
theorem isNondegenerateCriticalPointB_iff_nondegenerate [FiniteDimensional ℝ E] [IsManifold I 2 M]
    (hx : I.IsInteriorPoint x) (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) (hc : IsCriticalPoint I f x)
    {Q : QuadraticForm ℝ (TangentSpace I x)} (hQ : IsHessian I f x Q) :
    IsNondegenerateCriticalPointB I f x ↔ Q.Nondegenerate := by
  have hq (v : TangentSpace I x) : Q v = chartHessianB I f x v v :=
    congrArg (fun Q : QuadraticForm ℝ (TangentSpace I x) => Q v)
      ((existsUnique_isHessian hx hf hc).unique hQ (isHessian_chartHessianB hx hf hc))
  have h1 (u v : E) : chartHessianB I f x (u + v) (u + v) - chartHessianB I f x u u -
      chartHessianB I f x v v = 2 * chartHessianB I f x u v := by
    simp only [map_add, add_apply, chartHessian_comm hx hf v u]
    ring
  have hp (u v : TangentSpace I x) : QuadraticMap.polar Q u v = 2 * chartHessianB I f x u v := by
    rw [QuadraticMap.polar, hq, hq, hq]
    exact h1 u v
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_polarBilin,
    LinearMap.ker_eq_bot', isNondegenerateCriticalPoint_iff_of_isInteriorPoint hx, and_iff_right hc]
  refine ⟨fun h u hu => ?_, fun h u hu => ?_⟩
  · by_contra h0
    obtain ⟨v, hv⟩ := h u h0
    have h2 := (hp u v).symm.trans (congrArg (fun B : TangentSpace I x →ₗ[ℝ] ℝ => B v) hu)
    exact hv ((mul_eq_zero_iff_left two_ne_zero).1 h2)
  · by_contra! h0
    exact hu (h u (LinearMap.ext fun v => (hp u v).trans ((congrArg (2 * ·) (h0 v)).trans
      (mul_zero 2))))

/-- **The index** is the number of negative eigenvalues of the Hessian. -/
theorem morseIndexB_eq_sigNeg [IsManifold I 2 M]
    (hx : I.IsInteriorPoint x) (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) (hc : IsCriticalPoint I f x)
    {Q : QuadraticForm ℝ (TangentSpace I x)} (hQ : IsHessian I f x Q) :
    morseIndexB I f x = sigNeg Q := by
  rw [(existsUnique_isHessian hx hf hc).unique hQ (isHessian_chartHessianB hx hf hc)]
  exact morseIndex_eq_sigNeg f hx

/-- In any basis of the tangent space the index is the number of negative eigenvalues of the matrix
of the Hessian. -/
theorem morseIndexB_eq_negInertia [IsManifold I 2 M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hx : I.IsInteriorPoint x) (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) (hc : IsCriticalPoint I f x)
    {Q : QuadraticForm ℝ (TangentSpace I x)} (hQ : IsHessian I f x Q)
    (b : Module.Basis ι ℝ (TangentSpace I x)) : morseIndexB I f x = (Q.toMatrix b).negInertia :=
  (morseIndexB_eq_sigNeg hx hf hc hQ).trans (Q.negInertia_toMatrix b).symm

end Checks.Morse

end
