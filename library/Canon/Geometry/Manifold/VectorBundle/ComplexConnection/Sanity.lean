/-
Tests for connections on a complex vector bundle.
-/
import Canon.Geometry.Manifold.VectorBundle.Connection
import Canon.Lemmas.Manifold.VectorBundle.ProductConnection
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for connections on a complex vector bundle

General facts, for a connection `∇` on a smooth complex vector bundle:

* `∇` is complex linear: `∇(c s) = c ∇ s` for a complex number `c`, and `∇(s + s') = ∇s + ∇s'`;
* for a smooth section `s` and a smooth vector field `X`, the section `∇_X s` is smooth;
* the difference of two connections is linear over the complex-valued functions;
* the connections are the smooth complex covariant derivatives of the library.

On product bundles over a normed space:

* `d + A` is a connection for every smooth one-form `A` with values in the complex endomorphisms
  of the fibre, in particular `d` itself;
* on the product line bundle over the real line, `d + dt ⊗ conj` is not a connection (it is not
  complex linear), and `d + |t| dt` is not a connection (it does not carry the constant section
  `1` to a smooth one-form).
-/

namespace ComplexVectorBundle.Connection

open Bundle Bundle.Trivial
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- **A connection is complex linear**: `∇(c s) = c ∇ s` for a complex number `c`, at every
point where `s` is differentiable. -/
theorem map_const_smul (cov : ComplexVectorBundle.Connection I F V) {σ : (x : M) → V x} {x : M}
    (hσ : MDiffAt (T% σ) x) (c : ℂ) :
    cov.toCovariantDerivative ((fun _ : M => c) • σ) x = c • cov.toCovariantDerivative σ x := by
  ext v
  simp [cov.leibniz_complex (f := fun _ : M => c) hσ mdifferentiableAt_const, mvfderiv_const]

/-- **A connection is additive**: `∇(s + s') = ∇ s + ∇ s'` at every point where `s` and `s'` are
differentiable. -/
theorem map_add (cov : ComplexVectorBundle.Connection I F V) {σ σ' : (x : M) → V x} {x : M}
    (hσ : MDiffAt (T% σ) x) (hσ' : MDiffAt (T% σ') x) :
    cov.toCovariantDerivative (σ + σ') x =
      cov.toCovariantDerivative σ x + cov.toCovariantDerivative σ' x :=
  cov.toCovariantDerivative.isCovariantDerivativeOnUniv.add hσ hσ'

/-- **Smoothness**: for a smooth section `s` and a smooth vector field `X`, the covariant
derivative `∇_X s` is a smooth section. -/
theorem contMDiff_apply (cov : ComplexVectorBundle.Connection I F V) {σ : (x : M) → V x}
    {X : (x : M) → TangentSpace I x} (hσ : CMDiff ∞ (T% σ)) (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% (fun x => cov.toCovariantDerivative σ x (X x))) := by
  have h1 := cov.contMDiff.contMDiff.contMDiff (σ := σ) hσ.contMDiffOn
  exact (contMDiffOn_univ.1 h1).clm_bundle_apply hX

/-- **The difference of two connections is a tensor**: `(∇ - ∇')(f s) = f (∇ - ∇') s` for a
complex-valued function `f`, at every point where `s` and `f` are differentiable.  The
connections form an affine space over the one-forms with values in the endomorphisms. -/
theorem sub_smul (cov cov' : ComplexVectorBundle.Connection I F V) {σ : (x : M) → V x}
    {f : M → ℂ} {x : M} (hσ : MDiffAt (T% σ) x) (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) :
    cov.toCovariantDerivative (f • σ) x - cov'.toCovariantDerivative (f • σ) x =
      f x • (cov.toCovariantDerivative σ x - cov'.toCovariantDerivative σ x) := by
  have h1 := cov.leibniz_complex hσ hf
  have h2 := cov'.leibniz_complex hσ hf
  change cov.toCovariantDerivative (f • σ) x = _ at h1
  change cov'.toCovariantDerivative (f • σ) x = _ at h2
  rw [h1, h2, smul_sub]
  abel

/-- **Link with the covariant derivatives of the library.**  A covariant derivative of the
underlying real bundle is a connection exactly when it is a smooth complex covariant derivative
(`SmoothComplexCovariantDerivative`). -/
theorem exists_toCovariantDerivative_eq_iff (D : CovariantDerivative I F V) :
    (∃ cov : ComplexVectorBundle.Connection I F V, cov.toCovariantDerivative = D) ↔
      ∃ c : SmoothComplexCovariantDerivative I F V, c.toCovariantDerivative = D := by
  constructor
  · rintro ⟨cov, rfl⟩
    exact ⟨{ toCovariantDerivative := cov.toCovariantDerivative
             leibniz_complex := cov.leibniz_complex
             contMDiff := cov.contMDiff }, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨{ toCovariantDerivative := c.toCovariantDerivative
             leibniz_complex := c.leibniz_complex
             contMDiff := c.contMDiff }, rfl⟩

end General

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The connections `d + A`.**  On the product bundle `E × F` over a normed space, with fibre
a complex normed space, every smooth one-form `A` with values in the complex endomorphisms of `F`
gives a connection `∇_v s = D_v s + A v s`. -/
theorem exists_eq_fderiv_add (A : E → E →L[ℝ] F →L[ℝ] F)
    (hA : ∀ x v (c : ℂ) z, A x v (c • z) = c • A x v z) (hAs : ContDiff ℝ ∞ A) :
    ∃ cov : ComplexVectorBundle.Connection 𝓘(ℝ, E) F (Trivial E F),
      ∀ (σ : (x : E) → Trivial E F x) (x v : E),
        cov.toCovariantDerivative σ x v = fderiv ℝ (σ : E → F) x v + A x v (σ x) :=
  ⟨productConnection A hA hAs, fun _ _ _ => rfl⟩

/-- **The trivial connection.**  On a product bundle the derivative `d` is a connection. -/
theorem exists_eq_fderiv :
    ∃ cov : ComplexVectorBundle.Connection 𝓘(ℝ, E) F (Trivial E F),
      ∀ (σ : (x : E) → Trivial E F x) (x v : E),
        cov.toCovariantDerivative σ x v = fderiv ℝ (σ : E → F) x v := by
  obtain ⟨cov, h⟩ := exists_eq_fderiv_add (E := E) (F := F) (fun _ => 0) (fun _ _ _ _ => by simp)
    contDiff_const
  exact ⟨cov, fun σ x v => by simpa using h σ x v⟩

/-- **Not complex linear, not a connection.**  On the product line bundle over the real line the
real covariant derivative `∇_v s = D_v s + v conj(s)` is no connection: it would give
`∇(i) = -i dt`, and `i ∇(1) = i dt`. -/
theorem not_exists_eq_fderiv_add_conj :
    ¬ ∃ cov : ComplexVectorBundle.Connection 𝓘(ℝ, ℝ) ℂ (Trivial ℝ ℂ),
      ∀ (σ : (x : ℝ) → Trivial ℝ ℂ x) (x v : ℝ),
        cov.toCovariantDerivative σ x v =
          fderiv ℝ (σ : ℝ → ℂ) x v + v • (starRingEnd ℂ) (σ x) := by
  rintro ⟨cov, h⟩
  have hσ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
      (fun y => TotalSpace.mk' ℂ (E := Trivial ℝ ℂ) y ((fun _ : ℝ => (1 : ℂ)) y)) 0 :=
    mdifferentiableAt_section_iff.2 (differentiableAt_const _)
  have h1 := congrArg (fun L : ℝ →L[ℝ] ℂ => L (1 : ℝ))
    (map_const_smul cov (σ := fun _ : ℝ => (1 : ℂ)) (x := 0) hσ Complex.I)
  have e : ((fun _ : ℝ => Complex.I) • fun _ : ℝ => (1 : ℂ)) = fun _ : ℝ => Complex.I := by
    funext y
    simp
  simp only [e] at h1
  change cov.toCovariantDerivative (fun _ : ℝ => Complex.I) 0 (1 : ℝ) =
    Complex.I • cov.toCovariantDerivative (fun _ : ℝ => (1 : ℂ)) 0 (1 : ℝ) at h1
  rw [h, h] at h1
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, zero_add, one_smul, Complex.conj_I,
    map_one, smul_eq_mul, mul_one] at h1
  have h2 := congrArg Complex.im h1
  norm_num at h2

/-- **Not smooth, not a connection.**  On the product line bundle over the real line the complex
covariant derivative `∇_v s = D_v s + |t| v s` is no connection: it carries the constant section
`1` to `|t| dt`, which is not smooth. -/
theorem not_exists_eq_fderiv_add_abs :
    ¬ ∃ cov : ComplexVectorBundle.Connection 𝓘(ℝ, ℝ) ℂ (Trivial ℝ ℂ),
      ∀ (σ : (x : ℝ) → Trivial ℝ ℂ x) (x v : ℝ),
        cov.toCovariantDerivative σ x v = fderiv ℝ (σ : ℝ → ℂ) x v + (|x| * v) • σ x := by
  rintro ⟨cov, h⟩
  have h1 := contMDiff_apply cov (σ := fun _ : ℝ => (1 : ℂ)) (X := fun _ : ℝ => (1 : ℝ))
    (contMDiff_section_iff.2 contDiff_const) (contMDiff_vectorField_iff.2 contDiff_const)
  have h2 : ContDiff ℝ ∞ fun t : ℝ => cov.toCovariantDerivative (fun _ : ℝ => (1 : ℂ)) t (1 : ℝ) :=
    contMDiff_section_iff.1 h1
  have h3 : (fun t : ℝ => cov.toCovariantDerivative (fun _ : ℝ => (1 : ℂ)) t (1 : ℝ)) =
      fun t : ℝ => ((|t| : ℝ) : ℂ) := by
    funext t
    rw [h]
    simp
  rw [h3] at h2
  have h4 : DifferentiableAt ℝ (fun t : ℝ => ((|t| : ℝ) : ℂ)) 0 :=
    (h2.differentiable (by simp)).differentiableAt
  have h5 : DifferentiableAt ℝ (fun t : ℝ => Complex.reCLM ((|t| : ℝ) : ℂ)) 0 :=
    Complex.reCLM.differentiableAt.comp (0 : ℝ) h4
  exact not_differentiableAt_abs_zero (by simpa using h5)

end Product

end ComplexVectorBundle.Connection
