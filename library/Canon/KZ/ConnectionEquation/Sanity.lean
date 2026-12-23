/-
Tests for differential equations of connection type.
-/
import Canon.KZ.ConnectionEquation
import Canon.Lemmas.KZ.ConnectionEquation
import Canon.Lemmas.KZ.ConnectionUniqueness
import Canon.Lemmas.KZ.PuncturedPlane
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tests for `GradedCompletion.IsConnectionSolution`

Closed forms: the differential of a smooth function and a constant form are closed, a closed
form on a normed space has a symmetric derivative, and `y dx` on the plane is not closed.

Solutions on a manifold: for a smooth function `f` and `c` of degree one, `exp (f c)` solves
`dF = (df c) · F`; the zero function is a solution; a solution times a constant element of the
completed algebra on the right is a solution.

Solutions on a normed space: the equation is the equation for the usual derivative, on the real
line an ordinary differential equation, and two solutions that agree at one point are equal.

Over the real line, with the free algebra on two variables `a` and `b`: `exp (t a)` and
`exp (t a) b` solve `dF = (dt a) · F`, while `b exp (t a)` and the constant `1` do not; the
solution with the value `1` at `0` is `exp (t a)`, with the term `t ^ 2 a ^ 2 / 2` in degree two;
with the forms `dt`, `2 dt` and the elements `a`, `b`, the function `exp (t (a + 2 b))` is a
solution and `exp (t (2 a + b))` is not; a function with a jump does not solve `dF = 0`, and a
function whose term of degree zero is not constant solves no equation of connection type.

Over the plane: the form `dx a + dy b` fails the condition of integrability `ω ∧ ω = 0`, and the
equation has no solution with the value `1` at the origin, while for `(dx + dy) a` the function
`exp ((x + y) a)` is a solution.

Connected manifolds and open subsets: two solutions on a connected manifold that agree at one
point are equal, so that every solution is the solution with the value `1` at a point times a
constant on the right; a solution restricts to every open subset.

The equation of Knizhnik and Zamolodchikov for two points, `dF = (dz / z c) · F` on the complex
plane without the origin: the form `dz / z` is closed and is not the differential of a function;
on the plane cut along the negative real half-line the solution with the value `1` at `1` is
`exp (log z c)`; on the whole plane without the origin every solution `F` has `c F₀ = 0` for its
term `F₀` of degree zero, so that for `c ≠ 0` no solution has the value `1` at `1`.  The equation
on the plane without the origin is an equation of connection type, with the zero solution, while
no equation of connection type on the plane has the form `y dx`.
-/

namespace GradedCompletion

namespace ConnectionSanity

open scoped Manifold ContDiff Topology

/-! ### Closed forms -/

section Closed

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]

/-- The differential of a smooth function is a closed form. -/
theorem isClosedOneForm_mfderiv {f : X → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) :
    IsClosedOneForm I fun x => mfderiv I 𝓘(ℝ, ℂ) f x :=
  fun x => ⟨Set.univ, isOpen_univ, Set.mem_univ x, f, hf.contMDiffOn, fun _ _ => rfl⟩

/-- A constant form on a normed space is closed. -/
theorem isClosedOneForm_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) : IsClosedOneForm 𝓘(ℝ, E) fun _ : E => L :=
  fun x => ⟨Set.univ, isOpen_univ, Set.mem_univ x, L, L.contMDiff.contMDiffOn,
    fun _ _ => L.mfderiv_eq⟩

/-- A closed form on a normed space has a symmetric derivative: its exterior differential
vanishes. -/
theorem fderiv_symm_of_isClosedOneForm {η : E → E →L[ℝ] ℂ} (h : IsClosedOneForm 𝓘(ℝ, E) η)
    (x u v : E) : fderiv ℝ η x u v = fderiv ℝ η x v u := by
  obtain ⟨U, hU, hxU, f, hf, hη⟩ := h x
  have hf' : ContDiffOn ℝ ∞ f U := contMDiffOn_iff_contDiffOn.1 hf
  have hfx : ContDiffAt ℝ ∞ f x := hf'.contDiffAt (hU.mem_nhds hxU)
  have heq : η =ᶠ[𝓝 x] fderiv ℝ f := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    rw [← hη y hy, mfderiv_eq_fderiv]
  rw [heq.fderiv_eq]
  exact hfx.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) u v

/-- The form `y dx` on the plane is not closed. -/
theorem not_isClosedOneForm_y_dx :
    ¬ IsClosedOneForm 𝓘(ℝ, ℝ × ℝ) fun q : ℝ × ℝ =>
      (q.2 : ℂ) • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
  intro h
  have h1 := fderiv_symm_of_isClosedOneForm h (0 : ℝ × ℝ) (0, 1) (1, 0)
  let Λ : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℂ :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
  have h2 : (fun q : ℝ × ℝ => (q.2 : ℂ) • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
      = Λ := by
    funext q
    rfl
  rw [h2, Λ.fderiv] at h1
  simp [Λ] at h1

end Closed

/-! ### Solutions on a manifold -/

section General

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]

/-- The zero function is a solution of every equation of connection type. -/
theorem isConnectionSolution_zero {p : ℕ}
    (θ : Fin p → {η : (x : X) → TangentSpace I x →L[ℝ] ℂ // IsClosedOneForm I η})
    (c : Fin p → 𝒜 1) : IsConnectionSolution I 𝒜 θ c fun _ => 0 := by
  intro φ d
  have key : ∀ x, HasMFDerivAt I 𝓘(ℝ, ℂ)
      (fun _ : X => φ (component 𝒜 d (0 : GradedCompletion 𝒜))) x
      (∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * 0)) • (θ j).1 x :
        TangentSpace I x →L[ℝ] ℂ) := by
    intro x
    have h0 : (∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * 0)) • (θ j).1 x :
        TangentSpace I x →L[ℝ] ℂ) = 0 := by
      ext v
      simp
    rw [h0]
    exact hasMFDerivAt_const _ x
  exact ⟨fun x => (key x).mdifferentiableAt, fun x => (key x).mfderiv⟩

/-- For a function `f` with differential `df` and `c` of degree one, the function `exp (f c)` is
a solution of the equation `dF = (df c) · F`. -/
theorem isConnectionSolution_exp (c : 𝒜 1) {f : X → ℂ}
    (θ : Fin 1 → {η : (x : X) → TangentSpace I x →L[ℝ] ℂ // IsClosedOneForm I η})
    (hθ : ∀ x, HasMFDerivAt I 𝓘(ℝ, ℂ) f x ((θ 0).1 x)) :
    IsConnectionSolution I 𝒜 θ (fun _ => c) fun x => exp (f x • ofHomogeneous 𝒜 1 c) := by
  intro φ d
  have key : ∀ x, HasMFDerivAt I 𝓘(ℝ, ℂ)
      (fun x => φ (component 𝒜 d (exp (f x • ofHomogeneous 𝒜 1 c)))) x
      (∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 c * exp (f x • ofHomogeneous 𝒜 1 c))) •
        (θ j).1 x : TangentSpace I x →L[ℝ] ℂ) := by
    intro x
    rw [Fin.sum_univ_one]
    rcases d with _ | d
    · have hfun : (fun x => φ (component 𝒜 0 (exp (f x • ofHomogeneous 𝒜 1 c)))) =
          fun _ => φ 1 := by
        funext y
        rw [component_exp_smul_ofHomogeneous_one]
        simp
      have h0 : (φ (component 𝒜 0 (ofHomogeneous 𝒜 1 c * exp (f x • ofHomogeneous 𝒜 1 c))) •
          (θ 0).1 x : TangentSpace I x →L[ℝ] ℂ) = 0 := by
        rw [KZAssociator.component_zero_ofHomogeneous_one_mul, map_zero]
        exact zero_smul ℂ ((θ 0).1 x)
      rw [hfun, h0]
      exact hasMFDerivAt_const _ x
    · have hfun : (fun x => φ (component 𝒜 (d + 1) (exp (f x • ofHomogeneous 𝒜 1 c)))) =
          fun x => (((d + 1).factorial : ℂ)⁻¹ * f x ^ (d + 1)) * φ ((c : A) ^ (d + 1)) := by
        funext y
        rw [component_exp_smul_ofHomogeneous_one, map_smul, smul_eq_mul]
      rw [hfun, component_succ_ofHomogeneous_one_mul_exp, map_smul, smul_eq_mul]
      exact hasMFDerivAt_inv_factorial_mul_pow_succ (hθ x) _ d
  exact ⟨fun x => (key x).mdifferentiableAt, fun x => (key x).mfderiv⟩

/-- For a smooth function `f` on a manifold and `c` of degree one, the function `exp (f c)` is a
solution of the equation `dF = (df c) · F`. -/
theorem isConnectionSolution_exp_mfderiv (c : 𝒜 1) {f : X → ℂ}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) :
    IsConnectionSolution I 𝒜
      (fun _ : Fin 1 => ⟨fun x => mfderiv I 𝓘(ℝ, ℂ) f x, isClosedOneForm_mfderiv hf⟩)
      (fun _ => c) fun x => exp (f x • ofHomogeneous 𝒜 1 c) :=
  isConnectionSolution_exp c _ fun x => (hf.mdifferentiable (by simp) x).hasMFDerivAt

/-- If `F` is a solution, then so is `F a` for every element `a` of the completed algebra. -/
theorem isConnectionSolution_mul_const {p : ℕ}
    {θ : Fin p → {η : (x : X) → TangentSpace I x →L[ℝ] ℂ // IsClosedOneForm I η}}
    {c : Fin p → 𝒜 1} {F : X → GradedCompletion 𝒜} (h : IsConnectionSolution I 𝒜 θ c F)
    (a : GradedCompletion 𝒜) : IsConnectionSolution I 𝒜 θ c fun x => F x * a := by
  intro φ d
  have key : ∀ x, HasMFDerivAt I 𝓘(ℝ, ℂ) (fun x => φ (component 𝒜 d (F x * a))) x
      (∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * (F x * a))) • (θ j).1 x :
        TangentSpace I x →L[ℝ] ℂ) := by
    intro x
    have h1 : ∀ q ∈ Finset.antidiagonal d, HasMFDerivAt I 𝓘(ℝ, ℂ)
        (fun x => φ (component 𝒜 q.1 (F x) * component 𝒜 q.2 a)) x
        (∑ j, φ (component 𝒜 q.1 (ofHomogeneous 𝒜 1 (c j) * F x) * component 𝒜 q.2 a) •
          (θ j).1 x : TangentSpace I x →L[ℝ] ℂ) := by
      intro q _
      have h2 := h (φ.comp (LinearMap.mulRight ℂ (component 𝒜 q.2 a))) q.1
      have h3 := (h2.1 x).hasMFDerivAt
      rw [h2.2 x] at h3
      exact h3
    have h4 := HasMFDerivAt.sum h1
    have h5 : (fun x => φ (component 𝒜 d (F x * a))) =
        ∑ q ∈ Finset.antidiagonal d, fun x => φ (component 𝒜 q.1 (F x) * component 𝒜 q.2 a) := by
      funext y
      rw [Finset.sum_apply, component_mul, map_sum]
    rw [h5]
    refine h4.congr_mfderiv ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul, ← map_sum, ← component_mul, mul_assoc]
  exact ⟨fun x => (key x).mdifferentiableAt, fun x => (key x).mfderiv⟩

end General

/-! ### Solutions on a normed space -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜] {p : ℕ}
  {c : Fin p → 𝒜 1} {F G : E → GradedCompletion 𝒜}

/-- On a normed space the equation is the equation for the usual derivative: every linear
coordinate of every term of `F` has at every point `x` the derivative
`∑ ω_j(x)` times the coordinate of the term of `c_j F(x)`. -/
theorem isConnectionSolution_iff_hasFDerivAt {η : Fin p → E → E →L[ℝ] ℂ}
    (hη : ∀ j, IsClosedOneForm 𝓘(ℝ, E) (η j)) :
    IsConnectionSolution 𝓘(ℝ, E) 𝒜 (fun j => ⟨η j, hη j⟩) c F ↔
      ∀ (φ : A →ₗ[ℂ] ℂ) (d : ℕ) (x : E), HasFDerivAt (fun y => φ (component 𝒜 d (F y)))
        (∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * F x)) • η j x) x := by
  constructor
  · intro h φ d x
    have h1 := ((h φ d).1 x).hasMFDerivAt
    rw [(h φ d).2 x] at h1
    exact hasMFDerivAt_iff_hasFDerivAt.1 h1
  · intro h φ d
    have key : ∀ x, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y => φ (component 𝒜 d (F y))) x
        (∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * F x)) • η j x :
          TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ) :=
      fun x => hasMFDerivAt_iff_hasFDerivAt.2 (h φ d x)
    exact ⟨fun x => (key x).mdifferentiableAt, fun x => (key x).mfderiv⟩

/-- Two solutions on a normed space that agree at one point are equal. -/
theorem eq_of_isConnectionSolution
    {θ : Fin p → {η : (x : E) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ // IsClosedOneForm 𝓘(ℝ, E) η}}
    (hF : IsConnectionSolution 𝓘(ℝ, E) 𝒜 θ c F)
    (hG : IsConnectionSolution 𝓘(ℝ, E) 𝒜 θ c G) {x₀ : E} (h : F x₀ = G x₀) : F = G := by
  have hF' := (isConnectionSolution_iff_hasFDerivAt (η := fun j x => (θ j).1 x)
    fun j => (θ j).2).1 hF
  have hG' := (isConnectionSolution_iff_hasFDerivAt (η := fun j x => (θ j).1 x)
    fun j => (θ j).2).1 hG
  have step : ∀ d, (∀ j x, component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * F x) =
      component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * G x)) →
      ∀ x, component 𝒜 d (F x) = component 𝒜 d (G x) := by
    intro d hc x
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro φ
    have h1 : ∀ y, HasFDerivAt
        (fun y => φ (component 𝒜 d (F y)) - φ (component 𝒜 d (G y))) (0 : E →L[ℝ] ℂ) y := by
      intro y
      have h2 := (hF' φ d y).sub (hG' φ d y)
      simp only [hc] at h2
      exact h2.congr_fderiv (sub_self _)
    have h3 := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun y => (h1 y).differentiableAt)
      (fun y => (h1 y).fderiv) x x₀
    simp only [h, sub_self] at h3
    rw [map_sub]
    exact h3
  have key : ∀ d x, component 𝒜 d (F x) = component 𝒜 d (G x) := by
    intro d
    induction d with
    | zero =>
      exact step 0 fun j x => by
        rw [KZAssociator.component_zero_ofHomogeneous_one_mul,
          KZAssociator.component_zero_ofHomogeneous_one_mul]
    | succ d ih =>
      exact step (d + 1) fun j x => by
        rw [KZAssociator.component_ofHomogeneous_one_mul,
          KZAssociator.component_ofHomogeneous_one_mul, ih x]
  funext x
  exact GradedCompletion.ext fun d => key d x

/-- On the real line the equation is an ordinary differential equation: the derivative of every
linear coordinate of every term of `F` is the same coordinate of the term of
`∑ ω_j(∂/∂t) c_j F`. -/
theorem isConnectionSolution_line_iff_hasDerivAt {η : Fin p → ℝ → ℝ →L[ℝ] ℂ}
    (hη : ∀ j, IsClosedOneForm 𝓘(ℝ, ℝ) (η j)) {F : ℝ → GradedCompletion 𝒜} :
    IsConnectionSolution 𝓘(ℝ, ℝ) 𝒜 (fun j => ⟨η j, hη j⟩) c F ↔
      ∀ (φ : A →ₗ[ℂ] ℂ) (d : ℕ) (t : ℝ), HasDerivAt (fun s => φ (component 𝒜 d (F s)))
        (∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * F t)) * η j t 1) t := by
  rw [isConnectionSolution_iff_hasFDerivAt]
  refine forall_congr' fun φ => forall_congr' fun d => forall_congr' fun t => ?_
  rw [hasFDerivAt_iff_hasDerivAt]
  have h : (∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * F t)) • η j t) 1 =
      ∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * F t)) * η j t 1 := by
    simp
  rw [h]

/-- The solution of `dF = (dt c) · F` on the real line with a given value at `0`. -/
theorem eq_exp_mul_of_isConnectionSolution_line (c : 𝒜 1)
    (h : IsClosedOneForm 𝓘(ℝ, ℝ) fun _ : ℝ => Complex.ofRealCLM) {F : ℝ → GradedCompletion 𝒜}
    (hF : IsConnectionSolution 𝓘(ℝ, ℝ) 𝒜 (fun _ : Fin 1 => ⟨fun _ => Complex.ofRealCLM, h⟩)
      (fun _ => c) F) (t : ℝ) :
    F t = exp ((t : ℂ) • ofHomogeneous 𝒜 1 c) * F 0 := by
  have h1 : IsConnectionSolution 𝓘(ℝ, ℝ) 𝒜 (fun _ : Fin 1 => ⟨fun _ => Complex.ofRealCLM, h⟩)
      (fun _ => c) fun t : ℝ => exp ((t : ℂ) • ofHomogeneous 𝒜 1 c) * F 0 :=
    isConnectionSolution_mul_const (isConnectionSolution_exp c _ (f := fun t : ℝ => (t : ℂ))
      fun _ => Complex.ofRealCLM.hasMFDerivAt) _
  exact congrFun (eq_of_isConnectionSolution hF h1 (x₀ := 0)
    (by rw [Complex.ofReal_zero, zero_smul, exp_zero, one_mul])) t

/-- A solution of the equation of the forms `dx`, `dy` and the elements `c₀`, `c₁` on the plane
is, along every horizontal line, a solution of the equation of the form `dt` and the element
`c₀`, and along every vertical line a solution of the equation of `dt` and `c₁`. -/
theorem isConnectionSolution_line_of_plane (c : Fin 2 → 𝒜 1)
    (h : ∀ j : Fin 2, IsClosedOneForm 𝓘(ℝ, ℝ × ℝ) fun _ : ℝ × ℝ => (Complex.ofRealCLM.comp
      (![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ] j) : ℝ × ℝ →L[ℝ] ℂ))
    {F : ℝ × ℝ → GradedCompletion 𝒜}
    (hF : IsConnectionSolution 𝓘(ℝ, ℝ × ℝ) 𝒜
      (fun j : Fin 2 => ⟨fun _ => (Complex.ofRealCLM.comp
        (![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ] j) : ℝ × ℝ →L[ℝ] ℂ),
        h j⟩) c F)
    (q : ℝ × ℝ) :
    IsConnectionSolution 𝓘(ℝ, ℝ) 𝒜
        (fun _ : Fin 1 => ⟨fun _ : ℝ => Complex.ofRealCLM, isClosedOneForm_const _⟩)
        (fun _ => c 0) (fun t : ℝ => F (t, q.2)) ∧
      IsConnectionSolution 𝓘(ℝ, ℝ) 𝒜
        (fun _ : Fin 1 => ⟨fun _ : ℝ => Complex.ofRealCLM, isClosedOneForm_const _⟩)
        (fun _ => c 1) (fun t : ℝ => F (q.1, t)) := by
  rw [isConnectionSolution_iff_hasFDerivAt] at hF
  rw [isConnectionSolution_line_iff_hasDerivAt, isConnectionSolution_line_iff_hasDerivAt]
  constructor
  · intro φ d t
    have h0 : HasDerivAt (fun s : ℝ => (s, q.2)) ((1 : ℝ), (0 : ℝ)) t :=
      HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t q.2)
    have h1 := (hF φ d (t, q.2)).comp_hasDerivAt t h0
    refine h1.congr_deriv ?_
    simp [Fin.sum_univ_two]
  · intro φ d t
    have h0 : HasDerivAt (fun s : ℝ => (q.1, s)) ((0 : ℝ), (1 : ℝ)) t :=
      HasDerivAt.prodMk (hasDerivAt_const t q.1) (hasDerivAt_id t)
    have h1 := (hF φ d (q.1, t)).comp_hasDerivAt t h0
    refine h1.congr_deriv ?_
    simp [Fin.sum_univ_two]

end NormedSpace

/-! ### The free algebra on two variables, over the real line -/

section Line

open FreeAlgebra (gradedPart gradedι wordCoord)

/-- On the real line, `exp (t a)` is a solution of the equation `dF = (dt a) · F`. -/
theorem isConnectionSolution_exp_line
    (h : IsClosedOneForm 𝓘(ℝ, ℝ) fun _ : ℝ => Complex.ofRealCLM) :
    IsConnectionSolution 𝓘(ℝ, ℝ) (gradedPart ℂ (Fin 2))
      (fun _ : Fin 1 => ⟨fun _ => Complex.ofRealCLM, h⟩) (fun _ => gradedι ℂ 0)
      fun t : ℝ => exp ((t : ℂ) • ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ 0)) :=
  isConnectionSolution_exp (gradedι ℂ 0) _ (f := fun t : ℝ => (t : ℂ)) fun _ =>
    Complex.ofRealCLM.hasMFDerivAt

/-- On the real line, `exp (t a) b` is a solution of the equation `dF = (dt a) · F`. -/
theorem isConnectionSolution_exp_mul_line
    (h : IsClosedOneForm 𝓘(ℝ, ℝ) fun _ : ℝ => Complex.ofRealCLM) :
    IsConnectionSolution 𝓘(ℝ, ℝ) (gradedPart ℂ (Fin 2))
      (fun _ : Fin 1 => ⟨fun _ => Complex.ofRealCLM, h⟩) (fun _ => gradedι ℂ 0)
      fun t : ℝ => exp ((t : ℂ) • ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ 0)) *
        ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ 1) :=
  isConnectionSolution_mul_const (isConnectionSolution_exp_line h) _

/-- On the real line, `b exp (t a)` is not a solution of the equation `dF = (dt a) · F`: the
factor `a` of the equation stands on the left. -/
theorem not_isConnectionSolution_mul_exp_line
    (h : IsClosedOneForm 𝓘(ℝ, ℝ) fun _ : ℝ => Complex.ofRealCLM) :
    ¬ IsConnectionSolution 𝓘(ℝ, ℝ) (gradedPart ℂ (Fin 2))
      (fun _ : Fin 1 => ⟨fun _ => Complex.ofRealCLM, h⟩) (fun _ => gradedι ℂ 0)
      fun t : ℝ => ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ 1) *
        exp ((t : ℂ) • ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ 0)) := by
  intro hs
  rw [isConnectionSolution_line_iff_hasDerivAt] at hs
  have h1 := hs (wordCoord ℂ (FreeMonoid.of 0 * FreeMonoid.of 1)) 2 0
  have hfun : (fun y : ℝ => wordCoord ℂ (FreeMonoid.of 0 * FreeMonoid.of 1)
      (component (gradedPart ℂ (Fin 2)) 2 (ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ 1) *
        exp ((y : ℂ) • ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ 0))))) =
      fun _ => 0 := by
    funext y
    rw [KZAssociator.component_ofHomogeneous_one_mul, component_exp_smul_ofHomogeneous_one,
      mul_smul_comm, map_smul, pow_one, pow_one, FreeAlgebra.coe_gradedι,
      FreeAlgebra.coe_gradedι, FreeAlgebra.wordCoord_of_mul_of_ι_mul_ι]
    simp
  rw [hfun] at h1
  have h2 := h1.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  rw [Fin.sum_univ_one, KZAssociator.component_ofHomogeneous_one_mul,
    KZAssociator.component_ofHomogeneous_one_mul, component_exp_smul_ofHomogeneous_one,
    FreeAlgebra.coe_gradedι, FreeAlgebra.coe_gradedι] at h2
  simp at h2

/-- The constant function `1` is not a solution of the equation `dF = (dt a) · F`. -/
theorem not_isConnectionSolution_one_line
    (h : IsClosedOneForm 𝓘(ℝ, ℝ) fun _ : ℝ => Complex.ofRealCLM) :
    ¬ IsConnectionSolution 𝓘(ℝ, ℝ) (gradedPart ℂ (Fin 2))
      (fun _ : Fin 1 => ⟨fun _ => Complex.ofRealCLM, h⟩) (fun _ => gradedι ℂ 0) fun _ => 1 := by
  intro hs
  rw [isConnectionSolution_line_iff_hasDerivAt] at hs
  have h1 := (hs (wordCoord ℂ (FreeMonoid.of 0)) 1 0).unique (hasDerivAt_const (0 : ℝ) _)
  rw [Fin.sum_univ_one, mul_one, component_ofHomogeneous_self, FreeAlgebra.coe_gradedι,
    FreeAlgebra.wordCoord_of_ι] at h1
  simp at h1

/-- A function with a jump is not a solution of the equation `dF = 0`, the equation without
forms. -/
theorem not_isConnectionSolution_step
    (θ : Fin 0 → {η : (t : ℝ) → TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] ℂ // IsClosedOneForm 𝓘(ℝ, ℝ) η})
    (c : Fin 0 → gradedPart ℂ (Fin 2) 1) :
    ¬ IsConnectionSolution 𝓘(ℝ, ℝ) (gradedPart ℂ (Fin 2)) θ c
      fun t : ℝ => if 0 ≤ t then 1 else 0 := by
  intro hs
  have hs' := (isConnectionSolution_line_iff_hasDerivAt (η := fun j x => (θ j).1 x)
    fun j => (θ j).2).1 hs
  have h1 := hs' (wordCoord ℂ 1) 0
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1
  have h2 : wordCoord ℂ 1 (component (gradedPart ℂ (Fin 2)) 0 (if (0 : ℝ) ≤ -1 then 1 else 0)) =
      wordCoord ℂ 1 (component (gradedPart ℂ (Fin 2)) 0 (if (0 : ℝ) ≤ 0 then 1 else 0)) :=
    is_const_of_deriv_eq_zero (fun y => (h1 y).differentiableAt) (fun y => (h1 y).deriv) (-1) 0
  rw [if_neg (by norm_num), if_pos le_rfl, map_zero, map_zero, component_zero_one,
    FreeAlgebra.wordCoord_one_one] at h2
  exact zero_ne_one h2

/-- The function `t ↦ t`, whose term of degree zero is not constant, is not a solution of any
equation of connection type on the real line. -/
theorem not_isConnectionSolution_ofReal_smul_one {p : ℕ}
    (θ : Fin p → {η : (t : ℝ) → TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] ℂ // IsClosedOneForm 𝓘(ℝ, ℝ) η})
    (c : Fin p → gradedPart ℂ (Fin 2) 1) :
    ¬ IsConnectionSolution 𝓘(ℝ, ℝ) (gradedPart ℂ (Fin 2)) θ c
      fun t : ℝ => (t : ℂ) • (1 : GradedCompletion (gradedPart ℂ (Fin 2))) := by
  intro hs
  have hs' := (isConnectionSolution_line_iff_hasDerivAt (η := fun j x => (θ j).1 x)
    fun j => (θ j).2).1 hs
  have h1 := hs' (wordCoord ℂ 1) 0 0
  have hfun : (fun s : ℝ => wordCoord ℂ 1 (component (gradedPart ℂ (Fin 2)) 0
      ((s : ℂ) • (1 : GradedCompletion (gradedPart ℂ (Fin 2)))))) = fun s : ℝ => (s : ℂ) := by
    funext s
    rw [map_smul, component_zero_one, map_smul, FreeAlgebra.wordCoord_one_one, smul_eq_mul,
      mul_one]
  rw [hfun] at h1
  simp only [KZAssociator.component_zero_ofHomogeneous_one_mul, map_zero, zero_mul,
    Finset.sum_const_zero] at h1
  have h2 : (0 : ℂ) = Complex.ofRealCLM 1 := h1.unique Complex.ofRealCLM.hasDerivAt
  simp at h2

/-- With the two forms `dt` and `2 dt` and the elements `a` and `b`, the function
`exp (t (a + 2 b))` is a solution. -/
theorem isConnectionSolution_exp_two_forms_line
    (h : ∀ j : Fin 2, IsClosedOneForm 𝓘(ℝ, ℝ) fun _ : ℝ => (![1, 2] j : ℂ) • Complex.ofRealCLM) :
    IsConnectionSolution 𝓘(ℝ, ℝ) (gradedPart ℂ (Fin 2))
      (fun j : Fin 2 => ⟨fun _ => (![1, 2] j : ℂ) • Complex.ofRealCLM, h j⟩)
      ![gradedι ℂ 0, gradedι ℂ 1]
      fun t : ℝ => exp ((t : ℂ) •
        ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ 0 + (2 : ℂ) • gradedι ℂ 1)) := by
  have h0 : IsConnectionSolution 𝓘(ℝ, ℝ) (gradedPart ℂ (Fin 2))
      (fun _ : Fin 1 => ⟨fun _ : ℝ => Complex.ofRealCLM, isClosedOneForm_const _⟩)
      (fun _ => gradedι ℂ 0 + (2 : ℂ) • gradedι ℂ 1)
      fun t : ℝ => exp ((t : ℂ) •
        ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ 0 + (2 : ℂ) • gradedι ℂ 1)) :=
    isConnectionSolution_exp _ _ (f := fun t : ℝ => (t : ℂ)) fun _ =>
      Complex.ofRealCLM.hasMFDerivAt
  rw [isConnectionSolution_line_iff_hasDerivAt] at h0 ⊢
  intro φ d t
  convert h0 φ d t using 1
  rw [Fin.sum_univ_two, Fin.sum_univ_one]
  simp [add_mul]
  ring

/-- With the two forms `dt` and `2 dt` and the elements `a` and `b`, the function
`exp (t (2 a + b))` is not a solution: each form goes with its own element. -/
theorem not_isConnectionSolution_exp_two_forms_line
    (h : ∀ j : Fin 2, IsClosedOneForm 𝓘(ℝ, ℝ) fun _ : ℝ => (![1, 2] j : ℂ) • Complex.ofRealCLM) :
    ¬ IsConnectionSolution 𝓘(ℝ, ℝ) (gradedPart ℂ (Fin 2))
      (fun j : Fin 2 => ⟨fun _ => (![1, 2] j : ℂ) • Complex.ofRealCLM, h j⟩)
      ![gradedι ℂ 0, gradedι ℂ 1]
      fun t : ℝ => exp ((t : ℂ) •
        ofHomogeneous (gradedPart ℂ (Fin 2)) 1 ((2 : ℂ) • gradedι ℂ 0 + gradedι ℂ 1)) := by
  intro hs
  rw [isConnectionSolution_line_iff_hasDerivAt] at hs
  have h1 := hs (wordCoord ℂ (FreeMonoid.of 0)) 1 0
  have hfun : (fun s : ℝ => wordCoord ℂ (FreeMonoid.of 0)
      (component (gradedPart ℂ (Fin 2)) 1 (exp ((s : ℂ) •
        ofHomogeneous (gradedPart ℂ (Fin 2)) 1 ((2 : ℂ) • gradedι ℂ 0 + gradedι ℂ 1))))) =
      fun s : ℝ => Complex.ofRealCLM s * 2 := by
    funext s
    rw [component_exp_smul_ofHomogeneous_one]
    simp
  rw [hfun] at h1
  have h2 := h1.unique (Complex.ofRealCLM.hasDerivAt.mul_const 2)
  rw [Fin.sum_univ_two, KZAssociator.component_ofHomogeneous_one_mul,
    KZAssociator.component_ofHomogeneous_one_mul, component_exp_smul_ofHomogeneous_one] at h2
  simp at h2

/-- The solution of `dF = (dt a) · F` on the real line with the value `1` at `0` is
`exp (t a)`. -/
theorem eq_exp_of_isConnectionSolution_line
    (h : IsClosedOneForm 𝓘(ℝ, ℝ) fun _ : ℝ => Complex.ofRealCLM)
    {F : ℝ → GradedCompletion (gradedPart ℂ (Fin 2))}
    (hF : IsConnectionSolution 𝓘(ℝ, ℝ) (gradedPart ℂ (Fin 2))
      (fun _ : Fin 1 => ⟨fun _ => Complex.ofRealCLM, h⟩) (fun _ => gradedι ℂ 0) F)
    (h0 : F 0 = 1) (t : ℝ) :
    F t = exp ((t : ℂ) • ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ 0)) :=
  by rw [eq_exp_mul_of_isConnectionSolution_line _ h hF t, h0, mul_one]

/-- The term of degree two of the solution of `dF = (dt a) · F` on the real line with the value
`1` at `0` is `t ^ 2 a ^ 2 / 2`. -/
theorem component_two_of_isConnectionSolution_line
    (h : IsClosedOneForm 𝓘(ℝ, ℝ) fun _ : ℝ => Complex.ofRealCLM)
    {F : ℝ → GradedCompletion (gradedPart ℂ (Fin 2))}
    (hF : IsConnectionSolution 𝓘(ℝ, ℝ) (gradedPart ℂ (Fin 2))
      (fun _ : Fin 1 => ⟨fun _ => Complex.ofRealCLM, h⟩) (fun _ => gradedι ℂ 0) F)
    (h0 : F 0 = 1) (t : ℝ) :
    component (gradedPart ℂ (Fin 2)) 2 (F t) =
      ((t : ℂ) ^ 2 / 2) • (FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 0) := by
  rw [eq_exp_of_isConnectionSolution_line h hF h0 t, component_exp_smul_ofHomogeneous_one,
    FreeAlgebra.coe_gradedι, pow_two (FreeAlgebra.ι ℂ (0 : Fin 2))]
  congr 1
  norm_num [Nat.factorial]
  ring

end Line

/-! ### The free algebra on two variables, over the plane -/

section Plane

open FreeAlgebra (gradedPart gradedι wordCoord)

/-- The form `dx a + dy b` on the plane, for the two free variables `a` and `b`, does not satisfy
the condition of integrability `ω ∧ ω = 0`: the equation has no solution with the value `1` at
the origin. -/
theorem not_isConnectionSolution_plane
    (h : ∀ j : Fin 2, IsClosedOneForm 𝓘(ℝ, ℝ × ℝ) fun _ : ℝ × ℝ => (Complex.ofRealCLM.comp
      (![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ] j) : ℝ × ℝ →L[ℝ] ℂ))
    (F : ℝ × ℝ → GradedCompletion (gradedPart ℂ (Fin 2))) (h0 : F 0 = 1) :
    ¬ IsConnectionSolution 𝓘(ℝ, ℝ × ℝ) (gradedPart ℂ (Fin 2))
      (fun j : Fin 2 => ⟨fun _ => (Complex.ofRealCLM.comp
        (![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ] j) : ℝ × ℝ →L[ℝ] ℂ),
        h j⟩) ![gradedι ℂ 0, gradedι ℂ 1] F := by
  intro hF
  have hx := fun q => (isConnectionSolution_line_of_plane _ h hF q).1
  have hy := fun q => (isConnectionSolution_line_of_plane _ h hF q).2
  have e1 := eq_exp_mul_of_isConnectionSolution_line _ _ (hx (0, 0)) 1
  have e2 := eq_exp_mul_of_isConnectionSolution_line _ _ (hy (1, 0)) 1
  have e3 := eq_exp_mul_of_isConnectionSolution_line _ _ (hy (0, 0)) 1
  have e4 := eq_exp_mul_of_isConnectionSolution_line _ _ (hx (0, 1)) 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one, one_smul,
    Prod.mk_zero_zero, h0, mul_one] at e1 e2 e3 e4
  rw [e1] at e2
  rw [e3, e2] at e4
  have key := congrArg (fun x => wordCoord ℂ (FreeMonoid.of 0 * FreeMonoid.of 1)
    (component (gradedPart ℂ (Fin 2)) 2 x)) e4
  have ha : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  simp only [component_mul, ha] at key
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at key
  simp only [component_exp_ofHomogeneous_one, FreeAlgebra.coe_gradedι, pow_zero, pow_one, pow_two,
    one_mul, mul_one, smul_mul_assoc, mul_smul_comm, map_smul, map_add,
    FreeAlgebra.wordCoord_of_mul_of_ι_mul_ι] at key
  simp at key

/-- With the forms `dx`, `dy` on the plane and the element `a` for both, the form
`ω = (dx + dy) a` satisfies `ω ∧ ω = 0`, and `exp ((x + y) a)` is a solution. -/
theorem isConnectionSolution_exp_plane
    (h : ∀ j : Fin 2, IsClosedOneForm 𝓘(ℝ, ℝ × ℝ) fun _ : ℝ × ℝ => (Complex.ofRealCLM.comp
      (![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ] j) : ℝ × ℝ →L[ℝ] ℂ)) :
    IsConnectionSolution 𝓘(ℝ, ℝ × ℝ) (gradedPart ℂ (Fin 2))
      (fun j : Fin 2 => ⟨fun _ => (Complex.ofRealCLM.comp
        (![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ] j) : ℝ × ℝ →L[ℝ] ℂ),
        h j⟩) (fun _ => gradedι ℂ 0)
      fun q : ℝ × ℝ => exp (((q.1 + q.2 : ℝ) : ℂ) •
        ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ 0)) := by
  have h0 : IsConnectionSolution 𝓘(ℝ, ℝ × ℝ) (gradedPart ℂ (Fin 2))
      (fun _ : Fin 1 => ⟨fun _ : ℝ × ℝ => (Complex.ofRealCLM.comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) : ℝ × ℝ →L[ℝ] ℂ),
        isClosedOneForm_const _⟩) (fun _ => gradedι ℂ 0)
      fun q : ℝ × ℝ => exp (((q.1 + q.2 : ℝ) : ℂ) •
        ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ 0)) :=
    isConnectionSolution_exp _ _ (f := fun q : ℝ × ℝ => ((q.1 + q.2 : ℝ) : ℂ)) fun _ =>
      (Complex.ofRealCLM.comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)).hasMFDerivAt
  rw [isConnectionSolution_iff_hasFDerivAt] at h0 ⊢
  intro φ d x
  refine (h0 φ d x).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [Fin.sum_univ_two]

end Plane

/-! ### Connected manifolds and open subsets -/

section Connected

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜] {p : ℕ}
  {θ : Fin p → {η : (x : X) → TangentSpace I x →L[ℝ] ℂ // IsClosedOneForm I η}}
  {c : Fin p → 𝒜 1} {F G : X → GradedCompletion 𝒜}

/-- Two solutions on a connected manifold that agree at one point are equal. -/
theorem eq_of_isConnectionSolution_of_preconnectedSpace [PreconnectedSpace X]
    (hF : IsConnectionSolution I 𝒜 θ c F) (hG : IsConnectionSolution I 𝒜 θ c G) {x₀ : X}
    (h : F x₀ = G x₀) : F = G :=
  hF.eq_of_apply_eq hG h

/-- On a connected manifold every solution is the solution with the value `1` at a point `x₀`,
multiplied on the right by its own value at `x₀`. -/
theorem eq_mul_apply_of_isConnectionSolution [PreconnectedSpace X]
    (hF : IsConnectionSolution I 𝒜 θ c F) (hG : IsConnectionSolution I 𝒜 θ c G) {x₀ : X}
    (h : F x₀ = 1) (x : X) : G x = F x * G x₀ :=
  congrFun (hG.eq_of_apply_eq (isConnectionSolution_mul_const hF (G x₀))
    (by rw [h, one_mul])) x

/-- A solution restricts to a solution on every open subset of the manifold, for the restricted
forms. -/
theorem isConnectionSolution_restrict (U : TopologicalSpace.Opens X)
    (hη : ∀ j, IsClosedOneForm I fun y : U => ((θ j).1 y : TangentSpace I y →L[ℝ] ℂ))
    (h : IsConnectionSolution I 𝒜 θ c F) :
    IsConnectionSolution I 𝒜 (fun j => ⟨fun y : U => ((θ j).1 y : TangentSpace I y →L[ℝ] ℂ),
      hη j⟩) c fun y : U => F y :=
  h.restrict U

end Connected

/-! ### The plane without the origin: the equation for two points -/

section Punctured

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]

/-- On every open subset of the complex plane without the origin, the form `dz / z` is closed:
near a point `z₀` it is the differential of `log (z / z₀)`. -/
theorem isClosedOneForm_inv (U : TopologicalSpace.Opens ℂ) (hU : ∀ z : U, (z : ℂ) ≠ 0) :
    IsClosedOneForm 𝓘(ℝ, ℂ) fun z : U =>
      (ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹ : ℂ →L[ℝ] ℂ) := by
  intro z
  refine ⟨{w : U | (w : ℂ) / z ∈ Complex.slitPlane}, KZ.isOpen_setOf_div_mem_slitPlane U z, ?_,
    fun w : U => Complex.log (w / z), KZ.contMDiffOn_log_div U z,
    fun w hw => (KZ.hasMFDerivAt_log_div U z hw).mfderiv⟩
  show (z : ℂ) / z ∈ Complex.slitPlane
  rw [div_self (hU z)]
  exact Complex.one_mem_slitPlane

/-- On the complex plane without the origin, the closed form `dz / z` is not the differential of
a function. -/
theorem not_exists_mfderiv_eq_inv :
    ¬ ∃ f : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) → ℂ,
      MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f ∧ ∀ z, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z =
        (ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹ : ℂ →L[ℝ] ℂ) := by
  rintro ⟨f, hf, hf'⟩
  refine KZ.not_exists_hasMFDerivAt_inv ⟨f, fun z => ?_⟩
  have h := (hf z).hasMFDerivAt
  rwa [hf' z] at h

/-- The equation for two points on the plane cut along the negative real half-line: the
function `exp (log z c)` is a solution of `dF = (dz / z c) · F`. -/
theorem isConnectionSolution_exp_log_slitPlane (c : 𝒜 1)
    (h : IsClosedOneForm 𝓘(ℝ, ℂ)
      fun z : (⟨Complex.slitPlane, Complex.isOpen_slitPlane⟩ : TopologicalSpace.Opens ℂ) =>
        (ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹ : ℂ →L[ℝ] ℂ)) :
    IsConnectionSolution 𝓘(ℝ, ℂ) 𝒜 (fun _ : Fin 1 => ⟨_, h⟩) (fun _ => c)
      fun z : (⟨Complex.slitPlane, Complex.isOpen_slitPlane⟩ : TopologicalSpace.Opens ℂ) =>
        exp (Complex.log z • ofHomogeneous 𝒜 1 c) :=
  isConnectionSolution_exp c _ fun z => by
    have h1 := KZ.hasMFDerivAt_log_div ⟨Complex.slitPlane, Complex.isOpen_slitPlane⟩ 1 (z := z)
      (by rw [div_one]; exact z.2)
    have hfun : (fun w : (⟨Complex.slitPlane, Complex.isOpen_slitPlane⟩ :
        TopologicalSpace.Opens ℂ) => Complex.log (w / 1)) =
        fun w : (⟨Complex.slitPlane, Complex.isOpen_slitPlane⟩ : TopologicalSpace.Opens ℂ) =>
          Complex.log w := by
      funext w
      rw [div_one]
    rw [hfun] at h1
    exact h1

/-- On the plane cut along the negative real half-line, the solution of `dF = (dz / z c) · F`
with the value `1` at the point `1` is `exp (log z c)`. -/
theorem eq_exp_log_of_isConnectionSolution_slitPlane (c : 𝒜 1)
    (h : IsClosedOneForm 𝓘(ℝ, ℂ)
      fun z : (⟨Complex.slitPlane, Complex.isOpen_slitPlane⟩ : TopologicalSpace.Opens ℂ) =>
        (ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹ : ℂ →L[ℝ] ℂ))
    {F : (⟨Complex.slitPlane, Complex.isOpen_slitPlane⟩ : TopologicalSpace.Opens ℂ) →
      GradedCompletion 𝒜}
    (hF : IsConnectionSolution 𝓘(ℝ, ℂ) 𝒜 (fun _ : Fin 1 => ⟨_, h⟩) (fun _ => c) F)
    (h1 : F ⟨1, Complex.one_mem_slitPlane⟩ = 1)
    (z : (⟨Complex.slitPlane, Complex.isOpen_slitPlane⟩ : TopologicalSpace.Opens ℂ)) :
    F z = exp (Complex.log z • ofHomogeneous 𝒜 1 c) := by
  have : PreconnectedSpace
      (⟨Complex.slitPlane, Complex.isOpen_slitPlane⟩ : TopologicalSpace.Opens ℂ) :=
    KZ.preconnectedSpace_slitPlane
  refine congrFun (hF.eq_of_apply_eq (isConnectionSolution_exp_log_slitPlane c h)
    (x₀ := ⟨1, Complex.one_mem_slitPlane⟩) ?_) z
  rw [h1, Complex.log_one, zero_smul, exp_zero]

/-- On the whole plane without the origin, every solution `F` of `dF = (dz / z c) · F` has
`c F₀ = 0` for its term `F₀` of degree zero: otherwise a linear coordinate of the term of degree
one would be a function with the differential `dz / z`. -/
theorem coe_mul_component_zero_of_isConnectionSolution_punctured (c : 𝒜 1)
    (h : IsClosedOneForm 𝓘(ℝ, ℂ)
      fun z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) =>
        (ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹ : ℂ →L[ℝ] ℂ))
    {F : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) → GradedCompletion 𝒜}
    (hF : IsConnectionSolution 𝓘(ℝ, ℂ) 𝒜 (fun _ : Fin 1 => ⟨_, h⟩) (fun _ => c) F)
    (z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ)) :
    (c : A) * component 𝒜 0 (F z) = 0 := by
  by_contra hne
  obtain ⟨φ, hφ⟩ : ∃ φ : A →ₗ[ℂ] ℂ, φ ((c : A) * component 𝒜 0 (F z)) ≠ 0 := by
    by_contra hall
    exact hne ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ =>
      by_contra fun hφ => hall ⟨φ, hφ⟩)
  have : PreconnectedSpace (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) :=
    KZ.preconnectedSpace_puncturedPlane
  have hconst : ∀ w, φ ((c : A) * component 𝒜 0 (F w)) =
      φ ((c : A) * component 𝒜 0 (F z)) := by
    intro w
    have h0 := hF (φ.comp (LinearMap.mulLeft ℂ (c : A))) 0
    refine Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected isOpen_univ isPreconnected_univ
      (s := fun w => φ ((c : A) * component 𝒜 0 (F w))) (fun y _ => h0.1 y) (fun y _ => ?_)
      (Set.mem_univ w) (Set.mem_univ z)
    have h2 := h0.2 y
    rw [Fin.sum_univ_one, KZAssociator.component_zero_ofHomogeneous_one_mul, map_zero] at h2
    rw [show (fun w => φ ((c : A) * component 𝒜 0 (F w))) =
      fun x => (φ.comp (LinearMap.mulLeft ℂ (c : A))) (component 𝒜 0 (F x)) from rfl, h2]
    exact zero_smul ℂ (ContinuousLinearMap.mul ℝ ℂ (y : ℂ)⁻¹ : ℂ →L[ℝ] ℂ)
  refine KZ.not_exists_hasMFDerivAt_inv
    ⟨fun w => (φ ((c : A) * component 𝒜 0 (F z)))⁻¹ * φ (component 𝒜 1 (F w)), fun w => ?_⟩
  have h1 := hF φ 1
  have h2 := (h1.1 w).hasMFDerivAt
  rw [h1.2 w, Fin.sum_univ_one,
    show component 𝒜 1 (ofHomogeneous 𝒜 1 c * F w) = (c : A) * component 𝒜 0 (F w) from
      KZAssociator.component_ofHomogeneous_one_mul c (F w) 0, hconst w] at h2
  have h3 := (ContinuousLinearMap.mul ℝ ℂ
    (φ ((c : A) * component 𝒜 0 (F z)))⁻¹).hasMFDerivAt.comp w h2
  refine h3.congr_mfderiv (ContinuousLinearMap.ext fun (v : ℂ) => ?_)
  change (φ ((c : A) * component 𝒜 0 (F z)))⁻¹ *
    (φ ((c : A) * component 𝒜 0 (F z)) * ((w : ℂ)⁻¹ * v)) = (w : ℂ)⁻¹ * v
  rw [inv_mul_cancel_left₀ hφ]

/-- On the whole plane without the origin and for `c ≠ 0`, no solution of
`dF = (dz / z c) · F` has the value `1` at the point `1`: continuation once around the origin
does not come back to the same solution. -/
theorem not_isConnectionSolution_punctured (c : 𝒜 1) (hc : (c : A) ≠ 0)
    (h : IsClosedOneForm 𝓘(ℝ, ℂ)
      fun z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) =>
        (ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹ : ℂ →L[ℝ] ℂ))
    {F : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) → GradedCompletion 𝒜}
    (hF : IsConnectionSolution 𝓘(ℝ, ℂ) 𝒜 (fun _ : Fin 1 => ⟨_, h⟩) (fun _ => c) F) :
    F ⟨1, one_ne_zero⟩ ≠ 1 := by
  intro h1
  have h2 := coe_mul_component_zero_of_isConnectionSolution_punctured c h hF ⟨1, one_ne_zero⟩
  rw [h1, component_zero_one, mul_one] at h2
  exact hc h2

/-- The equation for two points on the complex plane without the origin is an equation of
connection type, since the form `dz / z` is closed there, and the zero function solves it. -/
theorem exists_isConnectionSolution_punctured (c : 𝒜 1) :
    ∃ (θ : Fin 1 → {η : (z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ)) →
        TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℂ // IsClosedOneForm 𝓘(ℝ, ℂ) η})
      (F : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) → GradedCompletion 𝒜),
      (∀ z, (θ 0).1 z = (ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹ : ℂ →L[ℝ] ℂ)) ∧
        IsConnectionSolution 𝓘(ℝ, ℂ) 𝒜 θ (fun _ => c) F :=
  ⟨fun _ => ⟨_, isClosedOneForm_inv ⟨{0}ᶜ, isOpen_compl_singleton⟩ fun z => z.2⟩, fun _ => 0,
    fun _ => rfl, isConnectionSolution_zero _ _⟩

/-- No equation of connection type on the plane has the form `y dx`, which is not closed,
whatever the element `c` and the unknown `F`. -/
theorem not_exists_isConnectionSolution_y_dx :
    ¬ ∃ (θ : Fin 1 → {η : (q : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) q →L[ℝ] ℂ //
        IsClosedOneForm 𝓘(ℝ, ℝ × ℝ) η}) (c : Fin 1 → 𝒜 1) (F : ℝ × ℝ → GradedCompletion 𝒜),
      (∀ q, (θ 0).1 q =
        (q.2 : ℂ) • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) ∧
        IsConnectionSolution 𝓘(ℝ, ℝ × ℝ) 𝒜 θ c F := by
  rintro ⟨θ, c, F, hθ, -⟩
  have h := (θ 0).2
  rw [show (θ 0).1 = fun q : ℝ × ℝ =>
    (q.2 : ℂ) • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) from funext hθ] at h
  exact not_isClosedOneForm_y_dx h

end Punctured

end ConnectionSanity

end GradedCompletion
