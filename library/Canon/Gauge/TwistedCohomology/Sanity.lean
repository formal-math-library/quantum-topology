/-
Tests for the covariant exterior derivative of a connection and its cohomology.
-/
import Canon.Gauge.TwistedCohomology
import Canon.Gauge.Irreducible
import Canon.Lemmas.Gauge.PlaneConnection
import Canon.Gauge.Irreducible.Witnesses.MaurerCartanStabilizer
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Gauge.TorusCohomology
import Canon.Lemmas.Gauge.CohomologyInvariance
import Canon.Lemmas.Gauge.CovariantSquare
import Canon.Lemmas.Gauge.VectorSpace
import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.SU2Rep.Invariants
import Canon.Lemmas.ComplementaryLemmas.TwistedUnits
import Canon.Manifold.DifferentialForm.Sanity
import Canon.Gauge.GaugeEquivalence.Sanity

/-!
# Tests for `Gauge.Connection.covariantExtDeriv` and `Gauge.Connection.twistedCohomology`

The covariant exterior derivative is computed on functions (`d_A f = df + [A, f]`) and on
one-forms, it is the exterior derivative for the trivial connection, and it squares to zero for a
flat connection; on a constant function `Y` its square is the bracket `[F_A, Y]` with the
curvature, so that an `SU(2)`-connection is flat exactly when `d_A ∘ d_A = 0`.  Where a form
is not differentiable, `d_A η` is the bracket `[A ∧ η]` alone.  It satisfies the Leibniz rules
`d_A (f η) = df ∧ η + f d_A η` for a real function `f` and a form `η` of any degree, and
`d B(f, g) = B(d_A f, g) + B(f, d_A g)` for the invariant form `B(X, Y) = tr (X Y)`.  For `SU(n)`
it maps forms with values in the Lie algebra to forms with values in the Lie algebra, so that for
a flat connection the coboundaries are closed forms with values in the Lie algebra.

The cohomology `H^0` is the space of functions `f` with `d_A f = 0`; in positive degree two
closed forms have the same class exactly when they differ by some `d_A ζ`.  For the trivial
connection on a connected manifold `H^0` is the Lie algebra, of dimension three for `SU(2)`, and
the cohomology vanishes above the dimension of the manifold and for a group with zero Lie
algebra.  The curvature of `A + a` is `F_A + d_A a + [a ∧ a]`: to first order the closed
one-forms are the deformations of a flat connection among the flat connections.  For the units
of a finite-dimensional algebra, which form a Lie group, the covariant exterior derivative is
`LieGroup.twistedDiff`, and the cohomology is isomorphic to `LieGroup.twistedCohomology`.  For an
irreducible `SU(2)`-connection on a connected manifold `H^0` vanishes, as for
the connection `(x i + x² j) dy` on the plane.  The covariant exterior derivative is gauge
covariant, `d_{A'} (g⁻¹ η g) = g⁻¹ (d_A η) g`, and gauge equivalent connections have isomorphic
cohomology in every degree; for `SU(2)` on a connected manifold `H^0` embeds into the Lie algebra
and `h^0 ≤ 3`.  For
the trivial connection the cohomology of degree one vanishes on the real line, where every
one-form is the derivative of a function; on the flat torus of dimension `d` it is the space of
the one-forms with constant coefficients in the Lie algebra, so that `h^1 = 3 d` for `SU(2)`, and
`h^1 = 9` on the torus of dimension three.  On closed
three-manifolds: `h^0 = 3` for the flat connection `J dx₁` on the three-sphere, `h^0 = 1` for the
flat connection `θ J dx₀` on the flat torus when `sin θ ≠ 0`, and `h^0 = 0` for the connection
`(cos (2π x₁) J + sin (2π x₁) K) dx₂` on the flat torus.  For the flat connection induced by the
form `x⁻¹ dx` of the unit quaternions, `h^0 = 0` on the Poincaré homology sphere and `h^0 = 3`
on the real projective three-space.
-/

namespace Gauge.TwistedCohomologySanity

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Matrix.Norms.L2Operator Quaternion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-! ### The covariant exterior derivative -/

/-- The bracket used by the covariant exterior derivative is the commutator. -/
theorem commutator_apply (X Y : 𝔸) : commutator 𝔸 X Y = X * Y - Y * X :=
  rfl

/-- The commutator is the Lie bracket that Mathlib puts on the ring `𝔸`. -/
theorem commutator_eq_lie (X Y : 𝔸) : commutator 𝔸 X Y = ⁅X, Y⁆ :=
  (commutator_apply X Y).trans (Ring.lie_def X Y).symm

/-- On a form `η` of degree zero, that is a function, `d_A η = dη + [A, η]`: on a tangent vector
`v` the value is `dη v + (A v * η - η * A v)`. -/
theorem covariantExtDeriv_apply_zero (A : Connection I M G)
    (η : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸) (x : M) (v : TangentSpace I x) :
    A.covariantExtDeriv η x ![v] =
      Manifold.extDeriv I η x ![v] + (A x ![v] * η x ![] - η x ![] * A x ![v]) := by
  change Manifold.extDeriv I η x ![v] + Manifold.wedgeOne I (commutator 𝔸) A.toFun η x ![v] = _
  rw [Manifold.wedgeOne_apply_zero]
  rfl

/-- For a differentiable function `f` with values in the algebra, `d_A f = df + [A, f]`, where
`df` is the derivative of `f`. -/
theorem covariantExtDeriv_function (A : Connection I M G) (f : M → 𝔸) (x : M)
    (hf : MDifferentiableAt I 𝓘(ℝ, 𝔸) f x) (v : TangentSpace I x) :
    A.covariantExtDeriv
        (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y)) x
        ![v] =
      NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, 𝔸) f x v) +
        (A x ![v] * f x - f x * A x ![v]) := by
  rw [covariantExtDeriv_apply_zero, Manifold.extDeriv_constOfIsEmpty_apply f x hf v]
  rfl

/-- On a one-form `η`, the value of `d_A η` on tangent vectors `u`, `w` is
`dη (u, w) + [A u, η w] - [A w, η u]`. -/
theorem covariantExtDeriv_apply_one (A : Connection I M G)
    (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸) (x : M) (u w : TangentSpace I x) :
    A.covariantExtDeriv η x ![u, w] =
      Manifold.extDeriv I η x ![u, w] + ((A x ![u] * η x ![w] - η x ![w] * A x ![u]) -
        (A x ![w] * η x ![u] - η x ![u] * A x ![w])) := by
  change Manifold.extDeriv I η x ![u, w] +
    Manifold.wedgeOne I (commutator 𝔸) A.toFun η x ![u, w] = _
  rw [Manifold.wedgeOne_apply_one]
  rfl

/-- For the trivial connection the covariant exterior derivative is the exterior derivative. -/
theorem covariantExtDeriv_trivial {k : ℕ} (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) :
    (Connection.trivial I M G).covariantExtDeriv η = Manifold.extDeriv I η := by
  change Manifold.extDeriv I η + Manifold.wedgeOne I (commutator 𝔸)
    (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸) η = _
  rw [Manifold.wedgeOne_zero_left, add_zero]

/-- The covariant exterior derivative is additive on smooth forms. -/
theorem covariantExtDeriv_add (A : Connection I M G) {k : ℕ}
    {η₁ η₂ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸} (h₁ : Manifold.IsSmoothForm I η₁)
    (h₂ : Manifold.IsSmoothForm I η₂) :
    A.covariantExtDeriv (η₁ + η₂) = A.covariantExtDeriv η₁ + A.covariantExtDeriv η₂ := by
  simp only [Connection.covariantExtDeriv, Manifold.extDeriv_add h₁ h₂,
    Manifold.wedgeOne_add_right]
  abel

/-- The covariant exterior derivative commutes with multiplication by real numbers. -/
theorem covariantExtDeriv_smul (A : Connection I M G) {k : ℕ} (c : ℝ)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) :
    A.covariantExtDeriv (c • η) = c • A.covariantExtDeriv η := by
  simp only [Connection.covariantExtDeriv, Manifold.extDeriv_smul, Manifold.wedgeOne_smul_right,
    smul_add]

/-- For a flat connection the covariant exterior derivative squares to zero on smooth forms: the
forms with the maps `d_A` make a complex. -/
theorem covariantExtDeriv_covariantExtDeriv {A : Connection I M G} (hA : A.IsFlat) {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸} (hη : Manifold.IsSmoothForm I η) :
    A.covariantExtDeriv (A.covariantExtDeriv η) = 0 :=
  hA.extDeriv_add_wedgeOne_commutator_twice hη

/-- For the connection `X dt` on the real line and a constant function `Y`, the covariant
exterior derivative is `[X, Y] dt`. -/
theorem covariantExtDeriv_line_const (X Y : 𝔸) (hX : X ∈ lieAlgebra G) (t v : ℝ) :
    (Connection.line X hX).covariantExtDeriv
        (fun s : ℝ => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, ℝ) s) (Fin 0) Y)
        t ![v] = v • (X * Y - Y * X) := by
  refine (covariantExtDeriv_apply_zero (Connection.line X hX) _ t v).trans ?_
  rw [Manifold.extDeriv_constOfIsEmpty_const]
  change (0 : 𝔸) + (v • X * Y - Y * (v • X)) = v • (X * Y - Y * X)
  simp [smul_sub]

/-- An `SU(2)` example on the real line: for the connection `i dt` and the constant function `j`,
the covariant exterior derivative is `2 k dt`, where `i`, `j`, `k` are the matrices of
coordinates `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)` of the Lie algebra. -/
theorem covariantExtDeriv_line_su2 :
    (Connection.line (SU2Rep.su2Mat 1 0 0) (su2Mat_mem_lieAlgebra 1 0 0)).covariantExtDeriv
        (fun s : ℝ => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, ℝ) s) (Fin 0)
          (SU2Rep.su2Mat 0 1 0)) 0 ![1] = SU2Rep.su2Mat 0 0 2 := by
  refine (covariantExtDeriv_line_const _ _ _ 0 1).trans ?_
  rw [su2Mat_commutator]
  simp

/-- There is an `SU(2)`-connection on the real line with form `diag(i, -i) dt`. -/
theorem exists_connection_line_su2 :
    ∃ A : Connection 𝓘(ℝ, ℝ) ℝ (Matrix.specialUnitaryGroup (Fin 2) ℂ), ∀ t v : ℝ,
      A t ![v] = v • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨Connection.line (SU2Rep.su2Mat 1 0 0) (su2Mat_mem_lieAlgebra 1 0 0), fun t v => by
    rw [← su2Mat_one_zero_zero]
    rfl⟩

/-- The same example with explicit matrices: for an `SU(2)`-connection `A` on the real line with
form `diag(i, -i) dt` and the constant function with value the rotation matrix of rows `0, 1` and
`-1, 0`, the form `d_A f = df + [A, f]` takes on the vector `1` at the point `0` the value with
rows `0, 2i` and `2i, 0`. -/
theorem covariantExtDeriv_su2_explicit
    (A : Connection 𝓘(ℝ, ℝ) ℝ (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ t v : ℝ, A t ![v] = v • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) :
    A.covariantExtDeriv
        (fun s : ℝ => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, ℝ) s) (Fin 0)
          (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) 0 ![1] =
      !![0, 2 * Complex.I; 2 * Complex.I, 0] := by
  have hAeq : A = Connection.line (SU2Rep.su2Mat 1 0 0) (su2Mat_mem_lieAlgebra 1 0 0) :=
    Connection.ext_apply fun t v => (hA t v).trans (by
      rw [← su2Mat_one_zero_zero]
      rfl)
  rw [hAeq, ← su2Mat_zero_one_zero]
  refine covariantExtDeriv_line_su2.trans ?_
  rw [su2Mat_zero_zero]
  norm_num

/-- For the trivial connection on the real line and the function `t ↦ t • X`, the covariant
exterior derivative is `X dt`. -/
theorem covariantExtDeriv_trivial_linear (X : 𝔸) (t v : ℝ) :
    (Connection.trivial 𝓘(ℝ, ℝ) ℝ G).covariantExtDeriv
        (fun s : ℝ => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, ℝ) s) (Fin 0)
          (s • X)) t ![v] = v • X := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔸) (fun s : ℝ => s • X) t :=
    (ContinuousLinearMap.toSpanSingleton ℝ X).differentiableAt.mdifferentiableAt
  rw [covariantExtDeriv_trivial]
  refine (Manifold.extDeriv_constOfIsEmpty_apply (fun s : ℝ => s • X) t hd v).trans ?_
  rw [mfderiv_eq_fderiv]
  exact congrArg (fun L : ℝ →L[ℝ] 𝔸 => L v) (ContinuousLinearMap.toSpanSingleton ℝ X).fderiv

/-- An `SU(2)` example: for the trivial connection on the real line and the function `t ↦ t i`,
the covariant exterior derivative is `i dt`. -/
theorem covariantExtDeriv_trivial_su2 :
    (Connection.trivial 𝓘(ℝ, ℝ) ℝ (Matrix.specialUnitaryGroup (Fin 2) ℂ)).covariantExtDeriv
        (fun s : ℝ => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, ℝ) s) (Fin 0)
          (s • SU2Rep.su2Mat 1 0 0)) 0 ![1] = SU2Rep.su2Mat 1 0 0 := by
  refine (covariantExtDeriv_trivial_linear _ 0 1).trans ?_
  rw [one_smul]

/-- The default value: at a point `x` where the form `η`, read in the chart at `x`, is not
differentiable, the exterior derivative is zero and `d_A η = [A ∧ η]`. -/
theorem covariantExtDeriv_of_not_differentiableWithinAt (A : Connection I M G) {k : ℕ}
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) (x : M)
    (h : ¬ DifferentiableWithinAt ℝ (Manifold.formInChartB I x η) (Set.range I)
      (extChartAt I x x)) :
    A.covariantExtDeriv η x = Manifold.wedgeOne I (commutator 𝔸) A.toFun η x := by
  have h0 : Manifold.extDeriv I η x = 0 := by
    change ContinuousAlternatingMap.alternatizeUncurryFin
      (fderivWithin ℝ (Manifold.formInChartB I x η) (Set.range I) (extChartAt I x x)) = 0
    rw [fderivWithin_zero_of_not_differentiableWithinAt h]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E 𝔸)
  change Manifold.extDeriv I η x + Manifold.wedgeOne I (commutator 𝔸) A.toFun η x = _
  rw [h0, zero_add]

/-- The Leibniz rule of twisted de Rham theory in degree zero.  Let `τ` be a trace on `𝔸`, a
continuous linear map with `τ (X * Y) = τ (Y * X)`, so that `B(X, Y) = τ (X * Y)` is an invariant
bilinear form.  For smooth functions `f` and `g` and every connection `A`,
`d B(f, g) = B(d_A f, g) + B(f, d_A g)`. -/
theorem extDeriv_trace_mul (A : Connection I M G) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (τ : 𝔸 →L[ℝ] V) (hτ : ∀ X Y : 𝔸, τ (X * Y) = τ (Y * X)) {f g : M → 𝔸}
    (hf : ContMDiff I 𝓘(ℝ, 𝔸) ∞ f) (hg : ContMDiff I 𝓘(ℝ, 𝔸) ∞ g) (x : M)
    (v : TangentSpace I x) :
    Manifold.extDeriv I (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y)
        (Fin 0) (τ (f y * g y))) x ![v] =
      τ (A.covariantExtDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ
          (TangentSpace I y) (Fin 0) (f y)) x ![v] * g x) +
        τ (f x * A.covariantExtDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ
          (TangentSpace I y) (Fin 0) (g y)) x ![v]) := by
  have hfd : MDifferentiableAt I 𝓘(ℝ, 𝔸) f x := (hf x).mdifferentiableAt (by simp)
  have hgd : MDifferentiableAt I 𝓘(ℝ, 𝔸) g x := (hg x).mdifferentiableAt (by simp)
  have hmul := hfd.hasMFDerivAt.mul' hgd.hasMFDerivAt
  have hτd : HasMFDerivAt 𝓘(ℝ, 𝔸) 𝓘(ℝ, V) τ ((f * g) x) τ := τ.hasMFDerivAt
  have hcomp := hτd.comp x hmul
  have hd : MDifferentiableAt I 𝓘(ℝ, V) (fun y => τ (f y * g y)) x := hcomp.mdifferentiableAt
  rw [Manifold.extDeriv_constOfIsEmpty_apply (fun y => τ (f y * g y)) x hd v,
    covariantExtDeriv_function A f x hfd v, covariantExtDeriv_function A g x hgd v]
  have e1 : mfderiv I 𝓘(ℝ, V) (fun y => τ (f y * g y)) x v =
      τ (f x * NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, 𝔸) g x v) +
        NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, 𝔸) f x v) * g x) :=
    congrArg (fun L : TangentSpace I x →L[ℝ] V => L v) hcomp.mfderiv
  rw [e1]
  have e2 : τ (A x ![v] * f x * g x) = τ (f x * g x * A x ![v]) := by
    rw [mul_assoc, hτ]
  simp only [add_mul, mul_add, sub_mul, mul_sub, map_add, map_sub, ← mul_assoc, e2]
  abel

/-- The Leibniz rule in degree zero for the invariant form `B(X, Y) = Re tr (X * Y)` on matrices:
for smooth matrix-valued functions `f` and `g` and an `SU(n)`-connection `A`,
`d (Re tr (f g)) = Re tr (d_A f * g) + Re tr (f * d_A g)`. -/
theorem extDeriv_re_trace_mul {n : ℕ} (A : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ))
    {f g : M → Matrix (Fin n) (Fin n) ℂ}
    (hf : ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ g) (x : M) (v : TangentSpace I x) :
    Manifold.extDeriv I (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y)
        (Fin 0) (f y * g y).trace.re) x ![v] =
      (A.covariantExtDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ
          (TangentSpace I y) (Fin 0) (f y)) x ![v] * g x).trace.re +
        (f x * A.covariantExtDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ
          (TangentSpace I y) (Fin 0) (g y)) x ![v]).trace.re :=
  extDeriv_trace_mul A (Complex.reCLM.comp (LinearMap.toContinuousLinearMap
    (Matrix.traceLinearMap (Fin n) ℝ ℂ))) (fun X Y => by
      change (X * Y).trace.re = (Y * X).trace.re
      rw [Matrix.trace_mul_comm]) hf hg x v

/-- The rule of Leibniz for the covariant exterior derivative and the product of a form by a real
function: `d_A (f η) = df ∧ η + f d_A η`.  On tangent vectors `v₀, …, vₖ` at `x` the value of
`d_A (f η)` is the sum over `i` of `(-1) ^ i • df (vᵢ) • η (v₀, …, vₖ without vᵢ)` plus
`f x • d_A η (v₀, …, vₖ)`. -/
theorem covariantExtDeriv_fun_smul (A : Connection I M G) {k : ℕ} {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸}
    (hη : DifferentiableWithinAt ℝ (Manifold.formInChartB I x η) (Set.range I)
      (extChartAt I x x))
    (v : Fin (k + 1) → TangentSpace I x) :
    A.covariantExtDeriv (fun y => f y • η y) x v =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
          (NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, ℝ) f x (v i)) •
            η x (Fin.removeNth i v)) +
        f x • A.covariantExtDeriv η x v := by
  have h1 := Manifold.extDeriv_bilinear_comp_apply (ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] 𝔸 →L[ℝ] 𝔸) hf hη v
  have h2 : (fun y => ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] 𝔸 →L[ℝ] 𝔸)
      (f y)).compContinuousAlternatingMap (η y)) = fun y => f y • η y := by
    funext y
    ext w
    rfl
  rw [h2] at h1
  change Manifold.extDeriv I (fun y => f y • η y) x v +
    Manifold.wedgeOne I (commutator 𝔸) A.toFun (fun y => f y • η y) x v = _
  have h3 : Manifold.wedgeOne I (commutator 𝔸) A.toFun (fun y => f y • η y) x =
      f x • Manifold.wedgeOne I (commutator 𝔸) A.toFun η x :=
    Manifold.wedgeOneAt_smul_right _ _ _ _
  rw [h1, h3]
  change _ = _ + f x • (Manifold.extDeriv I η x v +
    Manifold.wedgeOne I (commutator 𝔸) A.toFun η x v)
  rw [smul_add, add_assoc]
  rfl

/-! ### The complex of a flat connection -/

/-- The exterior derivative of a smooth form with values in a subspace of a finite-dimensional
space takes its values in that subspace. -/
theorem extDeriv_mem_of_forall_mem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (S : Submodule ℝ V) {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} (hη : Manifold.IsSmoothForm I η)
    (h : ∀ (x : M) (v : Fin k → TangentSpace I x), η x v ∈ S) (x : M)
    (v : Fin (k + 1) → TangentSpace I x) : Manifold.extDeriv I η x v ∈ S := by
  obtain ⟨P₀, hP₀⟩ := Submodule.ClosedComplemented.of_finiteDimensional S
  have hP : (fun y => (S.subtypeL.comp P₀).compContinuousAlternatingMap (η y)) = η := by
    funext y
    ext w
    exact congrArg Subtype.val (hP₀ ⟨_, h y w⟩)
  have h1 := Manifold.DifferentialFormSanity.extDeriv_compContinuousAlternatingMap
    (S.subtypeL.comp P₀) hη x
  rw [hP] at h1
  rw [h1]
  exact (P₀ _).2

/-- For `SU(n)` the covariant exterior derivative of a connection maps the smooth forms of degree
`k` with values in the Lie algebra to the smooth forms of degree `k + 1` with values in the Lie
algebra: `d_A : Ω^k(M; 𝔤) → Ω^(k+1)(M; 𝔤)`. -/
theorem covariantExtDeriv_mem_lieAlgebraForms {n k : ℕ}
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ))
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hη : η ∈ lieAlgebraForms I M (Matrix.specialUnitaryGroup (Fin n) ℂ) k) :
    A.covariantExtDeriv η ∈ lieAlgebraForms I M (Matrix.specialUnitaryGroup (Fin n) ℂ) (k + 1) := by
  refine ⟨hη.1.extDeriv.add
    (Manifold.DifferentialFormSanity.isSmoothForm_wedgeOne _ A.smooth' hη.1), fun x v => ?_⟩
  have hw : Manifold.wedgeOne I (commutator (Matrix (Fin n) (Fin n) ℂ)) A.toFun η x v ∈
      Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin n) ℂ)) := by
    rw [Manifold.wedgeOne_apply]
    refine Submodule.sum_mem _ fun i _ => zsmul_mem ?_ _
    have h1 : A x ![v i] ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin n) ℂ) :=
      A.mem_lieAlgebra' x _
    have h2 := hη.2 x (Fin.removeNth i v)
    rw [← SetLike.mem_coe, coe_span_lieAlgebra_specialUnitaryGroup] at h2 ⊢
    exact ConnectionSanity.mul_sub_mul_mem_lieAlgebra_specialUnitaryGroup h1 h2
  exact Submodule.add_mem _ (extDeriv_mem_of_forall_mem _ hη.1 hη.2 x v) hw

/-- On a constant function `Y` the covariant exterior derivative is the bracket with the
connection form: `d_A Y = [A, Y]`. -/
theorem covariantExtDeriv_const (A : Connection I M G) (Y : 𝔸) (x : M) (v : TangentSpace I x) :
    A.covariantExtDeriv
        (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) Y) x ![v] =
      A x ![v] * Y - Y * A x ![v] := by
  rw [covariantExtDeriv_apply_zero, Manifold.extDeriv_constOfIsEmpty_const]
  exact zero_add _

/-- The square of the covariant exterior derivative is the bracket with the curvature: on a
constant function `Y`, `d_A (d_A Y) = [F_A, Y]`. -/
theorem covariantExtDeriv_covariantExtDeriv_const (A : Connection I M G) (Y : 𝔸) (x : M)
    (u v : TangentSpace I x) :
    A.covariantExtDeriv (A.covariantExtDeriv
        (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) Y)) x
        ![u, v] =
      A.curvature x ![u, v] * Y - Y * A.curvature x ![u, v] := by
  set L : 𝔸 →L[ℝ] 𝔸 := (commutator 𝔸).flip Y with hL
  have hLapp : ∀ X : 𝔸, L X = X * Y - Y * X := fun X => rfl
  have h1 : A.covariantExtDeriv
      (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) Y) =
      fun y => L.compContinuousAlternatingMap (A.toFun y) := by
    funext y
    refine ContinuousAlternatingMap.ext fun w => ?_
    have hw : w = ![w 0] := by
      funext i
      fin_cases i
      rfl
    rw [hw]
    exact covariantExtDeriv_const A Y y (w 0)
  rw [h1, covariantExtDeriv_apply_one,
    Manifold.DifferentialFormSanity.extDeriv_compContinuousAlternatingMap L A.smooth' x,
    ConnectionSanity.curvature_apply]
  change L (Manifold.extDeriv I A.toFun x ![u, v]) +
    ((A x ![u] * L (A x ![v]) - L (A x ![v]) * A x ![u]) -
      (A x ![v] * L (A x ![u]) - L (A x ![u]) * A x ![v])) = _
  simp only [hLapp]
  noncomm_ring

/-- For `SU(2)` a connection is flat exactly when `d_A ∘ d_A = 0` on the functions with values in
the Lie algebra: the square of the covariant exterior derivative is the bracket with the
curvature, and no non-zero matrix of `su(2)` commutes with all of `su(2)`. -/
theorem isFlat_iff_covariantExtDeriv_covariantExtDeriv_eq_zero
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    A.IsFlat ↔ ∀ η ∈ lieAlgebraForms I M (Matrix.specialUnitaryGroup (Fin 2) ℂ) 0,
      A.covariantExtDeriv (A.covariantExtDeriv η) = 0 := by
  constructor
  · intro hA η hη
    exact covariantExtDeriv_covariantExtDeriv hA hη.1
  · intro h
    rw [ConnectionSanity.isFlat_iff_forall_apply]
    intro x u v
    have hF : A.curvature x ![u, v] ∈ SU2Rep.su2 := by
      rw [ConnectionSanity.curvature_apply, ← span_lieAlgebra_specialUnitaryGroup_two]
      refine Submodule.add_mem _ (extDeriv_mem_of_forall_mem _ A.smooth'
        (fun y w => Submodule.subset_span (A.mem_lieAlgebra' y w)) x _) (Submodule.subset_span
          (ConnectionSanity.mul_sub_mul_mem_lieAlgebra_specialUnitaryGroup
            (A.mem_lieAlgebra' x _) (A.mem_lieAlgebra' x _)))
    have hc : ∀ a b c : ℝ, A.curvature x ![u, v] * SU2Rep.su2Mat a b c =
        SU2Rep.su2Mat a b c * A.curvature x ![u, v] := by
      intro a b c
      have hmem : (fun y : M => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y)
          (Fin 0) (SU2Rep.su2Mat a b c)) ∈
          lieAlgebraForms I M (Matrix.specialUnitaryGroup (Fin 2) ℂ) 0 :=
        ⟨Manifold.isSmoothForm_constOfIsEmpty_const _,
          fun _ _ => Submodule.subset_span (su2Mat_mem_lieAlgebra a b c)⟩
      have h1 := covariantExtDeriv_covariantExtDeriv_const A (SU2Rep.su2Mat a b c) x u v
      rw [h _ hmem] at h1
      exact sub_eq_zero.mp h1.symm
    exact eq_zero_of_mem_su2_of_commute hF (hc 1 0 0) (hc 0 1 0)

/-- For a flat `SU(n)`-connection the forms `d_A ζ`, with `ζ` a smooth form with values in the Lie
algebra, are closed forms with values in the Lie algebra: all the coboundaries are divided out in
the cohomology, which is the quotient of the kernel of `d_A` by the image of `d_A`. -/
theorem coboundaries_le_ker {n k : ℕ}
    {A : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ)} (hA : A.IsFlat)
    {η : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hη : η ∈ A.coboundaries (k + 1)) :
    ∃ h : η ∈ lieAlgebraForms I M (Matrix.specialUnitaryGroup (Fin n) ℂ) (k + 1),
      (⟨η, h⟩ : lieAlgebraForms I M (Matrix.specialUnitaryGroup (Fin n) ℂ) (k + 1)) ∈
        LinearMap.ker (A.covariantExtDerivLinear (k + 1)) := by
  obtain ⟨ζ, rfl⟩ := hη
  exact ⟨covariantExtDeriv_mem_lieAlgebraForms A ζ.2, LinearMap.mem_ker.mpr
    (covariantExtDeriv_covariantExtDeriv hA ζ.2.1)⟩

/-! ### The cohomology -/

/-- In degree zero no coboundaries are divided out: two closed functions with the same class are
equal. -/
theorem comap_coboundaries_zero (A : Connection I M G) :
    (A.coboundaries 0).comap ((lieAlgebraForms I M G 0).subtype ∘ₗ
      (LinearMap.ker (A.covariantExtDerivLinear 0)).subtype) = ⊥ := by
  rw [eq_bot_iff]
  intro η hη
  have h0 : (η : lieAlgebraForms I M G 0).1 = 0 := (Submodule.mem_bot ℝ).mp hη
  exact (Submodule.mem_bot ℝ).mpr (Subtype.ext (Subtype.ext h0))

/-- The cohomology of degree zero is the space of the smooth functions `f` with values in the Lie
algebra and `d_A f = 0`, that is `df = f A - A f`: no coboundaries are divided out. -/
theorem exists_zero_equiv_functions (A : Connection I M G) :
    ∃ S : Submodule ℝ (M → 𝔸),
      (∀ f : M → 𝔸, f ∈ S ↔ ContMDiff I 𝓘(ℝ, 𝔸) ∞ f ∧
        (∀ x, f x ∈ Submodule.span ℝ (lieAlgebra G)) ∧
        ∀ (x : M) (v : TangentSpace I x),
          NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, 𝔸) f x v) =
            f x * A x ![v] - A x ![v] * f x) ∧
      Nonempty (A.twistedCohomology 0 ≃ₗ[ℝ] S) :=
  ⟨A.parallelFunctions, A.mem_parallelFunctions_iff, ⟨A.twistedCohomologyZeroEquiv⟩⟩

/-- The cohomology of degree zero vanishes exactly when the only smooth function `f` with values
in the Lie algebra and `d_A f = 0` is zero. -/
theorem subsingleton_zero_iff (A : Connection I M G) :
    Subsingleton (A.twistedCohomology 0) ↔
      ∀ η ∈ lieAlgebraForms I M G 0, A.covariantExtDeriv η = 0 → η = 0 :=
  A.subsingleton_twistedCohomology_zero_iff

/-- Two closed forms of degree `k + 1` with values in the Lie algebra have the same class in the
cohomology exactly when their difference is `d_A ζ` for a smooth form `ζ` of degree `k` with
values in the Lie algebra. -/
theorem mk_eq_mk_iff (A : Connection I M G) (k : ℕ)
    (η η' : LinearMap.ker (A.covariantExtDerivLinear (k + 1))) :
    (Submodule.Quotient.mk η : A.twistedCohomology (k + 1)) = Submodule.Quotient.mk η' ↔
      ∃ ζ ∈ lieAlgebraForms I M G k, A.covariantExtDeriv ζ = η.1.1 - η'.1.1 := by
  rw [Submodule.Quotient.eq]
  constructor
  · rintro ⟨ζ, hζ⟩
    exact ⟨ζ.1, ζ.2, hζ⟩
  · rintro ⟨ζ, hζ, h⟩
    exact ⟨⟨ζ, hζ⟩, h⟩

/-- The cohomology of degree `k + 1` vanishes exactly when every closed form of degree `k + 1`
with values in the Lie algebra is `d_A ζ` for a smooth form `ζ` of degree `k` with values in the
Lie algebra. -/
theorem subsingleton_succ_iff (A : Connection I M G) (k : ℕ) :
    Subsingleton (A.twistedCohomology (k + 1)) ↔
      ∀ η ∈ lieAlgebraForms I M G (k + 1), A.covariantExtDeriv η = 0 →
        ∃ ζ ∈ lieAlgebraForms I M G k, A.covariantExtDeriv ζ = η :=
  A.subsingleton_twistedCohomology_succ_iff k

/-- If every form of degree `k` with values in the Lie algebra vanishes, the cohomology of degree
`k` is zero. -/
theorem subsingleton_of_forms_eq_zero (A : Connection I M G) (k : ℕ)
    (h : ∀ η ∈ lieAlgebraForms I M G k, η = 0) : Subsingleton (A.twistedCohomology k) := by
  have hs : Subsingleton (LinearMap.ker (A.covariantExtDerivLinear k)) :=
    ⟨fun a b => Subtype.ext (Subtype.ext ((h _ a.1.2).trans (h _ b.1.2).symm))⟩
  exact (Submodule.Quotient.mk_surjective _).subsingleton

/-- The cohomology vanishes in every degree above the dimension of the manifold. -/
theorem subsingleton_of_finrank_lt [FiniteDimensional ℝ E] (A : Connection I M G) {k : ℕ}
    (hk : Module.finrank ℝ E < k) : Subsingleton (A.twistedCohomology k) :=
  subsingleton_of_forms_eq_zero A k fun η _ => Manifold.eq_zero_of_finrank_lt hk η

/-- For a group whose Lie algebra is zero, such as a finite group, the cohomology vanishes in
every degree. -/
theorem subsingleton_of_lieAlgebra_subset_zero (A : Connection I M G) (k : ℕ)
    (hG : lieAlgebra G ⊆ {0}) : Subsingleton (A.twistedCohomology k) := by
  refine subsingleton_of_forms_eq_zero A k fun η hη => ?_
  have hspan : Submodule.span ℝ (lieAlgebra G) = ⊥ :=
    Submodule.span_eq_bot.mpr fun X hX => hG hX
  funext x
  ext v
  have hv := hη.2 x v
  rw [hspan] at hv
  exact (Submodule.mem_bot ℝ).mp hv

/-- On a connected manifold, the cohomology of degree zero of the trivial connection is the Lie
algebra: the closed functions are the constants. -/
theorem twistedCohomology_zero_trivial [ConnectedSpace M] :
    Nonempty ((Connection.trivial I M G).twistedCohomology 0 ≃ₗ[ℝ]
      Submodule.span ℝ (lieAlgebra G)) := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  set A₀ : Connection I M G := Connection.trivial I M G with hA₀
  set K := LinearMap.ker (A₀.covariantExtDerivLinear 0) with hK
  let ev : K →ₗ[ℝ] 𝔸 :=
    { toFun := fun η => η.1.1 x₀ ![]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hclosed : ∀ η : K, Manifold.extDeriv I η.1.1 = 0 := by
    intro η
    have h := LinearMap.mem_ker.mp η.2
    change A₀.covariantExtDeriv η.1.1 = 0 at h
    rwa [hA₀, covariantExtDeriv_trivial] at h
  have hconst : ∀ (η : K) (x : M), η.1.1 x ![] = η.1.1 x₀ ![] := fun η x =>
    Manifold.eq_of_extDeriv_eq_zero η.1.2.1 (hclosed η) x x₀
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro η hη
    have h0 : η.1.1 x₀ ![] = 0 := LinearMap.mem_ker.mp hη
    refine (Submodule.mem_bot ℝ).mpr (Subtype.ext (Subtype.ext ?_))
    funext x
    ext v
    have hv : v = ![] := Subsingleton.elim _ _
    rw [hv, hconst η x, h0]
    rfl
  have hrange : LinearMap.range ev = Submodule.span ℝ (lieAlgebra G) := by
    apply le_antisymm
    · rintro _ ⟨η, rfl⟩
      exact η.1.2.2 x₀ ![]
    · intro X hX
      have hmem : (fun x : M => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x)
          (Fin 0) X) ∈ lieAlgebraForms I M G 0 :=
        ⟨Manifold.isSmoothForm_constOfIsEmpty_const X, fun _ _ => hX⟩
      have hker : (⟨_, hmem⟩ : lieAlgebraForms I M G 0) ∈ K := by
        rw [hK, LinearMap.mem_ker]
        change A₀.covariantExtDeriv _ = 0
        rw [hA₀, covariantExtDeriv_trivial, Manifold.extDeriv_constOfIsEmpty_const]
      exact ⟨⟨_, hker⟩, rfl⟩
  exact ⟨(Submodule.quotEquivOfEqBot _ (comap_coboundaries_zero A₀)).trans
    ((LinearEquiv.ofInjective ev hinj).trans (LinearEquiv.ofEq _ _ hrange))⟩

/-- For `SU(n)` the set `Gauge.lieAlgebra` is a real subspace of the matrices, so that the real
span in the definition of the forms with values in the Lie algebra changes nothing. -/
theorem coe_span_lieAlgebra_su (n : ℕ) :
    (Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin n) ℂ)) :
      Set (Matrix (Fin n) (Fin n) ℂ)) = lieAlgebra (Matrix.specialUnitaryGroup (Fin n) ℂ) :=
  coe_span_lieAlgebra_specialUnitaryGroup (Fin n)

/-- For `SU(2)` and the trivial connection on a connected manifold, `h^0 = 3`, the dimension of
the group. -/
theorem finrank_zero_trivial_su2 [ConnectedSpace M] :
    Module.finrank ℝ ((Connection.trivial I M
      (Matrix.specialUnitaryGroup (Fin 2) ℂ)).twistedCohomology 0) = 3 := by
  obtain ⟨e⟩ := twistedCohomology_zero_trivial (I := I) (M := M)
    (G := Matrix.specialUnitaryGroup (Fin 2) ℂ)
  rw [e.finrank_eq, span_lieAlgebra_specialUnitaryGroup_two, SU2Rep.finrank_su2]

/-- On the real line, `h^0 = 3` for `SU(2)` and the trivial connection. -/
theorem finrank_zero_trivial_su2_line :
    Module.finrank ℝ ((Connection.trivial 𝓘(ℝ, ℝ) ℝ
      (Matrix.specialUnitaryGroup (Fin 2) ℂ)).twistedCohomology 0) = 3 :=
  finrank_zero_trivial_su2

/-- The value `h^0 = 3` for the trivial connection agrees with the dimension of the invariants of
the trivial representation of any group in `SU(2)`, the value of `h^0` computed from holonomy. -/
theorem finrank_zero_trivial_su2_eq_h0 [ConnectedSpace M] (Γ : Type*) [Group Γ] :
    Module.finrank ℝ ((Connection.trivial I M
      (Matrix.specialUnitaryGroup (Fin 2) ℂ)).twistedCohomology 0) =
        SU2Rep.h0 (1 : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  rw [finrank_zero_trivial_su2, SU2Rep.h0_one]

/-- For an irreducible `SU(2)`-connection `A` on a connected manifold, `H^0(M, d_A) = 0`. -/
theorem subsingleton_zero_of_isIrreducible [PreconnectedSpace M]
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (hA : A.IsIrreducible) :
    Subsingleton (A.twistedCohomology 0) :=
  (Connection.isIrreducible_su2_iff_subsingleton A).mp hA

/-- The trivial `SU(2)`-connection on a connected manifold has `h^0 = 3`, not zero: it is not
irreducible. -/
theorem not_isIrreducible_trivial_su2 [ConnectedSpace M] :
    ¬ (Connection.trivial I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)).IsIrreducible := by
  intro h
  have hs := subsingleton_zero_of_isIrreducible _ h
  have h3 := finrank_zero_trivial_su2 (I := I) (M := M)
  rw [Module.finrank_zero_of_subsingleton] at h3
  exact absurd h3 (by norm_num)

/-- For the `SU(2)`-connection `(x i + x² j) dy` on the plane, whose form takes values that do not
commute, `h^0 = 0`. -/
theorem finrank_zero_planeConnection :
    Module.finrank ℝ (planeConnection.twistedCohomology 0) = 0 := by
  have := subsingleton_twistedCohomology_zero_planeConnection
  exact Module.finrank_zero_of_subsingleton

/-- There is an `SU(2)`-connection on the plane with form `(x X + x² Y) dy`, where `X` is
`diag(i, -i)` and `Y` is the rotation matrix of rows `0, 1` and `-1, 0`. -/
theorem exists_connection_plane_su2 :
    ∃ A : Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      ∀ p v : ℝ × ℝ, A p ![v] =
        v.2 • (p.1 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
          (p.1 * p.1) • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) :=
  ⟨planeConnection, fun p v => by
    rw [← su2Mat_one_zero_zero, ← su2Mat_zero_one_zero]
    rfl⟩

/-- For an `SU(2)`-connection on the plane with form `(x X + x² Y) dy`, where `X` is
`diag(i, -i)` and `Y` is the rotation matrix of rows `0, 1` and `-1, 0`, one has `h^0 = 0`. -/
theorem finrank_zero_plane_explicit
    (A : Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ p v : ℝ × ℝ, A p ![v] =
      v.2 • (p.1 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
        (p.1 * p.1) • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ))) :
    Module.finrank ℝ (A.twistedCohomology 0) = 0 := by
  have hAeq : A = planeConnection :=
    Connection.ext_apply fun p v => (hA p v).trans (by
      rw [← su2Mat_one_zero_zero, ← su2Mat_zero_one_zero]
      rfl)
  rw [hAeq]
  exact finrank_zero_planeConnection

/-- For the multiplicative group of all real numbers, whose Lie algebra is the real line, and the
trivial connection on the real line, `h^0 = 1`. -/
theorem finrank_zero_trivial_real_line :
    Module.finrank ℝ
      ((Connection.trivial 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)).twistedCohomology 0) = 1 := by
  obtain ⟨e⟩ := twistedCohomology_zero_trivial (I := 𝓘(ℝ, ℝ)) (M := ℝ) (G := (⊤ : Submonoid ℝ))
  have htop : Submodule.span ℝ (lieAlgebra (⊤ : Submonoid ℝ)) = ⊤ := by
    rw [eq_top_iff]
    exact fun X _ => Submodule.subset_span (mem_lieAlgebra_top X)
  rw [e.finrank_eq, htop, finrank_top, Module.finrank_self]

/-- For the trivial group inside the real numbers the cohomology vanishes: here in degree zero,
for the trivial connection on the real line. -/
theorem subsingleton_bot_real_line :
    Subsingleton ((Connection.trivial 𝓘(ℝ, ℝ) ℝ (⊥ : Submonoid ℝ)).twistedCohomology 0) :=
  subsingleton_of_lieAlgebra_subset_zero _ 0 lieAlgebra_bot_eq_singleton_zero.subset

/-- On the real line the cohomology of degree two vanishes. -/
theorem subsingleton_two_real_line (A : Connection 𝓘(ℝ, ℝ) ℝ G) :
    Subsingleton (A.twistedCohomology 2) :=
  subsingleton_of_finrank_lt A (by simp)

/-! ### Gauge invariance and a bound in degree zero -/

/-- Gauge equivalent connections, for a group `G`, have isomorphic cohomology of degree zero:
conjugation by the gauge transformation carries the parallel sections of one to those of the
other. -/
theorem twistedCohomology_zero_equiv_of_gaugeEquivalent [CompleteSpace 𝔸]
    (hG : ∀ a ∈ G, IsUnit a ∧ Ring.inverse a ∈ G) {A A' : Connection I M G}
    (h : GaugeEquivalent A A') :
    Nonempty (A.twistedCohomology 0 ≃ₗ[ℝ] A'.twistedCohomology 0) := by
  obtain ⟨g, hg⟩ := h
  exact ⟨A.twistedCohomologyZeroEquiv.trans
    ((g.parallelFunctionsEquiv hG hg).trans A'.twistedCohomologyZeroEquiv.symm)⟩

/-- Gauge equivalent `SU(n)`-connections have the same `h^0`. -/
theorem finrank_zero_eq_of_gaugeEquivalent {n : ℕ}
    {A A' : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ)} (h : GaugeEquivalent A A') :
    Module.finrank ℝ (A.twistedCohomology 0) = Module.finrank ℝ (A'.twistedCohomology 0) := by
  obtain ⟨e⟩ := twistedCohomology_zero_equiv_of_gaugeEquivalent
    (fun a ha => isUnit_and_inverse_mem_specialUnitaryGroup ha) h
  exact e.finrank_eq

/-- Gauge covariance of the covariant exterior derivative: if the gauge transformation `g`
carries `A` to `A' = g⁻¹ A g + g⁻¹ dg`, where `G` is a group, then
`d_{A'} (g⁻¹ η g) = g⁻¹ (d_A η) g` for every smooth form `η`; here `conjForm u w η` is the form
`u η w`. -/
theorem covariantExtDeriv_conjForm_of_carries [CompleteSpace 𝔸]
    (hG : ∀ a ∈ G, IsUnit a ∧ Ring.inverse a ∈ G) (g : GaugeTransformation I M G)
    {A A' : Connection I M G} (hc : g.Carries A A') {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸} (hη : Manifold.IsSmoothForm I η) (x : M)
    (v : Fin (k + 1) → TangentSpace I x) :
    A'.covariantExtDeriv (conjForm (fun y => Ring.inverse (g y)) g.toFun η) x v =
      Ring.inverse (g x) * A.covariantExtDeriv η x v * g x :=
  congrArg (fun σ : TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] 𝔸 => σ v)
    (congrFun (g.covariantExtDeriv_conjForm hG hc hη) x)

omit [IsManifold I ∞ M] in
/-- The values of the form `u η w`. -/
theorem conjForm_apply_eq (u w : M → 𝔸) {k : ℕ}
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) (x : M) (v : Fin k → TangentSpace I x) :
    conjForm u w η x v = u x * η x v * w x :=
  rfl

/-- Gauge equivalent connections, for a group `G`, have isomorphic cohomology in every degree:
if `g` carries `A` to `A'`, the map `η ↦ g⁻¹ η g` is an isomorphism of the covariant derivative
complexes. -/
theorem twistedCohomology_equiv_of_gaugeEquivalent [CompleteSpace 𝔸]
    (hG : ∀ a ∈ G, IsUnit a ∧ Ring.inverse a ∈ G) {A A' : Connection I M G}
    (h : GaugeEquivalent A A') (k : ℕ) :
    Nonempty (A.twistedCohomology k ≃ₗ[ℝ] A'.twistedCohomology k) := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g.twistedCohomologyEquiv hG hg k⟩

/-- Gauge equivalent `SU(n)`-connections have the same `h^k`, in every degree `k`. -/
theorem finrank_eq_of_gaugeEquivalent {n : ℕ}
    {A A' : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ)} (h : GaugeEquivalent A A')
    (k : ℕ) :
    Module.finrank ℝ (A.twistedCohomology k) = Module.finrank ℝ (A'.twistedCohomology k) := by
  obtain ⟨e⟩ := twistedCohomology_equiv_of_gaugeEquivalent
    (fun a ha => isUnit_and_inverse_mem_specialUnitaryGroup ha) h k
  exact e.finrank_eq

/-- For an `SU(2)`-connection on a connected manifold the evaluation at a point embeds the
cohomology of degree zero into the Lie algebra, so that `h^0 ≤ 3`. -/
theorem finrank_zero_le_three [ConnectedSpace M]
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    Module.finrank ℝ (A.twistedCohomology 0) ≤ 3 := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  rw [A.finrank_twistedCohomology_zero_eq_finrank_map x₀, ← SU2Rep.finrank_su2]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨f, hf, rfl⟩
  have := ((A.mem_parallelFunctions_iff f).mp hf).2.1 x₀
  rwa [span_lieAlgebra_specialUnitaryGroup_two] at this

/-- For an `SU(2)`-connection on a connected manifold the cohomology of degree zero embeds into
the Lie algebra, by evaluation at a point: a function `f` with `d_A f = 0` is determined by one
of its values. -/
theorem exists_injective_zero_su2 [ConnectedSpace M]
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    ∃ φ : A.twistedCohomology 0 →ₗ[ℝ]
        Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      Function.Injective φ := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  have hmem : ∀ f : A.parallelFunctions, (LinearMap.proj x₀ :
      (M → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ).domRestrict
        A.parallelFunctions f ∈
      Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) := fun f =>
    ((A.mem_parallelFunctions_iff f.1).mp f.2).2.1 x₀
  have hinj : Function.Injective (LinearMap.codRestrict _ _ hmem) := by
    intro f g hfg
    have h0 : (f - g).1 x₀ = 0 := sub_eq_zero.mpr (congrArg Subtype.val hfg)
    exact sub_eq_zero.mp (Subtype.ext (funext fun x =>
      A.eq_zero_of_mem_parallelFunctions (f - g).2 h0 x))
  exact ⟨(LinearMap.codRestrict _ _ hmem).comp A.twistedCohomologyZeroEquiv.toLinearMap,
    hinj.comp A.twistedCohomologyZeroEquiv.injective⟩

/-! ### The cohomology of degree one -/

/-- On the real line every one-form is exact: for the trivial connection, and a group inside a
finite-dimensional algebra, the cohomology of degree one vanishes. -/
theorem subsingleton_one_trivial_line [FiniteDimensional ℝ 𝔸] :
    Subsingleton ((Connection.trivial 𝓘(ℝ, ℝ) ℝ G).twistedCohomology 1) := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  rw [Connection.subsingleton_twistedCohomology_succ_iff]
  intro η hη _
  obtain ⟨P₀, hP₀⟩ :=
    Submodule.ClosedComplemented.of_finiteDimensional (Submodule.span ℝ (lieAlgebra G))
  have hP : ∀ s : ℝ, ((Submodule.span ℝ (lieAlgebra G)).subtypeL.comp P₀) (η s ![(1 : ℝ)]) =
      η s ![(1 : ℝ)] := fun s =>
    congrArg Subtype.val (hP₀ ⟨_, hη.2 s ![(1 : ℝ)]⟩)
  obtain ⟨hF, hdF⟩ := Manifold.extDeriv_primitive hη.1
  refine ⟨_, ⟨(Manifold.isSmoothForm_constOfIsEmpty_iff _).mpr hF.contMDiff, fun t _ => ?_⟩, ?_⟩
  · change (∫ s in (0 : ℝ)..t, η s ![(1 : ℝ)]) ∈ Submodule.span ℝ (lieAlgebra G)
    rw [← Manifold.primitive_map_eq hη.1 _ hP t]
    exact (P₀ _).2
  · rw [covariantExtDeriv_trivial]
    exact hdF

open Manifold in
/-- On the flat torus of dimension `d + 1` the constant form `X dx₀`, for a non-zero `X` in the
Lie algebra, is closed and is not the derivative of a function: the cohomology of degree one of
the trivial connection does not vanish. -/
theorem not_subsingleton_one_trivial_flatTorus {d : ℕ} {X : 𝔸} (hX : X ∈ lieAlgebra G)
    (hX0 : X ≠ 0) :
    ¬ Subsingleton
      ((Connection.trivial (𝓡 (d + 1)) (FlatTorus (d + 1)) G).twistedCohomology 1) := by
  rw [Connection.subsingleton_twistedCohomology_succ_iff]
  intro h
  set L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] 𝔸 :=
    (EuclideanSpace.proj (0 : Fin (d + 1))).smulRight X with hL
  set η : (q : FlatTorus (d + 1)) → TangentSpace (𝓡 (d + 1)) q [⋀^Fin 1]→L[ℝ] 𝔸 := fun _ =>
    ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin (d + 1))) 𝔸 (0 : Fin 1) L
    with hη
  have hsm : IsSmoothForm (𝓡 (d + 1)) η := (FlatTorus.isSmoothForm_iff η).mpr contDiff_const
  have hmem : η ∈ lieAlgebraForms (𝓡 (d + 1)) (FlatTorus (d + 1)) G 1 :=
    ⟨hsm, fun q v => Submodule.smul_mem _ _ (Submodule.subset_span hX)⟩
  have hclosed :
      (Connection.trivial (𝓡 (d + 1)) (FlatTorus (d + 1)) G).covariantExtDeriv η = 0 := by
    rw [covariantExtDeriv_trivial]
    apply FlatTorus.pullback_injective
    rw [FlatTorus.pullback_extDeriv]
    funext z
    have hc : FlatTorus.pullback η = fun _ =>
        ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin (d + 1))) 𝔸 (0 : Fin 1)
          L :=
      rfl
    have h0 : _root_.extDeriv (fun _ : EuclideanSpace ℝ (Fin (d + 1)) =>
        ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin (d + 1))) 𝔸 (0 : Fin 1) L)
        z = 0 := by
      rw [_root_.extDeriv, fderiv_fun_const]
      ext v
      simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    rw [hc, h0]
    rfl
  obtain ⟨ζ, hζ, hdζ⟩ := h η hmem hclosed
  rw [covariantExtDeriv_trivial] at hdζ
  have hpb := congrArg FlatTorus.pullback hdζ
  rw [FlatTorus.pullback_extDeriv] at hpb
  have hζsm : ContDiff ℝ ∞ (FlatTorus.pullback ζ) := (FlatTorus.isSmoothForm_iff ζ).mp hζ.1
  set F : EuclideanSpace ℝ (Fin (d + 1)) → 𝔸 := fun z => ζ (FlatTorus.proj z) ![] with hF
  have hFsm : ContDiff ℝ ∞ F :=
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin (d + 1))) 𝔸 ![]).contDiff.comp hζsm
  have hpbF : FlatTorus.pullback ζ = fun z =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (d + 1))) (Fin 0) (F z) := by
    funext z
    ext v
    have hv : v = ![] := Subsingleton.elim _ _
    rw [hv]
    rfl
  rw [hpbF] at hpb
  have hfd : ∀ z v : EuclideanSpace ℝ (Fin (d + 1)), fderiv ℝ F z v = v 0 • X := by
    intro z v
    have h1 := congrFun hpb z
    rw [_root_.extDeriv_constOfIsEmpty] at h1
    exact congrArg (fun (a : EuclideanSpace ℝ (Fin (d + 1)) [⋀^Fin 1]→L[ℝ] 𝔸) => a ![v]) h1
  set e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1 with he₀
  have hφ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F (t • e₀) - t • X) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => F (t • e₀)) (fderiv ℝ F (t • e₀) e₀) t := by
      have := ((hFsm.differentiable (by simp)) (t • e₀)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).smul_const e₀)
      rw [one_smul] at this
      exact this
    have h2 : HasDerivAt (fun t : ℝ => t • X) X t := by
      have := (hasDerivAt_id' t).smul_const X
      rw [one_smul] at this
      exact this
    have h3 : HasDerivAt (fun t : ℝ => F (t • e₀) - t • X) (fderiv ℝ F (t • e₀) e₀ - X) t :=
      h1.sub h2
    rw [hfd] at h3
    have h4 : e₀ 0 • X - X = 0 := by
      rw [he₀]
      simp
    rw [h4] at h3
    exact h3
  have hconst := is_const_of_deriv_eq_zero (fun t => (hφ t).differentiableAt)
    (fun t => (hφ t).deriv) 1 0
  have hper : F ((1 : ℝ) • e₀) = F ((0 : ℝ) • e₀) := by
    have hp : FlatTorus.proj ((1 : ℝ) • e₀) = FlatTorus.proj ((0 : ℝ) • e₀) := by
      rw [FlatTorus.proj_eq_proj_iff]
      intro i
      by_cases hi : i = 0
      · exact ⟨-1, by simp [hi, he₀]⟩
      · exact ⟨0, by simp [hi, he₀]⟩
    change ζ (FlatTorus.proj ((1 : ℝ) • e₀)) ![] = ζ (FlatTorus.proj ((0 : ℝ) • e₀)) ![]
    rw [hp]
  rw [hper] at hconst
  simp only [one_smul, zero_smul, sub_zero] at hconst
  exact hX0 (sub_eq_self.mp hconst)

/-- The flat torus is connected. -/
theorem connectedSpace_flatTorus (d : ℕ) : ConnectedSpace (Manifold.FlatTorus d) :=
  inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin d)))

/-- For the trivial `SU(2)`-connection on the flat torus of dimension three, a closed
three-manifold, `h^0 = 3`. -/
theorem finrank_zero_trivial_su2_flatTorus :
    Module.finrank ℝ ((Connection.trivial (𝓡 3) (Manifold.FlatTorus 3)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ)).twistedCohomology 0) = 3 := by
  have := connectedSpace_flatTorus 3
  exact finrank_zero_trivial_su2

/-- For the trivial `SU(2)`-connection on the flat torus of dimension three the cohomology of
degree one does not vanish. -/
theorem not_subsingleton_one_trivial_su2_flatTorus :
    ¬ Subsingleton ((Connection.trivial (𝓡 3) (Manifold.FlatTorus 3)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ)).twistedCohomology 1) :=
  not_subsingleton_one_trivial_flatTorus (su2Mat_mem_lieAlgebra 1 0 0) fun h => by
    have := SU2Rep.su2Mat_eq_zero_iff.mp h
    norm_num at this

open Manifold in
/-- For the trivial connection on the flat torus of dimension `d`, and a group inside a
finite-dimensional algebra, the cohomology of degree one is the space of the one-forms
`∑ i, c i dxᵢ` with constant coefficients in the Lie algebra: it is isomorphic to the space of
the families of `d` elements of the span of the Lie algebra. -/
theorem twistedCohomology_one_trivial_flatTorus [FiniteDimensional ℝ 𝔸] (d : ℕ) :
    Nonempty ((Connection.trivial (𝓡 d) (FlatTorus d) G).twistedCohomology 1 ≃ₗ[ℝ]
      (Fin d → Submodule.span ℝ (lieAlgebra G))) :=
  ⟨(torusClassEquiv d G).symm⟩

open Manifold in
/-- For the trivial `SU(2)`-connection on the flat torus of dimension `d`, `h^1 = 3 d`: the
product of the first Betti number of the torus and of the dimension of the group. -/
theorem finrank_one_trivial_su2_flatTorus (d : ℕ) :
    Module.finrank ℝ ((Connection.trivial (𝓡 d) (FlatTorus d)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ)).twistedCohomology 1) = 3 * d := by
  rw [finrank_twistedCohomology_one_trivial_flatTorus, span_lieAlgebra_specialUnitaryGroup_two,
    SU2Rep.finrank_su2, mul_comm]

/-- On the flat torus of dimension three, a closed three-manifold, `h^1 = 9` for the trivial
`SU(2)`-connection. -/
theorem finrank_one_trivial_su2_flatTorus_three :
    Module.finrank ℝ ((Connection.trivial (𝓡 3) (Manifold.FlatTorus 3)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ)).twistedCohomology 1) = 9 :=
  finrank_one_trivial_su2_flatTorus 3

open Manifold in
/-- On the flat torus of dimension three the flat `SU(2)`-connection `2π J dx₀`, which is gauge
equivalent to the trivial connection through the gauge transformation
`cos (2π x₀) + sin (2π x₀) J`, has `h^1 = 9` as the trivial connection; here `J` is the diagonal
matrix of entries `i`, `-i`. -/
theorem finrank_one_flatTorus_two_pi
    (A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)), A q ![v] =
      (2 * Real.pi * v 0) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) :
    Module.finrank ℝ (A.twistedCohomology 1) = 9 := by
  obtain ⟨A', hA', hge⟩ := GaugeEquivalenceSanity.exists_gaugeEquivalent_trivial_flatTorus
  have hAA' : A = A' := Connection.ext_apply fun q v => (hA q v).trans (hA' q v).symm
  rw [hAA', ← finrank_eq_of_gaugeEquivalent hge 1]
  exact finrank_one_trivial_su2_flatTorus_three

/-- For the trivial `SU(2)`-connection on the real line the cohomology of degree one vanishes. -/
theorem subsingleton_one_trivial_su2_line :
    Subsingleton ((Connection.trivial 𝓘(ℝ, ℝ) ℝ
      (Matrix.specialUnitaryGroup (Fin 2) ℂ)).twistedCohomology 1) :=
  subsingleton_one_trivial_line

/-- For the multiplicative group of all real numbers and the trivial connection on the real line
the cohomology of degree one vanishes: every one-form `g dt` is the derivative of a function. -/
theorem subsingleton_one_trivial_real_line :
    Subsingleton ((Connection.trivial 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)).twistedCohomology 1) :=
  subsingleton_one_trivial_line

/-! ### Closed three-manifolds -/

open Metric in
/-- On the unit sphere of `ℝ⁴`, a closed three-manifold, the flat `SU(2)`-connection `J dx₁` has
`h^0 = 3`, as the trivial connection, to which it is gauge equivalent; here `J` is the diagonal
matrix of entries `i`, `-i`, and the value of `dx₁` on a tangent vector is the coordinate of
index `1` of its image in `ℝ⁴`. -/
theorem finrank_zero_sphere
    (A : Connection (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ x v, A x ![v] = mvfderiv (𝓡 3) (Subtype.val :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v 1 •
      (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) :
    Module.finrank ℝ (A.twistedCohomology 0) = 3 := by
  obtain ⟨A', hA', -, hge⟩ := GaugeEquivalenceSanity.exists_gaugeEquivalent_trivial_sphere
  have hAA' : A = A' := Connection.ext_apply fun x v => (hA x v).trans (hA' x v).symm
  have hconn : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    refine isConnected_iff_connectedSpace.mp (isConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  rw [hAA', ← finrank_zero_eq_of_gaugeEquivalent hge]
  exact finrank_zero_trivial_su2

open Manifold in
/-- On the flat torus of dimension three, a closed three-manifold, the `SU(2)`-connection
`θ J dx₀` is flat, for every real number `θ`; here `J` is the diagonal matrix of entries `i`,
`-i`. -/
theorem exists_connection_flatTorus_isFlat (θ : ℝ) :
    ∃ A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)), A q ![v] =
        v 0 • (θ • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))) ∧
      A.IsFlat := by
  obtain ⟨A, hA⟩ := exists_connection_torus_const
    (smul_mem_lieAlgebra (su2Mat_mem_lieAlgebra 1 0 0) θ) 2
  rw [su2Mat_one_zero_zero] at hA
  refine ⟨A, hA, ?_⟩
  have hcomm : ∀ (q : FlatTorus 3) (u v : EuclideanSpace ℝ (Fin 3)),
      A q ![u] * A q ![v] = A q ![v] * A q ![u] := by
    intro q u v
    rw [hA, hA, smul_mul_smul_comm, smul_mul_smul_comm (v 0) _ (u 0), mul_comm (u 0)]
  rw [ConnectionSanity.isFlat_iff_extDeriv_eq_zero_of_commute A hcomm]
  apply FlatTorus.pullback_injective
  rw [FlatTorus.pullback_extDeriv]
  have hc : FlatTorus.pullback A.toFun = fun _ => A.toFun (FlatTorus.proj 0) := by
    funext z
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    rw [hv]
    exact (hA _ _).trans (hA _ _).symm
  have h0 : ∀ z, _root_.extDeriv (fun _ : EuclideanSpace ℝ (Fin 3) =>
      (A.toFun (FlatTorus.proj 0) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] _)) z = 0 := by
    intro z
    change ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) =>
        (A.toFun (FlatTorus.proj 0) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] _)) z) = 0
    rw [fderiv_fun_const]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ
      (EuclideanSpace ℝ (Fin 3)) (Matrix (Fin 2) (Fin 2) ℂ))
  rw [hc]
  funext z
  rw [h0]
  rfl

open Manifold in
/-- On the flat torus of dimension three, for the flat `SU(2)`-connection `θ J dx₀` with
`sin θ ≠ 0`, one has `h^0 = 1`: the parallel sections are the constant multiples of `J`, the
matrices of `su(2)` commuting with the holonomy along the first circle; here `J` is the diagonal
matrix of entries `i`, `-i`. -/
theorem finrank_zero_flatTorus {θ : ℝ} (hθ : Real.sin θ ≠ 0)
    (A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)), A q ![v] =
      v 0 • (θ • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))) :
    Module.finrank ℝ (A.twistedCohomology 0) = 1 := by
  have := connectedSpace_flatTorus 3
  rw [← su2Mat_one_zero_zero] at hA
  have hmap : A.parallelFunctions.map (LinearMap.proj (FlatTorus.proj 0) :
      (FlatTorus 3 → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) =
      Submodule.span ℝ {SU2Rep.su2Mat 1 0 0} := by
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨a, ha⟩ := Connection.exists_smul_of_mem_parallelFunctions_torus hθ A hA hf
        (FlatTorus.proj 0)
      exact Submodule.mem_span_singleton.mpr ⟨a, ha.symm⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨fun _ => SU2Rep.su2Mat 1 0 0, A.const_mem_parallelFunctions
        (Submodule.subset_span (su2Mat_mem_lieAlgebra 1 0 0)) fun q v => ?_, rfl⟩
      refine (congrArg (fun X => SU2Rep.su2Mat 1 0 0 * X) (hA q v)).trans
        (Eq.trans ?_ (congrArg (fun X => X * SU2Rep.su2Mat 1 0 0) (hA q v)).symm)
      simp only [mul_smul_comm, smul_mul_assoc]
  rw [A.finrank_twistedCohomology_zero_eq_finrank_map (FlatTorus.proj 0), hmap,
    finrank_span_singleton]
  intro h
  have := SU2Rep.su2Mat_eq_zero_iff.mp h
  norm_num at this

open Manifold in
/-- The value `θ = π / 2`: for the flat `SU(2)`-connection `(π / 2) J dx₀` on the flat torus of
dimension three, whose holonomy along the first circle is `J`, one has `h^0 = 1`. -/
theorem finrank_zero_flatTorus_pi_div_two
    (A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)), A q ![v] =
      v 0 • ((Real.pi / 2) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))) :
    Module.finrank ℝ (A.twistedCohomology 0) = 1 :=
  finrank_zero_flatTorus (by rw [Real.sin_pi_div_two]; exact one_ne_zero) A hA

open Manifold in
/-- On the flat torus of dimension three there is an `SU(2)`-connection with form
`(cos (2π x₁) J + sin (2π x₁) K) dx₂` and `h^0 = 0`; here `J` is the diagonal matrix of entries
`i`, `-i`, and `K` is the rotation matrix of rows `0, 1` and `-1, 0`. -/
theorem exists_connection_flatTorus_finrank_zero :
    ∃ A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ z v : EuclideanSpace ℝ (Fin 3), A (FlatTorus.proj z) ![v] =
        v 2 • (Real.cos (2 * Real.pi * z 1) •
            (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
          Real.sin (2 * Real.pi * z 1) • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ))) ∧
      Module.finrank ℝ (A.twistedCohomology 0) = 0 := by
  obtain ⟨A, hA⟩ := exists_connection_torus_twist
  refine ⟨A, ?_, ?_⟩
  · rw [← su2Mat_one_zero_zero, ← su2Mat_zero_one_zero]
    exact hA
  · have hs : Subsingleton A.parallelFunctions :=
      ⟨fun f g => Subtype.ext ((A.eq_zero_of_mem_parallelFunctions_torus hA f.2).trans
        (A.eq_zero_of_mem_parallelFunctions_torus hA g.2).symm)⟩
    have := A.twistedCohomologyZeroEquiv.injective.subsingleton
    exact Module.finrank_zero_of_subsingleton

/-! ### Quotients of the three-sphere of unit quaternions -/

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

open Metric Manifold3 Quaternion in
/-- On the Poincaré homology sphere, the orbit space of the three-sphere of unit quaternions
under left multiplication by the binary icosahedral group, the flat `SU(2)`-connection whose
pull-back to the sphere is the form `x⁻¹ dx` has `h^0 = 0`: no non-zero matrix of `su(2)`
commutes with the binary icosahedral group. -/
theorem finrank_zero_poincareSphere
    (A : Connection (𝓡 3) (SphereQuotient binaryIcosahedral)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x),
      A (SphereQuotient.mk binaryIcosahedral x)
          ![mfderiv (𝓡 3) (𝓡 3) (SphereQuotient.mk binaryIcosahedral) x v] =
        toMatrix (star (x : ℍ[ℝ]) *
          mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x v)) :
    Module.finrank ℝ (A.twistedCohomology 0) = 0 := by
  rw [MaurerCartan.eq_quotientForm_of_pullback _ A hA]
  have := MaurerCartan.subsingleton_twistedCohomology_zero_quotientForm_binaryIcosahedral
  exact Module.finrank_zero_of_subsingleton

open Metric Manifold3 Quaternion in
/-- On the real projective three-space, the orbit space of the three-sphere of unit quaternions
under the group `{1, -1}`, the flat `SU(2)`-connection whose pull-back to the sphere is the form
`x⁻¹ dx` has `h^0 = 3`: its holonomy is central, and every matrix of `su(2)` commutes with it. -/
theorem finrank_zero_projectiveSpace
    (A : Connection (𝓡 3) (SphereQuotient signSubgroup) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x),
      A (SphereQuotient.mk signSubgroup x)
          ![mfderiv (𝓡 3) (𝓡 3) (SphereQuotient.mk signSubgroup) x v] =
        toMatrix (star (x : ℍ[ℝ]) *
          mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x v)) :
    Module.finrank ℝ (A.twistedCohomology 0) = 3 := by
  rw [MaurerCartan.eq_quotientForm_of_pullback _ A hA]
  exact MaurerCartan.finrank_twistedCohomology_zero_quotientForm_signSubgroup

/-! ### Infinitesimal deformations -/

/-- The curvature of a second connection `A' = A + a`, where `a = A' - A` is a one-form with
values in the Lie algebra: `F_{A'} (u, v) = F_A (u, v) + (d_A a) (u, v) + [a u, a v]`.  To first
order in `a` the curvature changes by `d_A a`, so that the one-forms `a` with `d_A a = 0` are the
infinitesimal deformations of a flat connection `A` among the flat connections. -/
theorem curvature_eq_curvature_add_covariantExtDeriv (A A' : Connection I M G) (x : M)
    (u v : TangentSpace I x) :
    A'.curvature x ![u, v] = A.curvature x ![u, v] +
      A.covariantExtDeriv (A'.toFun - A.toFun) x ![u, v] +
      ((A' x ![u] - A x ![u]) * (A' x ![v] - A x ![v]) -
        (A' x ![v] - A x ![v]) * (A' x ![u] - A x ![u])) := by
  have hsub : Manifold.extDeriv I (A'.toFun - A.toFun) x =
      Manifold.extDeriv I A'.toFun x - Manifold.extDeriv I A.toFun x := by
    have h : A'.toFun - A.toFun = A'.toFun + (-1 : ℝ) • A.toFun := by
      funext y
      change A'.toFun y - A.toFun y = A'.toFun y + (-1 : ℝ) • A.toFun y
      rw [sub_eq_add_neg]
      congr 1
      exact (neg_one_smul ℝ (A.toFun y)).symm
    rw [h, Manifold.extDeriv_add A'.smooth' (A.smooth'.const_smul (-1)), Manifold.extDeriv_smul]
    change Manifold.extDeriv I A'.toFun x + (-1 : ℝ) • Manifold.extDeriv I A.toFun x = _
    rw [sub_eq_add_neg]
    congr 1
    exact neg_one_smul ℝ (Manifold.extDeriv I A.toFun x)
  rw [ConnectionSanity.curvature_apply, ConnectionSanity.curvature_apply,
    covariantExtDeriv_apply_one, hsub]
  change _ = _ + (Manifold.extDeriv I A'.toFun x ![u, v] - Manifold.extDeriv I A.toFun x ![u, v] +
    ((A x ![u] * (A' x ![v] - A x ![v]) - (A' x ![v] - A x ![v]) * A x ![u]) -
      (A x ![v] * (A' x ![u] - A x ![u]) - (A' x ![u] - A x ![u]) * A x ![v]))) + _
  noncomm_ring

/-! ### The group of units as a Lie group -/

section Units

variable [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸] (A : Connection I M (IsUnit.submonoid 𝔸))

open ComplementaryLemmas.TwistedUnits

/-- Let the structure group be the group of units of a finite-dimensional algebra, for instance
`GL(n)`.  The covariant exterior derivative is the one of the units as a Lie group, with the
bracket of left invariant vector fields, for the same connection form. -/
theorem covariantExtDeriv_eq_twistedDiff {k : ℕ} (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) :
    A.covariantExtDeriv η = LieGroup.twistedDiff 𝓘(ℝ, 𝔸) I (linearForm A) η :=
  (twistedDiff_linearForm A η).symm

/-- For the group of units of a finite-dimensional algebra the cohomology is, in every degree, the
twisted de Rham cohomology with the units as a Lie group. -/
theorem nonempty_equiv_twistedCohomology_lieGroup [FiniteDimensional ℝ E] (k : ℕ) : Nonempty
    (A.twistedCohomology k ≃ₗ[ℝ] LieGroup.twistedCohomology 𝓘(ℝ, 𝔸) I (linearForm A) k) :=
  nonempty_linearEquiv A k

end Units

end Gauge.TwistedCohomologySanity
