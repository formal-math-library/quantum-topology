/-
The covariant exterior derivative of a connection on the trivial bundle and its cohomology.
-/
import Mathlib.LinearAlgebra.Quotient.Basic
import Canon.Gauge.Connection
import Canon.Lemmas.Manifold.DifferentialForm.Linear

/-!
# The covariant derivative complex of a connection

Let `A` be a connection on the trivial principal `G`-bundle over a manifold `M`, where `G` is a
group of matrices, that is, a submonoid of a real normed algebra `𝔸` (`Gauge.Connection`).  The
covariant exterior derivative of an `𝔸`-valued form `η` is `d_A η = dη + [A ∧ η]`, with the
commutator of `𝔸` as bracket.  On forms with values in the Lie algebra of `G` it gives the
covariant derivative complex, whose cohomology `H^k(M, d_A)` is the twisted de Rham cohomology of
`M` with coefficients in the adjoint bundle.

## Main definitions

* `Gauge.commutator 𝔸`: the commutator `X * Y - Y * X` as a continuous bilinear map.
* `Gauge.Connection.covariantExtDeriv A η`: the form `d_A η = dη + [A ∧ η]`.
* `Gauge.lieAlgebraForms I M G k`: the real vector space of smooth forms of degree `k` with values
  in the Lie algebra of `G`.
* `Gauge.Connection.twistedCohomology A k`: the real vector space `H^k(M, d_A)`.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The commutator of a real normed algebra `𝔸`, as a continuous bilinear map: it sends `X` and
`Y` to `X * Y - Y * X`. -/
def commutator (𝔸 : Type*) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] : 𝔸 →L[ℝ] 𝔸 →L[ℝ] 𝔸 :=
  ContinuousLinearMap.mul ℝ 𝔸 - (ContinuousLinearMap.mul ℝ 𝔸).flip

/-- The covariant exterior derivative `d_A η = dη + [A ∧ η]` of a form `η` of degree `k` with
values in `𝔸`, for a connection `A`.  The bracket is the commutator of `𝔸`: on tangent vectors
`v₀, …, vₖ` the form `[A ∧ η]` is the sum over `i` of
`(-1) ^ i • (A vᵢ * η (v₀, …, vₖ without vᵢ) - η (v₀, …, vₖ without vᵢ) * A vᵢ)`.  On a function
`f` (degree zero) this is `d_A f = df + [A, f]`.

See more: ohtsuki-problems-invariants p.103
Convention: the exterior derivative and the bracket carry no factorial factors, as in `Manifold.extDeriv` and `Manifold.wedgeOne`; defined for every family `η`: at a point where `η` read in the chart is not differentiable, `dη` is zero (the default of `Manifold.extDeriv`) and `d_A η` is the bracket term alone. -/
def Connection.covariantExtDeriv (A : Connection I M G) {k : ℕ}
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) :
    (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] 𝔸 :=
  Manifold.extDeriv I η + Manifold.wedgeOne I (commutator 𝔸) A.toFun η

variable (I M G) in
/-- The real vector space `Ω^k(M; 𝔤)` of smooth differential forms of degree `k` on `M` with
values in the Lie algebra `𝔤` of `G`: the smooth `𝔸`-valued forms all of whose values lie in the
real linear span of `Gauge.lieAlgebra G`.  For `SU(n)` the set `Gauge.lieAlgebra G` is a real
subspace and taking the span changes nothing. -/
def lieAlgebraForms (k : ℕ) : Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) where
  carrier := {η | Manifold.IsSmoothForm I η ∧
    ∀ (x : M) (v : Fin k → TangentSpace I x), η x v ∈ Submodule.span ℝ (lieAlgebra G)}
  add_mem' := fun h₁ h₂ => ⟨h₁.1.add h₂.1, fun x v => Submodule.add_mem _ (h₁.2 x v) (h₂.2 x v)⟩
  zero_mem' := ⟨Manifold.isSmoothForm_zero, fun _ _ => Submodule.zero_mem _⟩
  smul_mem' := fun c _ h => ⟨h.1.const_smul c, fun x v => Submodule.smul_mem _ c (h.2 x v)⟩

/-- The covariant exterior derivative `d_A` as a linear map on the space `Ω^k(M; 𝔤)` of smooth
forms with values in the Lie algebra. -/
def Connection.covariantExtDerivLinear (A : Connection I M G) (k : ℕ) :
    lieAlgebraForms I M G k →ₗ[ℝ] ((x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] 𝔸) where
  toFun η := A.covariantExtDeriv η.1
  map_add' η₁ η₂ := by
    simp only [Connection.covariantExtDeriv, Submodule.coe_add,
      Manifold.extDeriv_add η₁.2.1 η₂.2.1, Manifold.wedgeOne_add_right]
    abel
  map_smul' c η := by
    simp only [Connection.covariantExtDeriv, Submodule.coe_smul, Manifold.extDeriv_smul,
      Manifold.wedgeOne_smul_right, RingHom.id_apply, smul_add]

/-- The coboundaries of degree `k` of the covariant derivative complex of `A`: the forms `d_A η`
for `η` a smooth form of degree `k - 1` with values in the Lie algebra; in degree zero only the
zero form. -/
def Connection.coboundaries (A : Connection I M G) :
    (k : ℕ) → Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸)
  | 0 => ⊥
  | k + 1 => LinearMap.range (A.covariantExtDerivLinear k)

set_option backward.inferInstanceAs.wrap false in
/-- The cohomology `H^k(M, d_A)` of the covariant derivative complex
`d_A : Ω^k(M; 𝔤) → Ω^(k+1)(M; 𝔤)` of a connection `A`, in degree `k`: the real vector space of
smooth forms `η` of degree `k` with values in the Lie algebra such that `d_A η = 0`, modulo the
forms `d_A ζ` with `ζ` a smooth form of degree `k - 1` with values in the Lie algebra.  Its
dimension is the number `h^k_A`.

See more: ohtsuki-problems-invariants p.103
Convention: defined for every connection, flat or not (if `A` is not flat, only the coboundaries that are cocycles are divided out); the forms take values in the real span of `Gauge.lieAlgebra G`, which is `Gauge.lieAlgebra G` itself when that set is a real subspace, as for `SU(n)`. -/
def Connection.twistedCohomology (A : Connection I M G) (k : ℕ) : Type _ :=
  LinearMap.ker (A.covariantExtDerivLinear k) ⧸
    (A.coboundaries k).comap ((lieAlgebraForms I M G k).subtype ∘ₗ
      (LinearMap.ker (A.covariantExtDerivLinear k)).subtype)
deriving AddCommGroup, Module ℝ

end Gauge
