/-
The orientation transport of a path of self-adjoint Fredholm operators.
-/
import Canon.LinearAlgebra.ExteriorPower.DetLine
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Orientation transport

The determinant line of a Fredholm operator `T` from `X` to the Hilbert space `𝓗` is
`det T = det (ker T) ⊗ (det (coker T))^*`, with the orthogonal complement of the range as the
cokernel.  The lines of a continuous family of Fredholm operators form a line bundle: if a subspace
`V` of finite dimension satisfies `range T + V = 𝓗` for all `T` of the family, then the kernels of
the operators `T_V (x, v) = T x + v` are a vector bundle, and `det T` is naturally isomorphic to
`det (ker T_V) ⊗ (det V)^*`.

An unbounded self-adjoint operator in `𝓗` is given by its domain `X`, with a norm equivalent to the
graph norm, and by the inclusion `j` of the domain.  Its cokernel is its kernel, and so `det T` is
canonically the line of real numbers.  A trivialisation of the line bundle along a path of
self-adjoint Fredholm operators need not respect these isomorphisms.  The orientation transport of
the path is the sign by which it fails to do so between the two ends.

## Main definitions

* `FurtherNotions.OrientationTransport.OperatorLine T`: the determinant line of `T`.
* `FurtherNotions.OrientationTransport.IsStabilised T V s s'`: the natural isomorphism from `det T` to
  `det (ker T_V) ⊗ (det V)^*`.
* `FurtherNotions.OrientationTransport.IsTrivialisation T α β s`: trivialisations of the line bundle.
* `FurtherNotions.OrientationTransport.IsSelfAdjointFredholm j T`: self-adjoint Fredholm operators.
* `FurtherNotions.OrientationTransport.HasCanonicalValue j T s r`: the canonical isomorphism from
  `det T` to the real numbers, for such an operator.
* `FurtherNotions.OrientationTransport.IsOrientationTransport j T h ε`: the orientation transport.
-/

open Module Set
open scoped TensorProduct

noncomputable section

namespace FurtherNotions.OrientationTransport

section Lines

variable {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] {m n : ℕ}

/-- A space with a basis of `m` vectors has dimension `m`. -/
theorem finrank_eq_of_basis (a : Basis (Fin m) ℝ A) : finrank ℝ A = m := by
  rw [finrank_eq_card_basis a, Fintype.card_fin]

/-- The element `a₀ ∧ ⋯ ∧ aₘ₋₁` of `det A`, for a basis of `A`. -/
def wedge (a : Basis (Fin m) ℝ A) : detLine ℝ A :=
  exteriorPower.ιMulti ℝ (finrank ℝ A) (a ∘ Fin.cast (finrank_eq_of_basis a))

/-- The element `(a₀ ∧ ⋯ ∧ aₘ₋₁)^*` of the dual line of `det A`: the functional with the value one
on `a₀ ∧ ⋯ ∧ aₘ₋₁`. -/
def wedgeDual (a : Basis (Fin m) ℝ A) : Dual ℝ (detLine ℝ A) :=
  exteriorPower.alternatingMapLinearEquiv (a.reindex (finCongr (finrank_eq_of_basis a).symm)).det

/-- The element `(a₀ ∧ ⋯ ∧ aₘ₋₁) ⊗ (b₀ ∧ ⋯ ∧ bₙ₋₁)^*` of the line `det A ⊗ (det B)^*`. -/
def gen (a : Basis (Fin m) ℝ A) (b : Basis (Fin n) ℝ B) : detLine ℝ A ⊗[ℝ] Dual ℝ (detLine ℝ B) :=
  wedge a ⊗ₜ wedgeDual b

end Lines

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- The cokernel of the operator `T`: the orthogonal complement of its range. -/
abbrev coker (T : X →L[ℝ] 𝓗) : Submodule ℝ 𝓗 :=
  (LinearMap.range (T : X →ₗ[ℝ] 𝓗))ᗮ

/-- The determinant line `det T = det (ker T) ⊗ (det (coker T))^*` of the operator `T`. -/
abbrev OperatorLine (T : X →L[ℝ] 𝓗) : Type _ :=
  detLine ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗)) ⊗[ℝ] Dual ℝ (detLine ℝ (coker T))

/-- The stabilised operator `T_V (x, v) = T x + v` on `X × V`. -/
def stabilised (T : X →L[ℝ] 𝓗) (V : Submodule ℝ 𝓗) : X × V →L[ℝ] 𝓗 :=
  T.coprod V.subtypeL

/-- The kernel of the stabilised operator. -/
abbrev stabilisedKer (T : X →L[ℝ] 𝓗) (V : Submodule ℝ 𝓗) : Submodule ℝ (X × V) :=
  LinearMap.ker (stabilised T V : X × V →ₗ[ℝ] 𝓗)

variable [CompleteSpace 𝓗]

/-- The bases are adapted to the exact sequence `0 → ker T → ker T_V → V → coker T → 0`: the basis
`b` of `ker T_V` consists of the basis `ξ` of `ker T` and of further vectors, whose components in
`V` are the first vectors of the basis `v` of `V`, and the other vectors of `v` are projected to the
basis `f` of `coker T`. -/
def IsAdapted (T : X →L[ℝ] 𝓗) (V : Submodule ℝ 𝓗) {p q m : ℕ}
    (ξ : Basis (Fin p) ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗))) (f : Basis (Fin m) ℝ (coker T))
    (b : Basis (Fin (p + q)) ℝ (stabilisedKer T V)) (v : Basis (Fin (q + m)) ℝ V) : Prop :=
  (∀ i, (b (Fin.castAdd q i) : X × V) = ((ξ i : X), 0)) ∧
    (∀ k, v (Fin.castAdd m k) = (b (Fin.natAdd p k) : X × V).2) ∧
    ∀ i, (coker T).orthogonalProjectionOnto (v (Fin.natAdd q i)) = f i

/-- The natural isomorphism from `det T` to `det (ker T_V) ⊗ (det V)^*` takes `s` to `s'`.  With the
signs of Knudsen and Mumford it takes `ξ ⊗ f^*` to `(-1)^(N (N + 1) / 2) b ⊗ v^*` for adapted bases,
where `N` is the sum of the dimensions of `coker T` and of `V`. -/
def IsStabilised (T : X →L[ℝ] 𝓗) (V : Submodule ℝ 𝓗) (s : OperatorLine T)
    (s' : detLine ℝ (stabilisedKer T V) ⊗[ℝ] Dual ℝ (detLine ℝ V)) : Prop :=
  ∃ (p q m : ℕ) (ξ : Basis (Fin p) ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗)))
    (f : Basis (Fin m) ℝ (coker T)) (b : Basis (Fin (p + q)) ℝ (stabilisedKer T V))
    (v : Basis (Fin (q + m)) ℝ V) (c : ℝ), IsAdapted T V ξ f b v ∧ s = c • gen ξ f ∧
      s' = (c * (-1) ^ ((m + (q + m)) * (m + (q + m) + 1) / 2)) • gen b v

/-- The family `s` is a trivialisation of the line bundle of the determinant lines of the operators
`T t` over the interval `[α, β]`, a continuous section without zeros: for a subspace `V` of finite
dimension which stabilises all these operators, a basis `v` of `V` and a continuous family of bases
`e t` of the kernels of the stabilised operators, the natural isomorphisms take `s t` to
`c t • e t ⊗ v^*`, where `c` is a continuous function without zeros. -/
def IsTrivialisation (T : ℝ → X →L[ℝ] 𝓗) (α β : ℝ) (s : ∀ t : Icc α β, OperatorLine (T t)) : Prop :=
  ∃ (V : Submodule ℝ 𝓗) (m n : ℕ) (v : Basis (Fin n) ℝ V)
    (e : ∀ t : Icc α β, Basis (Fin m) ℝ (stabilisedKer (T t) V)) (c : Icc α β → ℝ),
    (∀ t : Icc α β, Function.Surjective (stabilised (T t) V)) ∧
      (∀ i, Continuous fun t => (e t i : X × V)) ∧ Continuous c ∧ (∀ t, c t ≠ 0) ∧
      ∀ t : Icc α β, IsStabilised (T t) V (s t) (c t • gen (e t) v)

/-- The operator `T`, with its domain `X` included in the Hilbert space `𝓗` by `j`, is an unbounded
*self-adjoint Fredholm operator* in `𝓗`, and the norm of `X` is equivalent to its graph norm.

See more: bohn-intro-sw-3-manifolds p.148
Convention: the domain `W` is the image of the normed space `X`, so that the operators with one domain are bounded operators on `X`. -/
structure IsSelfAdjointFredholm (j T : X →L[ℝ] 𝓗) : Prop where
  /-- The inclusion of the domain is injective. -/
  injective : Function.Injective j
  /-- The operator with the graph of all `(j x, T x)` is self-adjoint. -/
  isSelfAdjoint : IsSelfAdjoint
    (LinearMap.range ((j : X →ₗ[ℝ] 𝓗).prod (T : X →ₗ[ℝ] 𝓗))).toLinearPMap
  /-- The graph norm bounds the norm of the domain. -/
  exists_norm_le : ∃ C, ∀ x, ‖x‖ ≤ C * (‖j x‖ + ‖T x‖)
  /-- The kernel has finite dimension. -/
  finiteDimensional_ker : FiniteDimensional ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗))
  /-- The range is closed; its orthogonal complement is the kernel. -/
  isClosed_range : IsClosed (LinearMap.range (T : X →ₗ[ℝ] 𝓗) : Set 𝓗)

omit [CompleteSpace 𝓗] in
/-- The canonical isomorphism from the determinant line of the self-adjoint operator `T`, whose
domain is included by `j`, to the real numbers takes `s` to `r`.  The kernel is the cokernel, and
the isomorphism takes `ξ ⊗ ξ^*` to `(-1)^(p (p + 1) / 2)`, where `p` is the dimension of the
kernel. -/
def HasCanonicalValue (j T : X →L[ℝ] 𝓗) (s : OperatorLine T) (r : ℝ) : Prop :=
  ∃ (p : ℕ) (ξ : Basis (Fin p) ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗))) (f : Basis (Fin p) ℝ (coker T))
    (c : ℝ), (∀ i, (f i : 𝓗) = j (ξ i)) ∧ s = c • gen ξ f ∧ r = c * (-1) ^ (p * (p + 1) / 2)

/-- The number `ε` is the *orientation transport* along the path `T t`, `α ≤ t ≤ β`, a continuous
path of self-adjoint Fredholm operators with the common domain `X`, which `j` includes in the
Hilbert space `𝓗`.  A trivialisation of the line bundle of their determinant lines gives an
isomorphism from the line at `α` to the line at `β`; with the canonical isomorphisms of these lines
with the real numbers it becomes the multiplication by a number, and `ε` is the sign of this number.

See more: bohn-intro-sw-3-manifolds p.149 ; bohn-intro-sw-3-manifolds p.148 ; bohn-intro-sw-3-manifolds p.138 ; bohn-intro-sw-3-manifolds p.135 ; bohn-intro-sw-3-manifolds p.130
Convention: the domain `W` is the normed space `X`, its norm equivalent to the graph norms; `coker T` is the orthogonal complement of the range; the line bundle over the interval is given by one stabiliser, a subspace of `𝓗`; signs of Knudsen and Mumford. -/
def IsOrientationTransport (j : X →L[ℝ] 𝓗) (T : ℝ → X →L[ℝ] 𝓗) {α β : ℝ} (h : α ≤ β) (ε : ℤ) :
    Prop :=
  ContinuousOn T (Icc α β) ∧ (∀ t ∈ Icc α β, IsSelfAdjointFredholm j (T t)) ∧
    ∃ (s : ∀ t : Icc α β, OperatorLine (T t)) (r₀ r₁ : ℝ), IsTrivialisation T α β s ∧
      HasCanonicalValue j (T α) (s ⟨α, left_mem_Icc.2 h⟩) r₀ ∧
      HasCanonicalValue j (T β) (s ⟨β, right_mem_Icc.2 h⟩) r₁ ∧ ε = SignType.sign (r₁ / r₀)

end FurtherNotions.OrientationTransport
