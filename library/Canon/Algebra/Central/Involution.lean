import Mathlib.Algebra.Star.Module
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.SimpleModule.Basic

open Module

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The *adjoint involution* of a nondegenerate symmetric or skew-symmetric bilinear form `φ` on
a finite-dimensional vector space `W`: `α ↦ α*`, where `φ (α* v) w = φ v (α w)` for all `v w`
(Mathlib's `leftAdjointOfNondegenerate`), as an involution (`StarRing` structure) of `End_K(W)`.
The map `α ↦ α*` exists for every nondegenerate `φ`; it is involutive because `φ` is symmetric
(`φ w v = φ v w`) or skew-symmetric (`φ w v = -φ v w`), which is the hypothesis `hφ`.

See more: Milne, Introduction to Shimura varieties, p. 80, prose.
Catalogue: nt-def-adjoint-involution. -/
@[instance_reducible]
noncomputable def adjointInvolution (φ : LinearMap.BilinForm K V) (hφn : φ.Nondegenerate)
    (hφ : φ.IsSymm ∨ ∀ v w, φ w v = -φ v w) : StarRing (Module.End K V) where
  star α := φ.leftAdjointOfNondegenerate hφn α
  star_involutive α := by
    refine ((φ.isAdjointPair_iff_eq_of_nondegenerate hφn _ _).1 fun x y => ?_).symm
    have h := φ.isAdjointPairLeftAdjointOfNondegenerate hφn α y x
    rcases hφ with hs | hs
    · rw [hs.eq x, h, hs.eq (α x) y]
    · rw [hs (φ.leftAdjointOfNondegenerate hφn α y) x, h, hs y (α x)]
  star_mul a b := ((φ.isAdjointPair_iff_eq_of_nondegenerate hφn _ _).1
    ((φ.isAdjointPairLeftAdjointOfNondegenerate hφn b).mul
      (φ.isAdjointPairLeftAdjointOfNondegenerate hφn a))).symm
  star_add a b := ((φ.isAdjointPair_iff_eq_of_nondegenerate hφn _ _).1
    ((φ.isAdjointPairLeftAdjointOfNondegenerate hφn a).add
      (φ.isAdjointPairLeftAdjointOfNondegenerate hφn b))).symm

end LinearMap.BilinForm

/-- A *sesquilinear form* on a left module `V` over a ring with involution `(A, σ)` (here `σ` is
`star`), valued in `A`: a bi-additive `ψ : V → V → A` with `ψ (a • u) (b • v) = a * ψ u v * σ b`.
Hermitian and skew-hermitian forms are the sesquilinear forms satisfying `SesqForm.IsHermitian`,
resp. `SesqForm.IsSkewHermitian`. No hypothesis on `A` (central simple in the source) is imposed.

See more: Milne, Introduction to Shimura varieties, §8, p. 81, Aside
Catalogue: nt-def-hermitian-form-skew-hermitian-form-over-an-algebra-with-invo. -/
structure SesqForm (A V : Type*) [Ring A] [StarRing A] [AddCommGroup V] [Module A V] where
  /-- The underlying map `V → V → A`. -/
  toFun : V → V → A
  /-- Additivity in the first variable. -/
  map_add_left : ∀ u u' v, toFun (u + u') v = toFun u v + toFun u' v
  /-- Additivity in the second variable. -/
  map_add_right : ∀ u v v', toFun u (v + v') = toFun u v + toFun u v'
  /-- `A`-linearity in the first variable: `ψ (a • u) v = a * ψ u v`. -/
  map_smul_left : ∀ (a : A) u v, toFun (a • u) v = a * toFun u v
  /-- `σ`-semilinearity in the second variable: `ψ u (b • v) = ψ u v * σ b`. -/
  map_smul_right : ∀ (b : A) u v, toFun u (b • v) = toFun u v * star b

namespace SesqForm

variable {A V : Type*} [Ring A] [StarRing A] [AddCommGroup V] [Module A V]

/-- A sesquilinear form is applied as a function of two variables.

See more: Milne, Introduction to Shimura varieties, §8, p. 81, Aside
Catalogue: nt-def-hermitian-form-skew-hermitian-form-over-an-algebra-with-invo. -/
instance : CoeFun (SesqForm A V) fun _ => V → V → A := ⟨SesqForm.toFun⟩

/-- A sesquilinear form `ψ` is *hermitian* if `ψ v u = σ (ψ u v)` for all `u v`.

See more: Milne, Introduction to Shimura varieties, §8, p. 81, Aside
Catalogue: nt-def-hermitian-form-skew-hermitian-form-over-an-algebra-with-invo. -/
def IsHermitian (ψ : SesqForm A V) : Prop := ∀ u v, ψ v u = star (ψ u v)

/-- A sesquilinear form `ψ` is *skew-hermitian* if `ψ v u = -σ (ψ u v)` for all `u v`.

See more: Milne, Introduction to Shimura varieties, §8, p. 81, Aside
Catalogue: nt-def-hermitian-form-skew-hermitian-form-over-an-algebra-with-invo. -/
def IsSkewHermitian (ψ : SesqForm A V) : Prop := ∀ u v, ψ v u = -star (ψ u v)

open Classical in
/-- The *adjoint involution* `τ` of a sesquilinear form `ψ` on `End_A(V)`: `τ α` is the
endomorphism with `ψ (τ α u) v = ψ u (α v)` for all `u v`. For `ψ` nondegenerate and hermitian or
skew-hermitian (the source's hypotheses) such an endomorphism exists and is unique, and `τ` is an
involution; where no such endomorphism exists the value is `0` (a junk value, never used).

See more: Milne, Introduction to Shimura varieties, §8, p. 81, Aside
Catalogue: nt-def-adjoint-involution-2. -/
noncomputable def adjointInvolution (ψ : SesqForm A V) (α : Module.End A V) : Module.End A V :=
  if h : ∃ β : Module.End A V, ∀ u v, ψ (β u) v = ψ u (α v) then h.choose else 0

end SesqForm

/-- The three types of Albert's classification of semisimple algebras with involution, labelled as
in Milne by the group they give: (A) (unitary, second kind); (C) (first kind, `σ` orthogonal in
Albert's sense, e.g. the transpose or the adjoint of a symmetric form; group `GSp`, Example 8.6);
(BD) (first kind, `σ` symplectic in Albert's sense, e.g. the adjoint of an alternating form or the
canonical involution of a quaternion algebra; group orthogonal).

See more: Milne, Introduction to Shimura varieties, §8, p. 81, prose.
Catalogue: nt-def-type-a-c-bd-albert-classification-of-an-algebra-with-involut. -/
inductive AlbertType
  /-- Type (A): unitary, involution of the second kind. -/
  | A
  /-- Type (C): first kind, `σ` orthogonal in Albert's sense (transpose); group symplectic. -/
  | C
  /-- Type (BD): first kind, `σ` symplectic in Albert's sense; group orthogonal. -/
  | BD
  deriving DecidableEq

variable (k B : Type*) [Field k] [Ring B] [Algebra k B] [StarRing B]

/-- A `k`-algebra `B` with involution `σ` (`star`) has *type* (A), (C) or (BD). Every type
requires `σ` to be `k`-linear, stated as `σ` fixing the scalars `algebraMap k B c` (equivalent,
since scalars are central and `σ` is additive and anti-multiplicative; `k` needs no star structure,
so `k = ℂ` is allowed). Write `F` for the centre and `eB` for the factor cut out by a central
idempotent `e`. Type (A): `σ` acts nontrivially on the centre of every `σ`-stable factor `eB`
(`e ≠ 0`, `σ e = e`). Types (C), (BD): `σ` is trivial on `F`, and on every factor `eB` (`e ≠ 0`)
the `σ`-symmetric elements have dimension `>`, resp. `<`, that of the `σ`-skew elements
(`n(n±1)/2` per simple factor of degree `n`; Milne's models are `M_n` with the transpose for (C)
and `M_n` with the adjoint of an alternating form for (BD)); these are taken as `k`-spans, which
for `k`-linear `σ` are the symmetric and skew elements themselves. This is the source's base-change definition
in characteristic `≠ 2` (Milne's `k` has characteristic `0`); finite-dimensionality and
semisimplicity of `B` are hypotheses of the statements, not built in. The zero algebra has every
type.

See more: Milne, Introduction to Shimura varieties, §8, p. 81, prose.
Catalogue: nt-def-type-a-c-bd-albert-classification-of-an-algebra-with-involut. -/
def IsOfAlbertType (t : AlbertType) : Prop :=
  (∀ c : k, star (algebraMap k B c) = algebraMap k B c) ∧
    match t with
    | .A => ∀ e ∈ Subalgebra.center k B, IsIdempotentElem e → star e = e → e ≠ 0 →
        ∃ z ∈ Subalgebra.center k B, star (e * z) ≠ e * z
    | .C => (∀ z ∈ Subalgebra.center k B, star z = z) ∧
        ∀ e ∈ Subalgebra.center k B, IsIdempotentElem e → e ≠ 0 →
          finrank k ↥(Submodule.span k {x : B | star x = -x} ⊓
              LinearMap.range (LinearMap.mulLeft k e)) <
            finrank k ↥(Submodule.span k {x : B | star x = x} ⊓
              LinearMap.range (LinearMap.mulLeft k e))
    | .BD => (∀ z ∈ Subalgebra.center k B, star z = z) ∧
        ∀ e ∈ Subalgebra.center k B, IsIdempotentElem e → e ≠ 0 →
          finrank k ↥(Submodule.span k {x : B | star x = x} ⊓
              LinearMap.range (LinearMap.mulLeft k e)) <
            finrank k ↥(Submodule.span k {x : B | star x = -x} ⊓
              LinearMap.range (LinearMap.mulLeft k e))

/-- A `k`-algebra `A` over a field is *separable* if it is finite-dimensional, semisimple, and its
centre is étale over `k`.

See more: Milne, Introduction to Shimura varieties, §A, Hermitian forms (details for §8),
unnumbered.
Catalogue: nt-def-separable-algebra. -/
structure Algebra.IsSeparableAlgebra (k A : Type*) [Field k] [Ring A] [Algebra k A] : Prop where
  /-- `A` is finite-dimensional over `k`. -/
  finite : Module.Finite k A
  /-- `A` is a semisimple ring. -/
  isSemisimpleRing : IsSemisimpleRing A
  /-- The centre of `A` is étale over `k`. -/
  etale_center : Algebra.Etale k (Subalgebra.center k A)

/-- The *reduced determinant* of `g ∈ End_B(V)`, for `B` split by `u : M_n(F) ≃ B` over its
centre `F`: the ordinary `F`-determinant of `g` restricted to `u(E_{ii}) V`, the image of a
rank-one idempotent (Milne takes `i = 1`). For `B` central simple over `k` and `V` simple this is
the reduced norm. The non-split case is by Galois descent from a splitting field and is not
defined here.

This is Milne's value only when `u(E_{ii}) V` is free of finite rank over `F` (automatic when `F`
is a field and `V` is finite-dimensional over `F`); statements about it carry that hypothesis.
Otherwise `LinearMap.det` returns its junk value `1`: over a product of fields `F = ∏ F_j` this
differs from the source's componentwise determinant whenever the components of `u(E_{ii}) V`
have different ranks.

See more: Milne, Introduction to Shimura varieties, §8, p. 81, prose.
Catalogue: nt-con-reduced-norm-reduced-determinant. -/
noncomputable def LinearMap.reducedDet {F B V n : Type*} [CommRing F] [Ring B] [Algebra F B]
    [AddCommGroup V] [Module B V] [Module F V] [IsScalarTower F B V] [Fintype n] [DecidableEq n]
    (u : Matrix n n F ≃ₐ[F] B) (i : n) (g : V →ₗ[B] V) : F :=
  LinearMap.det ((g.restrictScalars F).restrict
    (p := LinearMap.range (DistribSMul.toLinearMap F V (u (Matrix.single i i 1))))
    (q := LinearMap.range (DistribSMul.toLinearMap F V (u (Matrix.single i i 1))))
    (by
      rintro _ ⟨v, rfl⟩
      exact ⟨g v, (g.map_smul _ v).symm⟩))
