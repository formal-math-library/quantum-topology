import Canon.Algebra.Lie.UniversalEnveloping.PBW
import Canon.Algebra.Lie.TraceForm
import Canon.RingTheory.FilteredRing.GoodFiltration
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.LinearAlgebra.TensorProduct.Tower

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct

namespace Module.End

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]

/-- `End_A(A)`: the `R`-subalgebra of `End_R(A)` of the `A`-linear endomorphisms of the commutative
`R`-algebra `A`, i.e. the `R`-linear `T` with `T (a b) = a T(b)`. It contains the multiplications
`b ↦ a b` (`Algebra.lmul R A`), and `T ↦ T 1` identifies it with `A`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §5, p. 18, prose.
Catalogue: rt-con-endomorphism-lie-algebra-end-k-linear-endomorphisms-end. -/
def selfLinearSubalgebra : Subalgebra R (Module.End R A) where
  carrier := {T | ∀ a b : A, T (a * b) = a * T b}
  mul_mem' {S T} hS hT a b := by
    show S (T (a * b)) = a * S (T b)
    rw [hT, hS]
  add_mem' {S T} hS hT a b := by
    show S (a * b) + T (a * b) = a * (S b + T b)
    rw [hS, hT, mul_add]
  algebraMap_mem' r a b := by
    show (algebraMap R (Module.End R A) r) (a * b) = a * (algebraMap R (Module.End R A) r) b
    simp only [Module.algebraMap_end_apply, mul_smul_comm]

end Module.End

namespace UniversalEnvelopingAlgebra

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The standard filtration of `U(g)`: `F_p U(g)` is the
`R`-submodule `(R·1 + ι(g))^p` spanned by the products of at most `p` elements of `g`
(`F_0 U(g) = R·1`, `F_1 U(g) = R·1 + ι(g)`, `F_p · F_q ⊆ F_{p+q}`, `⋃_p F_p U(g) = U(g)`).
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 11, prose.
Catalogue: rt-con-pbw-filtration. -/
def standardFiltration (p : ℕ) : Submodule R (UniversalEnvelopingAlgebra R L) :=
  (1 ⊔ LinearMap.range (ι R (L := L)).toLinearMap) ^ p

/-- The filtration `F_p U° = O_X ⊗_k F_p U(g)` on sections: for an `R`-algebra `A` (the sections of
`O_X`), the `A`-submodule `A ⊗_R F_p U(g)` of `A ⊗_R U(g)` (the image of the base change of the
inclusion `F_p U(g) ⊆ U(g)`); `F_0 = A ⊗ 1` and `F_1 = A ⊗ 1 + A ⊗ g`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 11, prose.
Catalogue: rt-con-pbw-filtration. -/
def standardFiltrationBaseChange (A : Type w) [CommRing A] [Algebra R A] (p : ℕ) :
    Submodule A (A ⊗[R] UniversalEnvelopingAlgebra R L) :=
  (standardFiltration R L p).baseChange A

/-- The differentiation homomorphism `τ : U(g) → End_R(A)` attached to an infinitesimal action
`α : g → Der_R(A)` of `g` on `A` (the sections of `O_X` on an open set, `α(x)` the vector field
of `x`): the `R`-algebra morphism extending `ι x ↦ α(x)`; its image consists of differential
operators, `τ(F_p U(g))` of order at most `p`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 10, prose.
Catalogue: rt-con-differentiation-homomorphism-u. -/
noncomputable def differentiation (A : Type w) [CommRing A] [Algebra R A]
    (α : L →ₗ⁅R⁆ Derivation R A A) : UniversalEnvelopingAlgebra R L →ₐ[R] Module.End R A :=
  lift R ((LieModule.toEnd R (Derivation R A A) A).comp α)

end UniversalEnvelopingAlgebra

namespace LieAlgebra

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The fixed subalgebra `g^σ = {x ∈ g | σ x = x}` of a Lie algebra automorphism `σ`; for `σ` an
involution it is the symmetric (involutive) subalgebra `k` of the pair `(g, k)`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §2, unnumbered
(p. 86, prose, before Proposition 2.2).
Catalogue: rt-def-symmetric-subalgebra. -/
def fixedSubalgebra (σ : L ≃ₗ⁅R⁆ L) : LieSubalgebra R L where
  carrier := {x | σ x = x}
  zero_mem' := map_zero σ
  add_mem' {x y} hx hy := by
    show σ (x + y) = x + y
    rw [map_add, hx, hy]
  smul_mem' c x hx := by
    show σ (c • x) = c • x
    rw [map_smul, hx]
  lie_mem' {x y} hx hy := by
    show σ ⁅x, y⁆ = ⁅x, y⁆
    rw [LieEquiv.map_lie, hx, hy]

end LieAlgebra

namespace LieSubalgebra

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A symmetric (involutive) subalgebra: `K = g^σ` is the fixed subalgebra of an involution `σ`
of `g` (a Lie algebra automorphism with `σ² = id`; `σ = id` is allowed).
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §2, unnumbered
(p. 86, prose, before Proposition 2.2).
Catalogue: rt-def-symmetric-subalgebra. -/
def IsSymmetric (K : LieSubalgebra R L) : Prop :=
  ∃ σ : L ≃ₗ⁅R⁆ L, (∀ x, σ (σ x) = x) ∧ K = LieAlgebra.fixedSubalgebra σ

end LieSubalgebra
