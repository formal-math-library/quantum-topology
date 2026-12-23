import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Adjoin.FG

open scoped Pointwise TensorProduct

universe u v w

/-- A commutative differential graded algebra structure on a `K`-algebra `M`: an internal grading
`M = ⊕_{i ≥ 0} M^i` of algebras, a differential `d` of degree `+1` with `d² = 0` satisfying the
graded Leibniz rule, and graded commutativity `ab = (-1)^{ij} ba`.

See more: Deligne, La conjecture de Weil II, (5.3.1), second and third paragraphs (p. 240).
Catalogue: rt-def-eigenvalue-grading-minimal-model-attached-automorphism. -/
structure CommDGAlgebra (K : Type u) (M : Type v) [Field K] [Ring M] [Algebra K M] where
  /-- The degree-`i` piece `M^i`. -/
  deg : ℕ → Submodule K M
  isInternal : DirectSum.IsInternal deg
  one_mem : (1 : M) ∈ deg 0
  mul_mem : ∀ {i j : ℕ} {a b : M}, a ∈ deg i → b ∈ deg j → a * b ∈ deg (i + j)
  /-- The differential. -/
  d : M →ₗ[K] M
  d_mem : ∀ {i : ℕ} {a : M}, a ∈ deg i → d a ∈ deg (i + 1)
  d_comp_d : d ∘ₗ d = 0
  d_mul : ∀ {i : ℕ} {a : M} (b : M), a ∈ deg i → d (a * b) = d a * b + (-1 : K) ^ i • (a * d b)
  mul_comm' : ∀ {i j : ℕ} {a b : M}, a ∈ deg i → b ∈ deg j → a * b = (-1 : K) ^ (i * j) • (b * a)

/-- A commutative dg algebra with an increasing exhaustive filtration `(e_n)_{n ≥ 0}` by finitely
generated graded sub-dg-algebras, as carried by a minimal model in Weil II (5.3.1).

See more: Deligne, La conjecture de Weil II, (5.3.1), second and third paragraphs (p. 240).
Catalogue: rt-def-eigenvalue-grading-minimal-model-attached-automorphism. -/
structure FilteredCommDGAlgebra (K : Type u) (M : Type v) [Field K] [Ring M] [Algebra K M]
    extends CommDGAlgebra K M where
  /-- The filtration `e_n`. -/
  filt : ℕ → Subalgebra K M
  filt_mono : Monotone filt
  filt_exhaustive : ∀ a : M, ∃ n, a ∈ filt n
  filt_graded : ∀ n, Subalgebra.toSubmodule (filt n) = ⨆ i, Subalgebra.toSubmodule (filt n) ⊓ deg i
  filt_d : ∀ {n : ℕ} {a : M}, a ∈ filt n → d a ∈ filt n
  filt_fg : ∀ n, Subalgebra.FG (filt n)

namespace CommDGAlgebra

variable {K : Type u} {M : Type v} {N : Type w} [Field K] [Ring M] [Algebra K M] [Ring N]
  [Algebra K N]

/-- A homotopy between algebra maps `f g : M → N` of commutative dg algebras: a dga map
`M → N ⊗ Λ(t, dt)`, `a ↦ P a + Q a dt` with `P a, Q a ∈ N[t]`, restricting to `f` at `t = 0` and
to `g` at `t = 1`. The differential of `N ⊗ Λ(t, dt)` is `d(n ⊗ ω) = dn ⊗ ω + (-1)^{|n|} n ⊗ dω`.

See more: Deligne, La conjecture de Weil II, (5.3.9) (p. 242).
Catalogue: rt-def-proalgebraic-group-homotopy-classes-automorphisms-aut-h. -/
structure Homotopy (A : CommDGAlgebra K M) (B : CommDGAlgebra K N) (f g : M →ₐ[K] N) where
  /-- The `Λ⁰(t, dt) = K[t]` component. -/
  P : M →ₐ[K] Polynomial N
  /-- The `dt` component. -/
  Q : M →ₗ[K] Polynomial N
  P_mem : ∀ {i : ℕ} {a : M} (k : ℕ), a ∈ A.deg i → (P a).coeff k ∈ B.deg i
  Q_mem : ∀ {i : ℕ} {a : M} (k : ℕ), a ∈ A.deg (i + 1) → (Q a).coeff k ∈ B.deg i
  Q_deg_zero : ∀ {a : M}, a ∈ A.deg 0 → Q a = 0
  Q_mul : ∀ {j : ℕ} (a : M) {b : M}, b ∈ A.deg j →
    Q (a * b) = P a * Q b + (-1 : K) ^ j • (Q a * P b)
  P_d : ∀ (a : M) (k : ℕ), (P (A.d a)).coeff k = B.d ((P a).coeff k)
  Q_d : ∀ {i : ℕ} {a : M} (k : ℕ), a ∈ A.deg i →
    (Q (A.d a)).coeff k = B.d ((Q a).coeff k) + (-1 : K) ^ i • (Polynomial.derivative (P a)).coeff k
  eval_zero : ∀ a : M, (P a).eval 0 = f a
  eval_one : ∀ a : M, (P a).eval 1 = g a

/-- Two algebra maps of commutative dg algebras are homotopic if there is a homotopy between them.

See more: Deligne, La conjecture de Weil II, (5.3.9) (p. 242).
Catalogue: rt-def-proalgebraic-group-homotopy-classes-automorphisms-aut-h. -/
def IsHomotopic (A : CommDGAlgebra K M) (B : CommDGAlgebra K N) (f g : M →ₐ[K] N) : Prop :=
  Nonempty (Homotopy A B f g)

end CommDGAlgebra

namespace FilteredCommDGAlgebra

variable {K : Type u} {M : Type v} [Field K] [Ring M] [Algebra K M]
  (A : FilteredCommDGAlgebra K M)

/-- The automorphisms of `M` commuting with the differential.

See more: Deligne, La conjecture de Weil II, (5.3.9) (p. 242).
Catalogue: rt-def-proalgebraic-group-homotopy-classes-automorphisms-aut-h. -/
def dCommAut : Subgroup (M ≃ₐ[K] M) where
  carrier := {σ | ∀ a, σ (A.d a) = A.d (σ a)}
  mul_mem' {σ τ} hσ hτ a := by
    change σ (τ (A.d a)) = A.d (σ (τ a))
    rw [hτ, hσ]
  one_mem' _ := rfl
  inv_mem' {σ} hσ a := by
    change σ.symm (A.d a) = A.d (σ.symm a)
    apply σ.injective
    rw [σ.apply_symm_apply, hσ, σ.apply_symm_apply]

/-- The group `G` of automorphisms of the commutative dg algebra `M` (graded, commuting with `d`)
that respect every term `e_n` of the filtration; its points over `K` of Deligne's proalgebraic `G`.

See more: Deligne, La conjecture de Weil II, (5.3.9) (p. 242).
Catalogue: rt-def-proalgebraic-group-homotopy-classes-automorphisms-aut-h. -/
def filtAut : Subgroup (M ≃ₐ[K] M) :=
  (⨅ i, MulAction.stabilizer (M ≃ₐ[K] M) (A.deg i)) ⊓
    (⨅ n, MulAction.stabilizer (M ≃ₐ[K] M) (Subalgebra.toSubmodule (A.filt n))) ⊓ A.dCommAut

/-- The normal subgroup `H ⊆ G` generated by the automorphisms homotopic to the identity (for a
minimal model these already form a normal subgroup).

See more: Deligne, La conjecture de Weil II, (5.3.9) (p. 242).
Catalogue: rt-def-proalgebraic-group-homotopy-classes-automorphisms-aut-h. -/
def homotopicToId : Subgroup A.filtAut :=
  Subgroup.normalClosure {σ | CommDGAlgebra.IsHomotopic A.toCommDGAlgebra A.toCommDGAlgebra
    ((σ : M ≃ₐ[K] M) : M →ₐ[K] M) (AlgHom.id K M)}

/-- `H` is normal in `G`, so `G / H` is a group.

See more: Deligne, La conjecture de Weil II, (5.3.9) (p. 242).
Catalogue: rt-def-proalgebraic-group-homotopy-classes-automorphisms-aut-h. -/
instance homotopicToId_normal : A.homotopicToId.Normal := Subgroup.normalClosure_normal

/-- `Aut^h(𝓜) = G / H`, the quotient of the filtered automorphisms by those homotopic to the
identity (the group of `K`-points of Deligne's proalgebraic group).

See more: Deligne, La conjecture de Weil II, (5.3.9) (p. 242).
Catalogue: rt-def-proalgebraic-group-homotopy-classes-automorphisms-aut-h. -/
abbrev AutH : Type v := A.filtAut ⧸ A.homotopicToId

variable {A} (L : Type w) [Field L] [Algebra K L]

/-- The extension of scalars `σ ⊗ L` of `σ ∈ G`, an `L`-linear endomorphism of `L ⊗_K M`.

See more: Deligne, La conjecture de Weil II, (5.3.1), second and third paragraphs (p. 240).
Catalogue: rt-def-eigenvalue-grading-minimal-model-attached-automorphism. -/
noncomputable def baseChangeAut (σ : A.filtAut) : Module.End L (L ⊗[K] M) :=
  LinearMap.baseChange L ((σ : M ≃ₐ[K] M) : M →ₗ[K] M)

/-- The subgroup `Γ ⊆ Lˣ` generated by the eigenvalues of `σ` on `L ⊗_K M`.

See more: Deligne, La conjecture de Weil II, (5.3.1), second and third paragraphs (p. 240).
Catalogue: rt-def-eigenvalue-grading-minimal-model-attached-automorphism. -/
def eigenvalueGroup (σ : A.filtAut) : Subgroup Lˣ :=
  Subgroup.closure {a : Lˣ | (baseChangeAut L σ).HasEigenvalue (a : L)}

/-- The weight grading of `L ⊗_K M` attached to `σ ∈ G` and `ν : Γ → ℤ`: its degree-`n` piece is
`⊕_{a ∈ Γ, ν(a) = n} ⋃_m Ker(σ - a)^m`.

See more: Deligne, La conjecture de Weil II, (5.3.1), second and third paragraphs (p. 240).
Catalogue: rt-def-eigenvalue-grading-minimal-model-attached-automorphism. -/
noncomputable def weightGrading (σ : A.filtAut)
    (ν : eigenvalueGroup L σ →* Multiplicative ℤ) (n : ℤ) : Submodule L (L ⊗[K] M) :=
  ⨆ (a : eigenvalueGroup L σ) (_ : ν a = Multiplicative.ofAdd n),
    (baseChangeAut L σ).maxGenEigenspace ((a : Lˣ) : L)

end FilteredCommDGAlgebra
