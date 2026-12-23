import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Tensor product and graded Hom of graded modules

A graded module over a commutative ring `R` is taken here as a family `A : ℤ → Type*` of
`R`-modules, the piece `A k` sitting in degree `k`.  For the tensor product the degrees may lie in
any type with an addition, so that it applies to bigraded modules too.

## Main definitions

* `GradedModule.GradedTensor R A B`: the tensor product of the graded modules `A` and `B`; its
  piece of degree `n` is the direct sum of the `A i ⊗[R] B j` with `i + j = n`.
* `GradedModule.GradedHom R A B`: the graded Hom from `A` to `B`; its piece of degree `n` is the
  product over `i` of the modules of linear maps `A i →ₗ[R] B (i + n)`.

Both are again families of `R`-modules indexed by the degrees, so the constructions can be iterated.
-/

namespace GradedModule

open scoped TensorProduct DirectSum

section Tensor

variable (R : Type*) [CommRing R] {ι : Type*} [Add ι] (A B : ι → Type*)
  [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]

/-- The tensor product `A ⊗ B` of two graded modules `A`, `B` over a commutative ring `R`, each
a family of `R`-modules indexed by the degrees: the graded `R`-module whose piece of degree `n`
is `(A ⊗ B)_n = ⨁_{i + j = n} A_i ⊗_R B_j`, the direct sum over all pairs of degrees `(i, j)`
with `i + j = n`.  The degrees form a type with an addition: the integers for graded modules,
pairs for bigraded ones.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.445.
See more: May, Hopf algebra notes, Ch. 1, §1; Grinberg–Reiner, Hopf Algebras in Combinatorics,
arXiv:1409.8356
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.64.
See more: May, A Concise Course in Algebraic Topology, Ch. 12 §3; Grinberg–Reiner, Hopf Algebras in
Combinatorics, arXiv:1409.8356, Definition 1.3.15
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.65.
See more: Grinberg–Reiner, Hopf Algebras in Combinatorics, arXiv:1409.8356
Convention: degrees in any type with an addition; the usual graded modules are the case of the integers. -/
abbrev GradedTensor (n : ι) : Type _ :=
  ⨁ p : {p : ι × ι // p.1 + p.2 = n}, A p.1.1 ⊗[R] B p.1.2

end Tensor

variable (R : Type*) [CommRing R] (A B : ℤ → Type*) [∀ i, AddCommGroup (A i)]
  [∀ i, Module R (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]

/-- The graded Hom from `A` to `B`, two graded modules over a commutative ring `R`, each a
family of `R`-modules indexed by the integers: the graded `R`-module whose piece of degree `n` is
`Hom^n(A, B) = ∏_{i ∈ ℤ} Hom_R(A_i, B_{i + n})`, the product over all integers `i` of the
`R`-modules of `R`-linear maps `A_i → B_{i + n}`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.65.
See more: Stacks Project, Differential Graded Algebra, §12 and Example 25.5; May, Hopf algebra notes -/
abbrev GradedHom (n : ℤ) : Type _ :=
  ∀ i : ℤ, A i →ₗ[R] B (i + n)

end GradedModule
