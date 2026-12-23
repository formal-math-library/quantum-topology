/-
Graded Lie algebras over a commutative ring, by an embedding into a graded associative algebra.
-/
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Graded Lie algebras in the sense of Moore

Let `R` be a commutative ring. A graded Lie algebra over `R` is a graded `R`-module `L` with a
bilinear bracket that some injective map of graded modules `j : L → A` into a graded associative
`R`-algebra carries to the graded commutator `[a, b] = ab - (-1)^{deg a · deg b} ba` of `A`. No
identity is imposed on the bracket: graded antisymmetry and the graded Jacobi identity are
inherited from `A`.

## Main definitions

* `GradedLie.IsGradedLieAlgebra ℒ bracket`: the bracket makes the `R`-module `L`, graded over `ℤ`
  by the submodules `ℒ i`, a graded Lie algebra over `R`.

A Lie algebra with no grading is the case of a module concentrated in degree `0`, where the sign
is `+1` and the graded commutator is `ab - ba`.
-/

universe u v

namespace GradedLie

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- A (graded) Lie algebra over the commutative ring `R`: the `R`-module `L`, graded over `ℤ` by
the submodules `ℒ i`, with the bilinear bracket `bracket`, such that the bracket preserves degrees
and there exist a graded associative `R`-algebra `A` and an injective, degree-preserving
`R`-linear map `j : L → A` with `j [x, y] = [j x, j y]`, the bracket of `A` being the graded
commutator, `[a, b] = ab - (-1)^{ik} ba` for `a` of degree `i` and `b` of degree `k`.

See more: May, Hopf algebra notes (Bialgebras and Hopf algebras, Chapters 1-4), Ch. 3, Definition 1.1
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.481.
See more: May, Hopf algebra notes (Bialgebras and Hopf algebras, Chapters 1-4), Ch. 3, Definition 1.1
Convention: gradings are over `ℤ`, given by submodules `ℒ i` of which `L` is the internal direct sum; the bracket `L ⊗ L → L` is an `R`-bilinear map `L → L → L`, of degree `0` when `⁅L_i, L_k⁆ ⊆ L_{i+k}`; `A` is taken in the universe of `R` and `L`. With no grading, `ℒ 0 = ⊤` and `ℒ i = ⊥` for `i ≠ 0`. -/
structure IsGradedLieAlgebra (ℒ : ℤ → Submodule R L) (bracket : L →ₗ[R] L →ₗ[R] L) : Prop where
  /-- `L` is a graded module: the internal direct sum of its homogeneous parts `ℒ i`. -/
  isInternal : DirectSum.IsInternal ℒ
  /-- The bracket is a map of graded modules `L ⊗ L → L`: `[L_i, L_k] ⊆ L_{i+k}`. -/
  bracket_mem : ∀ i k, ∀ x ∈ ℒ i, ∀ y ∈ ℒ k, bracket x y ∈ ℒ (i + k)
  /-- Some injective map of graded modules `j` from `L` into a graded associative algebra `A`
  carries the bracket to the graded commutator `ab - (-1)^{ik} ba`. -/
  embeds : ∃ (A : Type (max u v)) (_ : Ring A) (_ : Algebra R A) (𝒜 : ℤ → Submodule R A)
    (_ : GradedAlgebra 𝒜) (j : L →ₗ[R] A), Function.Injective j ∧ (∀ i, ∀ x ∈ ℒ i, j x ∈ 𝒜 i) ∧
    ∀ i k, ∀ x ∈ ℒ i, ∀ y ∈ ℒ k, j (bracket x y) = j x * j y - (-1 : ℤˣ) ^ (i * k) • (j y * j x)

end GradedLie
