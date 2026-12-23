/-
The graded space of homomorphisms of all degrees between two graded modules.
-/
import Canon.GradedModule.Shift
import Canon.Lemmas.GradedModule.Linear
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.GradedObject

/-!
# The graded space of homomorphisms of graded modules

For graded modules `M` and `N` over a graded algebra over a commutative ring `k`, the space
`HOM(M, N)` is the direct sum of the `k`-modules of degree-preserving linear maps from `M` to
the shifts of `N`. It is graded by the integers, and its part of degree `t` consists of the
linear maps from `M` to `N` that raise the degree by `t`.

## Main definitions

* `GradedModuleCatB.gradedHom M N`: the graded space `HOM(M, N)`.
-/

universe u v

open CategoryTheory

namespace GradedModuleCatB

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- The graded space `HOM(M, N)` of homomorphisms of all degrees between two graded modules `M`
and `N` over a graded algebra over a commutative ring `k`: the `ℤ`-graded `k`-module whose part of
degree `t` is the `k`-module `Hom(M, N{-t})` of degree-preserving linear maps from `M` to the
module `N` with its grading lowered by `t`, a scalar `r` of `k` multiplying a map `f` to the
map `x ↦ r • f x`. The elements of the part of degree `t` are the linear maps from `M` to `N`
that raise the degree by `t`, and `HOM(M, N)` is the direct sum of its parts.

See more: khovanov-lauda-i p.25
See more: khovanov-lauda-i p.25
Convention: a graded module over `k` is given by its parts, one `k`-module for each degree, and stands for their direct sum; the summand `Hom(M, N{a})` of the source is the part of degree `-a`; the modules need not be finitely generated and `k` need not be a field, which is wider than the source. -/
def gradedHom (M N : GradedModuleCatB 𝒜) : GradedObject ℤ (ModuleCat.{u} k) :=
  fun t => ModuleCat.of k (M ⟶ N⟦-t⟧)

end GradedModuleCatB
