/-
Filtrations of a differential module and the filtration that they induce on homology.
-/
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Filtered differential modules

A differential module is a module `M` with an endomorphism `d` such that `d ∘ d = 0`; its
homology is `ker d / im d`, written here with Mathlib's pieces as
`LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)`.
A chain complex is the special case in which `M` is the direct sum of the chain groups.

A filtration is a family `F : ℤ → Submodule R M`, read as decreasing: `F (i + 1) ≤ F i`.
This file defines

* `FilteredComplex.inducedFiltration`: the filtration that `F` induces on the homology;
* `FilteredComplex.HasGrading`: the grading that a filtration gives to an element.
-/

namespace FilteredComplex

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The filtration induced on the homology `ker d / im d` of an endomorphism `d` by a family
`F` of submodules: the `n`-th term consists of the homology classes that have a representative
cycle lying in `F n`.

See more: rasmussen-slice-genus p.6
Convention: stated for every endomorphism `d` and every family `F`; the homology is `ker d / (ker d ∩ im d)`, which is `ker d / im d` when `d ∘ d = 0`. -/
def inducedFiltration (d : M →ₗ[R] M) (F : ℤ → Submodule R M) (n : ℤ) :
    Submodule R (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :=
  ((F n).submoduleOf (LinearMap.ker d)).map ((LinearMap.range d).submoduleOf (LinearMap.ker d)).mkQ

/-- The grading attached to a decreasing filtration `F`: the element `x` has grading `i` when it
lies in `F i` and not in `F (i + 1)`. It is a relation: the zero element has no grading, and for
a filtration of finite length every nonzero element has exactly one.

See more: rasmussen-slice-genus p.6
Convention: filtrations decrease as the index grows, so `x` has grading `i` when `x ∈ F i` and `x ∉ F (i + 1)`. -/
def HasGrading (F : ℤ → Submodule R M) (x : M) (i : ℤ) : Prop :=
  x ∈ F i ∧ x ∉ F (i + 1)

end FilteredComplex
