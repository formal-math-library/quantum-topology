/-
Finite length filtrations of a chain complex and the grading they give to its elements.
-/
import Canon.Homology.Filtration
import Canon.Lemmas.Filtration.Subcomplexes
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The grading associated to a finite length filtration

A finite length filtration of a complex `K` of modules is a chain of subcomplexes

`0 = C n ⊆ C (n - 1) ⊆ ⋯ ⊆ C (m + 1) ⊆ C m = K`

indexed by the integers from `m` to `n`.  A subcomplex is given by a submodule of each of the
modules `K.X i`, these submodules being carried into one another by the differentials.  An
element of `K` is an element of the direct sum `⨁ i, K.X i`; it lies in a subcomplex when each
of its components does.  Every nonzero element `x` then has a grading: the index `k` with
`x ∈ C k` and `x ∉ C (k + 1)`.

The complexes are Mathlib's `HomologicalComplex`es of modules, of any shape: chain complexes,
cochain complexes, and modules with an endomorphism of square zero, which are the complexes of
the shape `ComplexShape.refl Unit`.

## Main definitions

* `FilteredComplex.FiniteLengthFiltration K`: the finite length filtrations of the complex `K`.
* `FilteredComplex.FiniteLengthFiltration.totalTerm`: the elements of `K` in a term of it.
* `FilteredComplex.FiniteLengthFiltration.HasGrading`: the grading that such a filtration gives
  to an element, as a relation between elements and integers.
-/

namespace FilteredComplex

open DirectSum

universe u v w

variable {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}

/-- A finite length filtration of the complex `K` of modules: two integers `lower ≤ upper`, the
`m ≤ n` of `0 = C n ⊆ C (n - 1) ⊆ ⋯ ⊆ C m = K`, and a decreasing family `term` of subcomplexes
of `K`, which is all of `K` at `lower` and zero at `upper`.  The subcomplex of index `k` is given
by its submodule `term k i` of each module `K.X i`; that it is a subcomplex says that every
differential `K.d i j` carries `term k i` into `term k j`.  The family is indexed by all
integers: being decreasing, it is all of `K` below `lower` and zero above `upper`.

See more: rasmussen-slice-genus p.6
Convention: complexes of modules of any shape, in particular chain and cochain complexes; the terms are indexed by all integers, those outside the range from `lower` to `upper` being forced by the inclusions. -/
structure FiniteLengthFiltration (K : HomologicalComplex (ModuleCat.{v} R) c) where
  /-- The index `m` of the first term, the whole complex. -/
  lower : ℤ
  /-- The index `n` of the last term, zero. -/
  upper : ℤ
  /-- The indices run from `m` up to `n`: `m ≤ n`. -/
  lower_le_upper : lower ≤ upper
  /-- The submodule of `K.X i` that the term `C k` of the filtration has in degree `i`. -/
  term : ℤ → ∀ i, Submodule R (K.X i)
  /-- The terms decrease as the index grows. -/
  antitone : Antitone term
  /-- Every term is a subcomplex: the differentials carry it into itself. -/
  map_le : ∀ k i j, (term k i).map (K.d i j).hom ≤ term k j
  /-- The first term is the whole complex. -/
  term_lower : term lower = ⊤
  /-- The last term is zero. -/
  term_upper : term upper = ⊥

/-- The elements of the complex that lie in the term `C k`: those elements of the direct sum of
the modules `K.X i` whose component in each degree `i` lies in `term k i`. -/
def FiniteLengthFiltration.totalTerm {K : HomologicalComplex (ModuleCat.{v} R) c}
    (C : FiniteLengthFiltration K) (k : ℤ) : Submodule R (⨁ i, K.X i) :=
  componentwise (C.term k)

/-- The grading that a finite length filtration `0 = C n ⊆ ⋯ ⊆ C m = K` of a complex gives to
its elements, the elements of the direct sum of its modules: `x` has grading `k` when `x` lies
in `C k` and not in `C (k + 1)`, that is, when all components of `x` lie in `C k` and not all of
them in `C (k + 1)`.  A nonzero element has exactly one grading, the greatest `k` with
`x ∈ C k`, and it satisfies `m ≤ k < n`; the zero element has none.

See more: rasmussen-slice-genus p.6
Convention: a relation between elements and integers, stated for every integer `k`; the filtration decreases as the index grows; an element of the complex is an element of the direct sum of its modules. -/
def FiniteLengthFiltration.HasGrading {K : HomologicalComplex (ModuleCat.{v} R) c}
    (C : FiniteLengthFiltration K) (x : ⨁ i, K.X i) (k : ℤ) : Prop :=
  FilteredComplex.HasGrading C.totalTerm x k

end FilteredComplex
