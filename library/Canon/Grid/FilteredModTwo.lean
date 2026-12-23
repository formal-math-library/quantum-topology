/-
Filtered chain complexes over a polynomial ring with coefficients in the field with two elements.
-/
import Canon.Grid.Filtered
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Filtered chain complexes over `F₂[U₁, …, Uₙ]`

The complexes of combinatorial link Floer homology with coefficients modulo two are modules over
a polynomial ring `F₂[U₁, …, Uₙ]` that carry a grading by the integers, a filtration indexed by
`ℚ^ℓ` with its coordinatewise order and a differential, and that are finitely generated over the
polynomial ring.

## Main definitions

* `Grid.IsFilteredComplexModTwo g grade level d`: the pieces `grade`, the levels `level` and the
  differential `d` make a finitely generated module over `F₂[U_i : i ∈ σ]` a filtered chain
  complex, the variable `U_i` having the degree `g i` for the filtration.

The laws themselves, for any ring of coefficients and without the condition of finite generation,
are `Grid.IsFilteredComplex`.
-/

universe v w w'

namespace Grid

/-- The data `(grade, level, d)` make the module `M` over the polynomial ring `F₂[U_i : i ∈ σ]`
a finitely generated filtered chain complex, for the grading of the polynomial ring by `ι → ℚ` in
which the variable `U_i` has the degree `g i`.

That is: `g i` has non-negative coordinates for every `i`; `M` is the direct sum of the subgroups
`grade e`, `e` an integer, and every variable carries `grade e` into `grade (e - 2)`; the
submodules `level s`, indexed by the families `s : ι → ℚ` with the coordinatewise order, increase
with `s`, are all of `M` for all sufficiently large `s`, and each of them is the sum of its
intersections with the subgroups `grade e`; the variable `U_i` carries `level s` into
`level (s - g i)`; the endomorphism `d` of the module `M` carries every level into itself, carries
`grade e` into `grade (e - 1)`, and `d ∘ d = 0`; and `M` is finitely generated as a module over
the polynomial ring.

See more: most-combinatorial-link-floer p.5
See more: most-combinatorial-link-floer p.5
Convention: the variables are indexed by any type `σ` and the coordinates of the filtration by any type `ι`, the source taking `σ = {1, …, n}` and `ι = {1, …, ℓ}`; every variable has homological degree `-2`; finite generation over the polynomial ring, which the source assumes of all its complexes, is part of the notion. -/
def IsFilteredComplexModTwo {σ : Type w} {ι : Type w'} {M : Type v} [AddCommGroup M]
    [Module (MvPolynomial σ (ZMod 2)) M] (g : σ → ι → ℚ) (grade : ℤ → AddSubgroup M)
    (level : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) M)
    (d : M →ₗ[MvPolynomial σ (ZMod 2)] M) : Prop :=
  IsFilteredComplex g grade level d ∧ Module.Finite (MvPolynomial σ (ZMod 2)) M

end Grid
