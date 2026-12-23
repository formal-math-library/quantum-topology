/-
The skein module of the crossingless tangles with `k` ends.
-/
import Canon.BarNatan.Cobordism
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The skein module of crossingless tangles

The Jones polynomial of a tangle with `k` ends has its values in the skein module `S_k`: the
module over the Laurent polynomials in `q` with integer coefficients spanned by the crossingless
tangles with `k` ends, that is, by the smoothings with `k` boundary points, in which a closed
loop may be removed at the cost of a factor `q + q⁻¹`.

## Main definitions

* `BarNatan.SkeinModule k`: the skein module `S_k`, a module over `ℤ[T;T⁻¹]`, where `T 1` is
  the variable `q`.
* `BarNatan.SkeinModule.mk O`: the class in `S_k` of the smoothing `O`.
-/

open LaurentPolynomial

namespace BarNatan

variable {k : ℕ}

/-- The relations of the skein module among the formal combinations of smoothings with `k`
boundary points: two smoothings with the same arcs and equally many loops are equal, and a
smoothing with the same arcs as `O` and one loop more equals `q + q⁻¹` times `O`. -/
noncomputable def skeinRelations (k : ℕ) : Submodule ℤ[T;T⁻¹] (Smoothing k →₀ ℤ[T;T⁻¹]) :=
  Submodule.span ℤ[T;T⁻¹] {x | ∃ O O' : Smoothing k, O'.pair = O.pair ∧
    ((Fintype.card O'.Loop = Fintype.card O.Loop ∧
        x = Finsupp.single O' 1 - Finsupp.single O 1) ∨
      (Fintype.card O'.Loop = Fintype.card O.Loop + 1 ∧
        x = Finsupp.single O' 1 - Finsupp.single O (T 1 + T (-1))))}

/-- The skein module `S_k` for tangles with `k` ends: the formal linear combinations, with
coefficients in the ring `ℤ[q, q⁻¹]` of Laurent polynomials, of the crossingless tangles with
`k` ends, that is, of the smoothings with `k` boundary points, modulo the relation that a closed
loop is worth `q + q⁻¹`: a smoothing with a further loop equals `q + q⁻¹` times the smoothing
without that loop.  The variable `q` is `T 1`.

See more: standard textbooks
See more: bar-natan-tangles-cobordisms p.48
Convention: a smoothing is recorded by its arcs and the set of its loops, so two smoothings with the same arcs and equally many loops are records of one crossingless tangle and have the same class. -/
def SkeinModule (k : ℕ) : Type 1 :=
  (Smoothing k →₀ ℤ[T;T⁻¹]) ⧸ skeinRelations k

/-- The skein module is an abelian group, as a quotient of the formal combinations of
smoothings. -/
noncomputable instance SkeinModule.instAddCommGroup (k : ℕ) : AddCommGroup (SkeinModule k) :=
  inferInstanceAs (AddCommGroup ((Smoothing k →₀ ℤ[T;T⁻¹]) ⧸ skeinRelations k))

/-- The skein module is a module over the Laurent polynomials, as a quotient of the formal
combinations of smoothings. -/
noncomputable instance SkeinModule.instModule (k : ℕ) : Module ℤ[T;T⁻¹] (SkeinModule k) :=
  inferInstanceAs (Module ℤ[T;T⁻¹] ((Smoothing k →₀ ℤ[T;T⁻¹]) ⧸ skeinRelations k))

/-- The class in the skein module `S_k` of a crossingless tangle with `k` ends, given as a
smoothing `O` with `k` boundary points.

See more: standard textbooks
See more: bar-natan-tangles-cobordisms p.48 -/
noncomputable def SkeinModule.mk (O : Smoothing k) : SkeinModule k :=
  (skeinRelations k).mkQ (Finsupp.single O 1)

end BarNatan
