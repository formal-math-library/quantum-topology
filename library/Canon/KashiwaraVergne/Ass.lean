import Mathlib.LinearAlgebra.FreeAlgebra
import Canon.RingTheory.GradedCompletion

/-!
# Formal series in noncommuting variables

`KV.Ass K X` is the completed free associative algebra on a set `X` of letters over a field
`K`: the algebra of formal series in the noncommuting variables `x ∈ X`. It is the graded
completion of Mathlib's free algebra along word length, so an element is a formal sum
`a₀ + a₁ + a₂ + ⋯` of noncommutative polynomials with `a_d` homogeneous of degree `d`.

## Main definitions

* `KV.Ass K X`: the algebra of noncommutative formal series.
* `KV.Ass.coeff w`: the coefficient of the word `w` in a series.
* `KV.Ass.gen x`: the variable `x`, as a series.
-/

namespace KV

/-- The completed free associative algebra on the letters `X` over the field `K`: the formal
sums `a₀ + a₁ + a₂ + ⋯` in which `a_d` is a noncommutative polynomial in the letters,
homogeneous of degree `d`. Sums are taken degree by degree and the product collects the terms
of equal degree; with these operations it is a `K`-algebra, the completion of the free algebra
for the grading by word length. For `n` letters, `KV.Ass K (Fin n)` is the algebra `Ass_n` of
the source, which takes `K` of characteristic zero.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.4 -/
noncomputable abbrev Ass (K : Type*) [Field K] (X : Type*) :
    Subalgebra K (PowerSeries (FreeAlgebra K X)) :=
  GradedCompletion (FreeAlgebra.gradedPart K X)

namespace Ass

variable {K : Type*} [Field K] {X : Type*}

/-- The coefficient of the word `w` in a noncommutative formal series: the coefficient with
which the product of the letters of `w`, taken in order, occurs in the term of degree
`w.length`. -/
noncomputable def coeff (w : List X) : Ass K X →ₗ[K] K :=
  ((FreeAlgebra.basisFreeMonoid K X).coord (FreeMonoid.ofList w)).comp
    (((PowerSeries.coeff w.length).restrictScalars K).comp (Ass K X).val.toLinearMap)

/-- The generator `x` of the algebra of noncommutative formal series: the series whose only
term is the one-letter word `x`, in degree one.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.4 -/
noncomputable def gen (x : X) : Ass K X :=
  ⟨PowerSeries.monomial 1 (FreeAlgebra.ι K x), fun d => by
    rw [PowerSeries.coeff_monomial]
    split_ifs with h
    · subst h
      simpa [FreeAlgebra.gradedPart] using Submodule.subset_span (Set.mem_range_self x)
    · exact Submodule.zero_mem _⟩

end Ass

end KV
