/-
The bands of integer laminations as products of averages of diagrams.
-/
import Canon.MarkedSurface.Lamination
import Canon.MarkedSurface.LoopBand
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The bands of integer laminations

An integer lamination `μ` of a marked surface `Σ = (S, M)` consists of disjoint loops and arcs with
positive weights.  A loop of weight `k` has a `k`-th band, the average of the `k!` diagrams that
join `k` parallel copies of the loop, cut at a short interval, by the permutations of their ends.
The `k`-th band of an arc is the `k`-th power of its class.  The band `Band(μ)` of the lamination is
the product of these elements of `Sk(Σ) ⊗ ℚ`.

The element `MarkedSurface.band` of `Sk(Σ)` is given by Chebyshev polynomials in the classes of the
loops instead.

## Main definitions

* `FurtherNotions.IsLaminationBand M μ x`: the element `x` of `Sk(Σ) ⊗ ℚ` is the band of the integer
  lamination `μ`.
-/

open MarkedSurface
open scoped TensorProduct

namespace FurtherNotions

variable {S : Type*} [TopologicalSpace S]

/-- The element `x` of `Sk(Σ) ⊗ ℚ` is the **band** `Band(μ)` of the integer lamination `μ` of the
marked surface `Σ = (S, M)`: the product of the bands `b C` of its curves `C`, each of the order
that is the weight of the curve.  The band of a loop is an average of diagrams, see
`MarkedSurface.IsBand`, that of an arc is the power of its class.

See more: thurston-positive-basis-skein p.5 -/
def IsLaminationBand (M : Set S) (μ : Set S →₀ ℕ) (x : SkeinAlgebra M ⊗[ℤ] ℚ) : Prop :=
  IsIntegerLamination M μ ∧ ∃ b : Set S → SkeinAlgebra M ⊗[ℤ] ℚ,
    (∀ C ∈ μ.support, IsBand M C (μ C) (b C) ∨
      (C ∩ M).Nonempty ∧ b C = (SkeinAlgebra.mk M C ⊗ₜ[ℤ] (1 : ℚ)) ^ μ C) ∧
    x = ∏ C ∈ μ.support, b C

end FurtherNotions
