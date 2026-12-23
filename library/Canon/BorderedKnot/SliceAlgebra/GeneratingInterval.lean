/-
Close states, generating intervals and the data of pure elements.
-/
import Canon.BorderedKnot.SliceAlgebra.Quotient
import Mathlib.Data.Finset.Sort

/-!
# Generating intervals

Between two states that are close enough some monomials in the variables `U_j` belong to the ideal
of the relations of `B(m, k)`.  They are the multiples of the monomials of the generating intervals.
The other monomials, with a choice of exterior generators `C_j`, are the data of pure elements.

## Main definitions

* `ComparisonTheorems.SliceAlgebra.CloseEnough`: the states are close enough.
* `ComparisonTheorems.SliceAlgebra.IsGeneratingInterval`: generating intervals of two states.
* `ComparisonTheorems.SliceAlgebra.IsPure`: the data of pure elements.
-/

namespace ComparisonTheorems.SliceAlgebra

open BorderedKnot MvPolynomial

variable {m k : ℕ}

/-- Two states are close enough: for each `i` their `i`-th smallest elements differ by at most one.

See more: ozsvath-szabo-kauffman-states-bordered p.31 -/
def CloseEnough (x y : IdemState m k) : Prop :=
  ∀ i : Fin k, |(x.1.orderEmbOfFin x.card i : ℤ) - y.1.orderEmbOfFin y.card i| ≤ 1

/-- The interval `[i + 1, j]` is a generating interval for the states `x` and `y`, which are close
enough.

See more: ozsvath-szabo-kauffman-states-bordered p.31 -/
def IsGeneratingInterval (x y : IdemState m k) (i j : ℕ) : Prop :=
  CloseEnough x y ∧ i < j ∧ j ≤ m ∧ i ∉ x.1 ∩ y.1 ∧ j ∉ x.1 ∩ y.1 ∧
    (∀ t, i < t → t < j → t ∈ x.1 ∩ y.1) ∧ ∀ t, i + 1 ≤ t → t ≤ j → relativeWeight x y t = 0

/-- The monomial `U_{i+1} ⋯ U_j`. -/
noncomputable def intervalMonomial (m i j : ℕ) : VarRing m :=
  ∏ t ∈ Finset.univ.filter fun t : Finset.Icc 1 m => i + 1 ≤ t ∧ t ≤ j, X t

/-- `x`, `y`, `U^e` and `T` are the data of a pure element: the states are close enough, the
monomial of no generating interval divides `U^e`, and `T` is a subset of `S`.

See more: ozsvath-szabo-kauffman-states-bordered p.33
Convention: the elements of `S` outside `1, …, m` do not count. -/
def IsPure (S : Finset ℕ) (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ) (T : Finset ℕ) : Prop :=
  CloseEnough x y ∧
    (∀ i j, IsGeneratingInterval x y i j → ¬ intervalMonomial m i j ∣ monomial e 1) ∧
      T ⊆ S ∩ Finset.Icc 1 m

end ComparisonTheorems.SliceAlgebra
