/-
Multiplicity-free R-symbols: the hexagon equation, in the conventions of
`Canon.Lemmas.FSymbol.Basic`.

Conventions.  For basis vectors `v s t u : u ⟶ s ⊗ t` the braiding `c : s ⊗ t ⟶ t ⊗ s` acts by

  c ∘ v s t u = R s t u • v t s u ,

so `R s t u` is the scalar `R^{st}_u`; it is extended by zero to all labels.  The first hexagon
identity of a braiding is the equation `HexagonForward F R`; the second hexagon identity is the
same equation for the R-symbols of the inverse braiding, `HexagonForward F R'` with
`IsInverseBraiding N R R'`.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

namespace FSymbol

variable {S : Type*} {k : Type*}

/-- The first hexagon equation (extended by zero):
`∑_y F^{stu}_v(x,y) R^{sy}_v F^{tus}_v(y,z) = R^{st}_x F^{tsu}_v(x,z) R^{su}_z`.
It compares the two ways of moving `s` to the right of `t ⊗ u`. -/
def HexagonForward [Fintype S] [CommSemiring k] (F : S → S → S → S → S → S → k)
    (R : S → S → S → k) : Prop :=
  ∀ s t u v x z,
    ∑ y, F s t u v x y * R s y v * F t u s v y z = R s t x * F t s u v x z * R s u z

/-- `R'` is the pointwise inverse of `R` on the admissible triples, and both vanish elsewhere:
the R-symbols of the inverse braiding. -/
def IsInverseBraiding [MulZeroOneClass k] (N : S → S → S → Prop) [∀ s t u, Decidable (N s t u)]
    (R R' : S → S → S → k) : Prop :=
  ∀ s t u, R s t u * R' t s u = if N s t u then 1 else 0

/-- For symmetric fusion rules over a commutative ring, inverse R-symbols are inverse to each
other on both sides. -/
theorem IsInverseBraiding.symm [CommMonoidWithZero k] {N : S → S → S → Prop}
    [∀ s t u, Decidable (N s t u)] {R R' : S → S → S → k} (h : IsInverseBraiding N R R')
    (hN : ∀ s t u, N s t u → N t s u) : IsInverseBraiding N R' R := by
  intro s t u
  rw [mul_comm, h t s u]
  exact if_congr ⟨hN t s u, hN s t u⟩ rfl rfl

end FSymbol
