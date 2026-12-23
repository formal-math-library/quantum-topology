/-
Statement: the vanishing criterion for functionals on the Drinfeld lattice.
-/
import Canon.Export.QuantumGroup.DrinfeldLattice
import Canon.QuantumGroup.UhCartan
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Functionals on the Drinfeld lattice modulo `h`
-/

namespace Export

open QuantumGroup PowerSeries

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]

/-- A functional on `U_h(𝔤)` with values in `k`, linear over `k`, that vanishes on `h U'` for
Drinfeld's lattice `U'`, on every `z` with `h z = ab - ba` for `a`, `b` in `U'`, on some layer of
the defect filtration of `U'`, and on every `h ^ |κ|` times the Cartan monomial of exponent `κ`,
vanishes on `U'`.

Catalogue: qt-thm-w-export-eq-zero-of-bracket-eq-zero
Convention: `det A ≠ 0`, without which the criterion is false (affine types: an invariant form of nonzero loop degree); characteristic zero, as the formal quantum group needs; `q = e^{t h}` for any series `t`; the Cartan monomial is in the `d i • H i`, so it is a nonzero scalar times that in the `H i`. -/
theorem eq_zero_of_bracket_eq_zero_drinfeldLattice (C : CartanDatum I) (t : k⟦X⟧)
    (hA : C.cartan.det ≠ 0) (ψ : UhB k C t →+ k)
    (hψ : ∀ (c : k) (x : UhB k C t), ψ ((PowerSeries.C c : k⟦X⟧) • x) = c * ψ x)
    (hX : ∀ v ∈ drinfeldLattice k C t, ψ ((X : k⟦X⟧) • v) = 0)
    (hbracket : ∀ a ∈ drinfeldLattice k C t, ∀ b ∈ drinfeldLattice k C t, ∀ z : UhB k C t,
      (X : k⟦X⟧) • z = a * b - b * a → ψ z = 0)
    (hcont : ∃ N : ℕ, ∀ v ∈ defectLayer k C t N, ψ v = 0)
    (hcartan : ∀ κ : I →₀ ℕ,
      ψ ((X : k⟦X⟧) ^ (κ.sum fun _ n => n) • UhB.cartanMonomial k C t κ) = 0)
    {v : UhB k C t} (hv : v ∈ drinfeldLattice k C t) : ψ v = 0 :=
  sorry

end Export
