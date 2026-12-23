import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The filtration of the ring of fractions of an integral group ring

For a commutative group `H`, written multiplicatively, the integral group ring is Mathlib's
`MonoidAlgebra ℤ H` and its classical ring of fractions `Q(H)` (the localisation at all
non-zero-divisors) is Mathlib's `FractionRing (MonoidAlgebra ℤ H)`.

This file defines the increasing filtration `(ℤ[H])_0 ⊆ (ℤ[H])_1 ⊆ …` of `Q(H)` by
`ℤ[H]`-submodules in which torsions of 3-manifolds with small first Betti number live.

## Main definition

* `GroupRing.fractionFiltration H k`: the fractions which become integral after multiplication
  by any product of `k` elements of the form `h - 1`, `h ∈ H`.
-/

namespace GroupRing

variable (H : Type*) [CommGroup H]

/-- The `k`-th term `(ℤ[H])_k` of the filtration of the ring of fractions `Q(H)` of the integral
group ring of a commutative group `H`: the `ℤ[H]`-submodule of all `q ∈ Q(H)` such that, for
every choice of `h₁, …, h_k ∈ H`, the product `q * (h₁ - 1) * ⋯ * (h_k - 1)` lies in the image
of `ℤ[H]`.

See more: turaev-surgery-formula-torsions-sw p.24
See more: turaev-surgery-formula-torsions-sw p.25 -/
def fractionFiltration (k : ℕ) :
    Submodule (MonoidAlgebra ℤ H) (FractionRing (MonoidAlgebra ℤ H)) where
  carrier := {q | ∀ h : Fin k → H,
    q * ∏ i, algebraMap (MonoidAlgebra ℤ H) (FractionRing (MonoidAlgebra ℤ H))
      (MonoidAlgebra.of ℤ H (h i) - 1) ∈
        (algebraMap (MonoidAlgebra ℤ H) (FractionRing (MonoidAlgebra ℤ H))).range}
  add_mem' := by
    intro a b ha hb h
    rw [add_mul]
    exact add_mem (ha h) (hb h)
  zero_mem' := by
    intro h
    rw [zero_mul]
    exact zero_mem _
  smul_mem' := by
    intro c x hx h
    rw [Algebra.smul_def, mul_assoc]
    exact mul_mem ⟨c, rfl⟩ (hx h)

end GroupRing
