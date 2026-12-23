import Canon.Hecke.Tower
import Mathlib.Algebra.Field.Defs

/-!
# Idempotent generators and Markov traces on the Hecke algebra tower

Over a field `k` and for a parameter `q`, the Hecke algebra with quadratic relation
`g ^ 2 = (q - 1) g + q` is `HeckeAlgebraB k (q - 1) q n`.  This file defines its idempotent
generators `e = (q - g) / (1 + q)` and Markov traces on the inductive limit of the tower.
-/

namespace HeckeAlgebraB

variable {k : Type*} [Field k]

/-- The idempotent generator `(q - g_i) / (1 + q)` of the Hecke algebra with parameter `q`, where
`g_i` is the generator `T i` of `HeckeAlgebraB k (q - 1) q n`.

Convention: `T i` is the generator `g` with `g ^ 2 = (q - 1) g + q`, numbered from 0 (the source's `q^((N+1)/(2N)) σ`); for `q = -1`, where the quotient has no meaning, the value is `0` because `0⁻¹ = 0`.

See more: andersen-ueno-rt-from-cft p.8 -/
def idem (q : k) {n : ℕ} (i : Fin (n - 1)) : HeckeAlgebraB k (q - 1) q n :=
  (1 + q)⁻¹ • (q • (1 : HeckeAlgebraB k (q - 1) q n) - T (q - 1) q i)

/-- A linear functional `Tr` on the inductive limit of the tower of Hecke algebras with
parameter `q` is a Markov trace when `Tr 1 = 1`, `Tr (x * y) = Tr (y * x)` for all `x` and `y`,
and there is an `η` such that `Tr (x * e) = η * Tr x` whenever `x` comes from the algebra on
`n + 1` strands and `e` is the idempotent of the last generator of the algebra on `n + 2` strands.

Convention: `x` ranges over the source's `H_{n+1}` and the idempotent is its `e_{n+1}`, for every `n ≥ 0`; the tower starts at zero strands, where the algebra is the ground field, as on one strand.

See more: andersen-ueno-rt-from-cft p.15 -/
def IsMarkovTrace (q : k) (Tr : Limit k (q - 1) q →ₗ[k] k) : Prop :=
  Tr 1 = 1 ∧ (∀ x y : Limit k (q - 1) q, Tr (x * y) = Tr (y * x)) ∧
    ∃ η : k, ∀ (n : ℕ) (x : HeckeAlgebraB k (q - 1) q (n + 1)),
      Tr (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (idem q (Fin.last n))) =
        η * Tr (toLimit (q - 1) q (n + 1) x)

end HeckeAlgebraB
