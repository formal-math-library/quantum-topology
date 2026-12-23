/-
Sequences in the cyclotomic fields of `2p`-th roots of unity that admit a cyclic expansion, with
one constant for all even `p`.
-/
import Canon.CyclicExpansion

/-!
# Sequences that admit a cyclic expansion

A sequence `t p ∈ K_p = ℚ[A]/(φ_{2p}(A))`, such as the normalised traces `tr_p(L)` of a banded
link in the theory of Witten, Reshetikhin and Turaev, admits a cyclic expansion when

`t p = P(A) + (1/p) ∑_{α < 2β} ∑_{n ∈ ℤ} A ^ (2βn + α) f_α(n/p) + O(1/p)`

for a Laurent polynomial `P ∈ ℤ[A, A⁻¹]`, an integer `β ≥ 0` and maps `f_α` that are continuous,
piecewise polynomial and compactly supported, where the remainder is bounded by one constant
over `p`, at every even `p`, in the norm of `K_p ⊗ ℝ` given by the least sum of the absolute
values of the coefficients.

## Main definition

* `CyclicExpansion.AdmitsCyclicExpansion t`: the sequence `t` admits a cyclic expansion.
-/

namespace CyclicExpansion

open Polynomial

/-- The sequence `t p ∈ K_p = ℚ[A]/(φ_{2p}(A))` admits a cyclic expansion: there are a Laurent
polynomial `P ∈ ℤ[A, A⁻¹]`, an integer `β ≥ 0`, maps `f_0, …, f_{2β - 1}` in `classC` and a
constant `K` such that, for every even `p`,

`‖t p - P(A) - (1/p) ∑_{α < 2β} ∑_{n ∈ ℤ} A ^ (2βn + α) f_α(n/p)‖_p ≤ K / p`

in `K_p ⊗ ℝ = ℝ[A]/(φ_{2p}(A))`, where `‖·‖_p` is the norm `coeffNorm`.

See more: marche-santharoubane-asymptotics p.2
See more: marche-santharoubane-asymptotics p.3
Convention: stated for any sequence `t p ∈ K_p`, the page's being the normalised traces `tr_p(L)` of a banded link in a surface times a circle; the bound is asked at the even `p`, the levels of the source, and the values of `t` at odd `p` are free; at `p = 0` the ring is zero and the bound reads `0 ≤ 0`. -/
def AdmitsCyclicExpansion (t : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)) : Prop :=
  ∃ (P : LaurentPolynomial ℤ) (β : ℕ) (f : Fin (2 * β) → ℝ → ℝ) (K : ℝ), (∀ α, f α ∈ classC) ∧
    ∀ p : ℕ, Even p →
      coeffNorm p (toReal p (t p) - LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P
        - cyclicSum p β f) ≤ K / p

end CyclicExpansion
