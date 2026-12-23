/-
Cyclic expansions of sequences in the cyclotomic fields of `2p`-th roots of unity.
-/
import Canon.Lemmas.CyclicExpansion.Root

/-!
# Cyclic expansions

For every `p` let `K_p = ℚ[A]/(φ_{2p}(A))` be the cyclotomic field of `2p`-th roots of unity,
presented as `AdjoinRoot (cyclotomic (2 * p) ℚ)` with generator `A = AdjoinRoot.root _`.  A
sequence `x p ∈ K_p`, of which only the terms with `p` even count, has a *cyclic expansion* when

`x p = P(A) + (1/p) ∑_{α < 2β} ∑_{n ∈ ℤ} f_α(n/p) A ^ (2βn + α) + O(1/p)`

for some Laurent polynomial `P ∈ ℤ[A, A⁻¹]`, some `β` and some continuous, compactly supported,
piecewise polynomial maps `f_α`; the remainder is measured in `K_p ⊗ ℝ = ℝ[A]/(φ_{2p}(A))` by the
least sum of the absolute values of the coefficients of a representation by a polynomial of
degree at most `p`.  This norm bounds every evaluation at a root of unity, and the polynomial `P`
is determined by the sequence.

## Main definitions

* `CyclicExpansion.classC`: the continuous, compactly supported, piecewise polynomial maps
  `ℝ → ℝ`.
* `CyclicExpansion.coeffNorm p y`: the norm of `y ∈ ℝ[A]/(φ_{2p}(A))`.
* `CyclicExpansion.HasCyclicExpansion x`: the sequence `x` has a cyclic expansion.
* `CyclicExpansion.polynomial x`: the polynomial of the cyclic expansion of `x`.
-/

namespace CyclicExpansion

open Polynomial

/-- The set of maps `ℝ → ℝ` that are continuous, have compact support and are piecewise
polynomial: away from a finite set `S` of break points the map is given by a polynomial on
every open interval.

See more: marche-santharoubane-asymptotics p.2
Convention: continuity is asked, as on the cited page; if it were not, maps with jumps such as the indicator of `[0, 1]` would belong to the class too, and a sequence could have further expansions, but none with another polynomial. -/
def classC : Set (ℝ → ℝ) :=
  {f | Continuous f ∧ HasCompactSupport f ∧
    ∃ S : Finset ℝ, ∀ a b : ℝ, (∀ s ∈ S, s ∉ Set.Ioo a b) →
      ∃ q : ℝ[X], ∀ t ∈ Set.Ioo a b, f t = q.eval t}

/-- The norm `‖y‖_p` of an element `y` of `K_p ⊗ ℝ = ℝ[A]/(φ_{2p}(A))`: the infimum, over all
real coefficients `c_0, …, c_p` with `y = ∑_{n = 0}^{p} c_n A ^ n`, of `∑_{n = 0}^{p} |c_n|`.

See more: marche-santharoubane-asymptotics p.3
See more: marche-santharoubane-asymptotics p.2
See more: marche-santharoubane-asymptotics p.3
Convention: the sum of the `|c_n|`, where the source prints their maximum: for the maximum the sums over `ℤ` of a cyclic expansion are all `O(1/p)` and the norm does not bound the evaluations at roots of unity. Every `y` has such coefficients, as `A ^ p = -1` for `p ≠ 0` and the ring is zero for `p = 0`, so the infimum is over a non-empty set of non-negative reals and no default value of `sInf` occurs. -/
noncomputable def coeffNorm (p : ℕ) (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) : ℝ :=
  sInf ((fun c : Fin (p + 1) → ℝ => ∑ n, |c n|) ''
    {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) = y})

/-- The extension of scalars `ℚ[A]/(φ_{2p}(A)) → ℝ[A]/(φ_{2p}(A))`, sending `A` to `A`. -/
noncomputable def toReal (p : ℕ) :
    AdjoinRoot (cyclotomic (2 * p) ℚ) →+* AdjoinRoot (cyclotomic (2 * p) ℝ) :=
  AdjoinRoot.map (algebraMap ℚ ℝ) _ _ (map_cyclotomic _ _).symm.dvd

/-- The generator `A` of `ℝ[A]/(φ_{2p}(A))` as a unit, with inverse `-A ^ (p - 1)`; it gives a
meaning to the integer powers of `A`. -/
noncomputable def rootUnit (p : ℕ) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ :=
  Units.mkOfMulEqOne (AdjoinRoot.root _) (-AdjoinRoot.root _ ^ (p - 1)) (root_mul_neg_root_pow p)

/-- The sums over `ℤ` of a cyclic expansion: the element
`(1/p) ∑_{α < 2β} ∑_{n ∈ ℤ} f_α(n/p) A ^ (2βn + α)` of `ℝ[A]/(φ_{2p}(A))`, for maps
`f_0, …, f_{2β - 1} : ℝ → ℝ`.  For maps with compact support the sums over `n` have finitely many
non-zero terms. -/
noncomputable def cyclicSum (p β : ℕ) (f : Fin (2 * β) → ℝ → ℝ) :
    AdjoinRoot (cyclotomic (2 * p) ℝ) :=
  (1 / (p : ℝ)) • ∑ α : Fin (2 * β), ∑ᶠ n : ℤ,
    f α (n / p) • ((rootUnit p ^ (2 * β * n + α) : (AdjoinRoot _)ˣ) : AdjoinRoot _)

/-- The sequence `x p ∈ ℚ[A]/(φ_{2p}(A))` has a cyclic expansion whose polynomial is `P`: there
are an integer `β ≥ 0`, maps `f_0, …, f_{2β - 1}` in `classC`, a constant `C` and a rank `p₀` such
that for every even `p ≥ p₀`

`‖x p - P(A) - (1/p) ∑_{α < 2β} ∑_{n ∈ ℤ} f_α(n/p) A ^ (2βn + α)‖_p ≤ C / p`

in `ℝ[A]/(φ_{2p}(A))`. -/
def HasCyclicExpansionWith (x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ))
    (P : LaurentPolynomial ℤ) : Prop :=
  ∃ (β : ℕ) (f : Fin (2 * β) → ℝ → ℝ) (C : ℝ) (p₀ : ℕ), (∀ α, f α ∈ classC) ∧
    ∀ p : ℕ, p₀ ≤ p → Even p →
      coeffNorm p (toReal p (x p) - LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P
        - cyclicSum p β f) ≤ C / p

/-- The sequence `x p ∈ K_p = ℚ[A]/(φ_{2p}(A))` has a cyclic expansion: there are a Laurent
polynomial `P ∈ ℤ[A, A⁻¹]`, an integer `β ≥ 0` and maps `f_0, …, f_{2β - 1}` in `classC` such that

`x p = P(A) + (1/p) ∑_{α < 2β} ∑_{n ∈ ℤ} f_α(n/p) A ^ (2βn + α) + O(1/p)`

in `K_p ⊗ ℝ = ℝ[A]/(φ_{2p}(A))`, where `O(1/p)` stands for an element of norm `coeffNorm` at most
`C / p`, for a constant `C` and all large even `p`.

See more: marche-santharoubane-asymptotics p.2; marche-santharoubane-asymptotics p.3; marche-santharoubane-asymptotics p.1
Convention: stated for any sequence `x p ∈ K_p`, the source's being the normalised traces `tr_p(L)` of a banded link; its sequences are indexed by the even integers `p = 2r ≥ 6`, so only the even `p` enter, the other values of the sequence are free, and a bound for the large even `p` amounts to one for all of them; the sums over `n` have finitely many non-zero terms, the `f_α` having compact support, so no default value occurs. -/
def HasCyclicExpansion (x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)) : Prop :=
  ∃ P : LaurentPolynomial ℤ, HasCyclicExpansionWith x P

/-- The polynomial `P ∈ ℤ[A, A⁻¹]` of the cyclic expansion of the sequence
`x p ∈ ℚ[A]/(φ_{2p}(A))`: the Laurent polynomial with

`x p = P(A) + (1/p) ∑_{α < 2β} ∑_{n ∈ ℤ} f_α(n/p) A ^ (2βn + α) + O(1/p)`

for some `β` and some `f_α` in `classC`.

See more: marche-santharoubane-asymptotics p.2; marche-santharoubane-asymptotics p.4
Convention: a sequence with a cyclic expansion has one such polynomial only, so nothing depends on the one that is taken; a sequence without cyclic expansion, for which the source defines no polynomial, gets the value `0`. -/
noncomputable def polynomial (x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)) :
    LaurentPolynomial ℤ :=
  open Classical in if h : HasCyclicExpansion x then h.choose else 0

end CyclicExpansion
