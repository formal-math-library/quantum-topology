import Mathlib.Data.Nat.Factorial.Basic
import Canon.KashiwaraVergne.FreeLie

/-!
# Tangential derivations of the free Lie algebra, their divergence and the cocycle `j`

A tangential derivation of the free Lie algebra on `x_1, …, x_n` is a derivation `u` with
`u(x_k) = [x_k, a_k]` for Lie series `a_1, …, a_n`. It determines the tuple `(a_1, …, a_n)`
once each `a_k` is required to have no term `x_k`.

## Main definitions

* `KV.tder K n`: the space of these tuples; the derivation of a tuple `a` is `KV.tupleDer a`.
* `KV.div`: the divergence `∑ k, tr (x_k (∂_k a_k))` of a tuple.
* `KV.jac`: the value `j(exp u) = ((e^u - 1) / u) · div u` of the group cocycle `j` on the
  exponential of the tangential derivation `u` with tuple `a`.
-/

namespace KV

attribute [local instance] LieRing.ofAssociativeRing in
/-- The space `tder_n` of tangential derivations of the completed free Lie algebra on
`x_1, …, x_n`, each derivation `u` being given by the tuple `(a_1, …, a_n)` of Lie series with
`u(x_k) = [x_k, a_k]` in which the coefficient of the letter `x_k` in `a_k` vanishes: the
subspace of the tuples of series `a` such that every `a k` is a Lie series and the coefficient
of the one-letter word `x_k` in `a k` is zero.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.8
Convention: a tangential derivation is identified with its tuple normalised by the vanishing of the coefficient of `x_k` in `a_k`, as in the source's Remark 3.1; the derivation is `KV.tupleDer a`. -/
noncomputable def tder (K : Type*) [Field K] (n : ℕ) : Submodule K (Fin n → Ass K (Fin n)) :=
  ⨅ k, ((lie K (Fin n)).toSubmodule ⊓ LinearMap.ker (Ass.coeff [k])).comap (LinearMap.proj k)

variable {K : Type*} [Field K]

/-- The divergence of a tuple `a = (a_1, …, a_n)` of noncommutative formal series:
`div a = ∑ k, tr (x_k (∂_k a_k))` in the space `tr_n`. On the tuples in `KV.tder K n` this is
the divergence of the corresponding tangential derivation.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.13
Convention: the formula is applied to every tuple of series; the source applies it to the tuples of Lie series in which `a_k` has no term `x_k`, the elements of `KV.tder K n`. -/
noncomputable def div {n : ℕ} : (Fin n → Ass K (Fin n)) →ₗ[K] tr K (Fin n) :=
  ∑ k, tr.mk ∘ₗ LinearMap.mul K (Ass K (Fin n)) (Ass.gen k) ∘ₗ Ass.partialDeriv k ∘ₗ
    LinearMap.proj k

/-- The value `j(exp u)` of the group cocycle `j` on the exponential of the tangential
derivation `u = KV.tupleDer a` with tuple `a`, given by the formula
`j(exp u) = ((e^u - 1) / u) · div u = ∑ m, u^m · div u / (m + 1)!`: the class in `tr_n` of the
series `∑ m, u^m (∑ k, x_k (∂_k a_k)) / (m + 1)!`, where `u^m` is the `m`-fold application of
`u` to series. The sum makes sense because `u` raises degrees.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.17
Convention: in the source (p.16) the group `TAut_n` is the set `tder_n` with the Campbell–Hausdorff product, `exp` identifying the two; so `j` is given as the function of the tuple `a` of `u`, with value `j(exp u)` by the source's closed formula, used for every tuple of series; `K` has characteristic zero. -/
noncomputable def jac [CharZero K] {n : ℕ} (a : Fin n → Ass K (Fin n)) : tr K (Fin n) :=
  tr.mk (Ass.sum fun m => ((m + 1).factorial : K)⁻¹ •
    (tupleDer a ^ m) (∑ k, Ass.gen k * Ass.partialDeriv k (a k)))

end KV
