import Canon.KashiwaraVergne.Tder

/-!
# The divergence and the map `j` on tangential derivations

The divergence of Alekseev and Torossian is a map from the tangential derivations of the free
Lie algebra on `x_1, …, x_n` to the space of cyclic words; it is a cocycle of Lie algebras, and
the map `j` on the group of tangential automorphisms is the cocycle of groups that integrates
it. The two maps are usually introduced together.

## Main definitions

* `KV.divJac K n`: the pair of the divergence `div : tder_n → tr_n` and of the map
  `D ↦ j(e^D)` from `tder_n` to `tr_n`.
-/

namespace KV

/-- The divergence `div` and the map `j`, for the tangential derivations of the completed free
Lie algebra on `x_1, …, x_n` over a field `K` of characteristic zero, as a pair of maps from
the space `tder_n` to the space `tr_n` of cyclic words.

* The first member is the divergence, a linear map: for the tangential derivation `D` with
  normalised tuple `(a_1, …, a_n)`, so that `D x_k = [x_k, a_k]` and `a_k` has no term `x_k`,
  it is `div D = ∑ k, tr (x_k (∂_k a_k))`, which equals `∑ k, tr ((∂_k a_k) x_k)`. Here
  `∂_k a` collects the words of `a` that end with the letter `x_k`, with that letter removed.
* The second member sends `D` to the value `j(e^D)` of the map `j` at the tangential
  automorphism `e^D`, where `j(e^D) = ((e^D - 1) / D) (div D) = ∑ m, D^m (div D) / (m + 1)!`
  and `D` acts on `tr_n` through its action on series as a derivation.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.13
See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.17
Convention: a tangential derivation is given by its normalised tuple, an element of `KV.tder K n`, and the map `j` on the group `TAut_n = exp(tder_n)` is given as the function `D ↦ j(e^D)` on `tder_n`; `n = 0` is allowed. -/
noncomputable def divJac (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (tder K n →ₗ[K] tr K (Fin n)) × (tder K n → tr K (Fin n)) :=
  (div.domRestrict (tder K n), fun u => jac (u : Fin n → Ass K (Fin n)))

end KV
