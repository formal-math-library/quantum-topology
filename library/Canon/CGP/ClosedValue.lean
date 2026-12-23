/-
The invariant `Z` of closed decorated manifolds of Blanchet, Costantino, Geer and
Patureau-Mirand.
-/
import Canon.CGP.ZInvariant

/-!
# The invariant `Z` of closed decorated manifolds

A closed decorated manifold `(M, T, ∅, ω, n)` is a decorated cobordism from the empty decorated
surface to itself: a closed oriented 3-manifold `M` with a ribbon graph `T`, a class `ω` and an
integer `n`, the weight.  Its underlying triple `(M, T, ω)` is admissible and has a renormalised
invariant `Z(M, T, ω)`, which does not see the weight; the invariant of the closed decorated
manifold is `δ ^ n · Z(M, T, ω)`.

## Main definitions

* `CGP.DecoratedCobordism.IsClosedValue X z`: the number `z` is a value of
  `Z(M, T, ∅, ω, n) = δ ^ n · Z(M, T, ω)` on the closed decorated manifold `X`.
-/

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

/-- The number `z` is a value of the invariant `Z(M, T, ∅, ω, n) = δ ^ n · Z(M, T, ω)` of the
**closed decorated manifold** `X` at level `r`: a decorated cobordism from the empty decorated
surface to itself, that is a closed oriented 3-manifold `M` with a ribbon graph `T`, a class `ω`
of `H¹(M ∖ T; ℂ / 2ℤ)` and the weight `n`.

Here `δ = λ Δ₊`, and `Z(M, T, ω) = η ^ b₀(M) · λ ^ b₁(M) · ∏ᵢ N(Mᵢ, T ∩ Mᵢ, ω|Mᵢ)` is the
renormalised invariant of the triple `(M, T, ω)`, the product being over the connected
components `Mᵢ` of `M`.  The triple has no weight: its invariant is the value of
`CGP.DecoratedCobordism.IsValue` on the manifold, graph and class of `X` with the weight `0`.

See more: bcgp-non-semisimple-tqft p.11
See more: bcgp-non-semisimple-tqft p.11
Convention: a relation, as `CGP.DecoratedCobordism.IsValue`, through which `Z(M, T, ω)` is taken, at the weight `0`; as there, no value when `r < 2` or `4 ∣ r`. -/
def DecoratedCobordism.IsClosedValue
    (X : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)) (z : ℂ) :
    Prop :=
  ∃ z₀ : ℂ,
    ({ X with weight := 0 } :
      DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)).IsValue z₀ ∧
    z = (lambda r * deltaPlus r) ^ X.weight * z₀

end CGP
