/-
The polynomial of a banded link: the polynomial of a cyclic expansion of its normalised traces.
-/
import Canon.CyclicExpansion
import Canon.WRT.LinkTrace

/-!
# The polynomial of a banded link

The normalised traces `tr_p(L)` of a banded link `L` in a closed oriented 3-manifold, in the
theory of Witten, Reshetikhin and Turaev, form a sequence indexed by the even integers
`p = 2r ≥ 6`, with `tr_p(L)` in the cyclotomic field `K_p = ℚ[A]/(φ_{2p}(A))`.  When this
sequence has a cyclic expansion, the Laurent polynomial `P_L ∈ ℤ[A, A⁻¹]` of the expansion is the
polynomial of `L`; for a link in a ball it is the Kauffman bracket.  Outside a finite set of
limits on the circle the evaluations of the traces at primitive `2p`-th roots of unity tend to
those of `P_L`.

## Main definitions

* `CyclicExpansion.IsLinkPolynomial o TK c P`: the Laurent polynomial `P` is a polynomial of the
  banded link `TK` with the colours `c` in the oriented 3-manifold `(M, o)`.
-/

open scoped Manifold ContDiff

namespace CyclicExpansion

open Polynomial

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {k : ℕ} {K : Knot.Link (𝓡 3) M k}

/-- The polynomial `P_L` associated to the cyclic expansion of the normalised traces of a banded
link `L`: the Laurent polynomial `P ∈ ℤ[A, A⁻¹]` is this polynomial for the banded link in the
oriented 3-manifold `(M, o)` given by the tube `TK` of a link whose `j`-th component is coloured
by `c j`, when a sequence `tr p ∈ K_p = ℚ[A]/(φ_{2p}(A))` of values of the normalised trace of
level `p = 2r ≥ 6`, the variable of the Kauffman bracket being the generator `A` of `K_p`, has a
cyclic expansion with the polynomial `P`:

`tr p = P(A) + (1/p) ∑_{α < 2β} ∑_{n ∈ ℤ} f_α(n/p) A ^ (2βn + α) + O(1/p)`

for some `β` and some `f_α` in `classC`, the remainder being measured by `coeffNorm` (see
`CyclicExpansion.HasCyclicExpansionWith`).  Where the traces are unique there is at most one
such `P`, and the evaluations of the traces at primitive `2p`-th roots of unity tend to `P(u)`
when these roots tend to a `u` outside a finite set; for a knot coloured by `n` it is
`P_{γ,n}`.

See more: marche-santharoubane-asymptotics p.4
See more: marche-santharoubane-asymptotics p.2
See more: marche-santharoubane-asymptotics p.3
See more: marche-santharoubane-asymptotics p.5
Convention: `P_L` is a relation on traces of `WRT.IsColouredLinkTrace`; O(1/p) in sum norm, as entries p.7858 grants, not the maximum of p.3, for which every sum over ℤ is a remainder and evaluations are not controlled; any closed oriented 3-manifold (source: Σ × S¹); colour 1 trivial, 2 usual. -/
def IsLinkPolynomial (o : Manifold.Orientation (𝓡 3) M) (TK : Knot.Tube K) (c : Fin k → ℕ)
    (P : LaurentPolynomial ℤ) : Prop :=
  ∃ tr : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ),
    (∀ r : ℕ, 3 ≤ r → ∀ A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
      (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
      WRT.IsColouredLinkTrace A r o TK c (tr (2 * r))) ∧
    HasCyclicExpansionWith tr P

end CyclicExpansion
