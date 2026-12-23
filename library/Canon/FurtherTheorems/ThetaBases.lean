import Canon.Cluster.DonaldsonThomas
import Canon.Cluster.TropicalARun
import Canon.GarsideBaxter.FrozenUpperAlgebras
import Mathlib.Data.Matrix.Block

/-!
# Global monomials on cluster varieties

Gross, Hacking, Keel and Kontsevich attach to a seed with frozen indices the cluster varieties `A`,
`X` and `A_prin`.  A regular function on one of them that is a character of the torus of some seed
is a global monomial.  Its exponents in that seed are the coordinates there of a tropical point of
the dual variety, its g-vector.

Seeds are given by their exchange matrix `ε` on all indices and the set `ex` of the exchangeable
ones, as in `GarsideBaxter.frozenXUpperAlgebra`; the entries at two frozen indices are free.

## Main definitions

* `FurtherTheorems.ThetaBases.IsClusterMonomial`: the cluster monomials on `A` with their g-vectors.
* `FurtherTheorems.ThetaBases.IsPrincipalClusterMonomial`: the global monomials on `A_prin`.
* `FurtherTheorems.ThetaBases.IsXGlobalMonomial`: the global monomials on `X`.
-/

noncomputable section

open Cluster MvPolynomial

namespace FurtherTheorems.ThetaBases

variable {J : Type*} [DecidableEq J]

/-- The coordinates, in the seed reached by the mutations `ks`, of the integral tropical point of
the dual variety `A^∨` that has the coordinates `q` in the seed with the matrix `ε`.  This `A^∨` is
the Poisson variety of the Langlands dual seed, which has the matrix `-εᵀ`.  Its tropical points are
those over the integers with the maximum as sum; `Cluster.tropicalXMutation` has the minimum, and
the two rules agree when `-εᵀ` is replaced by `εᵀ`. -/
def dualCoordinates (ε : Matrix J J ℤ) {ex : Finset J} (ks : List ex) (q : J → ℤ) : J → ℤ :=
  tropicalXRun ε.transpose (ks.map Subtype.val) q

variable [Fintype J] {k : Type*} [Field k]

/-- The rational function `f` in the variables `A i` of an initial seed, of the matrix `ε` and the
exchangeable indices `ex`, is a **cluster monomial** on the cluster variety `A`, in the seed reached
by the mutations `ks`, and `q` is its **g-vector**: the tropical point `q` of `A^∨` has in that seed
coordinates `a` that are non-negative at the exchangeable indices, and `f` is the monomial with the
exponents `a` in the variables of that seed.  These are its variables on `A_prin` for the value `1`
of all coefficients, `A` being that part of `A_prin`.  The point `q` is given by its coordinates in
the initial seed, which are those of `M°` in the basis `f i`.

See more: ghkk-canonical-bases-cluster p.49
See more: ghkk-canonical-bases-cluster p.56
See more: ghkk-canonical-bases-cluster p.55
Convention: frozen variables may have negative exponents; a relation, as it is a theorem that `f` determines `q`; any integer matrix is allowed, the source's being those of seeds with multipliers, which do not enter. -/
def IsClusterMonomial (ε : Matrix J J ℤ) {ex : Finset J} (ks : List ex) (q : J → ℤ)
    (f : FractionRing (MvPolynomial J k)) : Prop :=
  (∀ i ∈ ex, 0 ≤ dualCoordinates ε ks q i) ∧
    ∏ i, principalARun ε (ks.map Subtype.val)
      (Sum.elim (fun j => algebraMap (MvPolynomial J k) _ (X j)) 1) (Sum.inl i) ^
        dualCoordinates ε ks q i = f

/-- The rational function `f` in the coordinates `A i` and `t i`, the two summands, is a **global
monomial on `A_prin`** and `q` is its g-vector, a point of `M° ⊕ N`.  The variety `A_prin` is the
cluster variety `A` of the fixed data with principal coefficients, whose initial seed
`((e i, 0), (0, f i))` has the exchange matrix with the blocks `ε`, `1`, `-1` and `0` and the
exchangeable indices `ex`, in the first summand.  On varieties of this type the global monomials are
the cluster monomials.

See more: ghkk-canonical-bases-cluster p.113
See more: ghkk-canonical-bases-cluster p.4
See more: ghkk-canonical-bases-cluster p.70
Convention: global monomials are taken as cluster monomials, as Definition 0.1 and Lemma 7.8 say for varieties of type A; the coefficients `t i` are those of the initial seed and are frozen. -/
def IsPrincipalClusterMonomial (ε : Matrix J J ℤ) (ex : Finset J) (q : J ⊕ J → ℤ)
    (f : FractionRing (MvPolynomial (J ⊕ J) k)) : Prop :=
  ∃ ks : List (ex.map Function.Embedding.inl : Finset (J ⊕ J)),
    IsClusterMonomial (Matrix.fromBlocks ε 1 (-1) 0) ks q f

/-- The rational function `f` in the coordinates `X i` of an initial seed is a **global monomial on
the cluster variety `X`** and `q` is its g-vector: `f` is regular on `X`, and in some seed reached by
mutations it is the character whose exponents are the coordinates there of a tropical point `n` of
`X^∨`.  These points are identified with those of weight `0` of `A_prin^∨`, and `q` is the point
`(p*(n), n)` of `M° ⊕ N` for the coordinates of `n` in the initial seed.

See more: ghkk-canonical-bases-cluster p.4
See more: ghkk-canonical-bases-cluster p.56
See more: ghkk-canonical-bases-cluster p.71
Convention: `p*(n)` has the coordinate `∑ j, n j * ε j i` at `i`; `X^∨` is the variety `A` of the Langlands dual seed, and `n` is followed with the minimum as sum, for which `(p*(n), n)` is a tropical point of `A_prin^∨`; with the maximum it is that of `-n`, the map `ξ^T` of p. 70. -/
def IsXGlobalMonomial (ε : Matrix J J ℤ) (ex : Finset J) (q : J ⊕ J → ℤ)
    (f : FractionRing (MvPolynomial J k)) : Prop :=
  f ∈ GarsideBaxter.frozenXUpperAlgebra ε ex k ∧ ∃ (n : J → ℤ) (ks : List ex),
    q = Sum.elim (Matrix.vecMul n ε) n ∧
      ∏ i, xMutationRun ε (ks.map Subtype.val) (fun j => algebraMap (MvPolynomial J k) _ (X j)) i ^
        tropicalARun ε.transpose (ks.map Subtype.val) n i = f

end FurtherTheorems.ThetaBases

end
