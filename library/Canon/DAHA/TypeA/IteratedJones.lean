/-
DAHA-Jones values of iterated torus knots in type A.
-/
import Canon.DAHA.TypeA.JonesPolynomial
import Canon.DAHA.TypeA.Macdonald
import Canon.DAHA.TypeA.PrincipalEvaluation

/-!
# DAHA-Jones polynomials of iterated torus knots

For a word `ĝ` in `τ₊`, `τ₋` a polynomial `f` goes to the polynomial `ĝ(f(X)) 1`.  Iterating this
from the last word of a list to the first at a Macdonald polynomial and evaluating at
`(1, t, …, t^(N-1))` gives `J^N` of the pairs `(m_i, n_i)` of the words and the partition.

## Main definitions

* `DAHA.TypeA.cableMap n r v g`: the map `f ↦ ĝ(f(X)) 1`.
* `DAHA.TypeA.IsCableWord p g`: the word `g` represents a `γ_{m,n}` for the pair `p = (m, n)`.
* `DAHA.TypeA.iteratedJonesValue n r v hP hgs`: the value `J^N`.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K]

/-- The map `f ↦ ĝ(f(X))⇓` on polynomials for the form of `GL_N`: the image of `f(X)` under the
automorphism of the word `ĝ`, applied to `1` in the polynomial representation. -/
def cableMap (n : ℕ) (r v : Kˣ) (g : FreeGroup (Fin 2)) (f : Laurent K n) : Laurent K n :=
  polynomialRep n (r ^ 2) v (tauWord n r v g (ofLaurent f)) 1

/-- The word `g` in `τ₊`, `τ₋` represents a `γ_{m,n}` for the pair `p = (m, n)` with `m > 0`: its
matrix carries `(1, 0)` to `(m, n)`, so has the first column `(m, n)`.  There is such a word exactly
when `m > 0` and `m`, `n` are coprime.

See more: morton-samuelson-homflypt-skein-algebra p.31
See more: morton-samuelson-homflypt-skein-algebra p.35
Convention: γ_{m,n} of p.31, for which any element of SL_2(ℤ) with that first column serves, is given by a word in the letters τ₊ = [[1, 1], [0, 1]] and τ₋ = [[1, 0], [1, 1]], which generate SL_2(ℤ); m > 0 as on p.35. -/
def IsCableWord (p : ℤ × ℤ) (g : FreeGroup (Fin 2)) : Prop :=
  0 < p.1 ∧ p = ((modularImage g).1 0 0, (modularImage g).1 1 0)

/-- The polynomial `J^N(m, n, λ) = ev^N(Γ_{m_1,n_1}(⋯ Γ_{m_l,n_l}(P_λ)))` of the pairs `ms` and
the partition `μ`, for `N = n + 1`, `q = r²` and `t = v²`: here `Γ_{m,n}(f) = ĝ(f(X)) 1` for a
word `ĝ` of the pair as in `IsCableWord`, and `ev^N`
is the value at `(1, t, …, t^(N-1))`.  It does not depend on the choice of the words.
Divided by `ev^N(P_λ)` it is Cherednik and Danilenko's value, `1` at the
unknot, up to a monomial.

See more: morton-samuelson-homflypt-skein-algebra p.36
See more: cherednik-jones-polynomials-torus p.10
Convention: P_λ, coprime pairs by hP, hgs; γ(f(X))·1 is ι_{m,n}(f)·1, γ by τ± with q^(1/2) = r, τ₊(Y_1) = q^(-1/2)X_1Y_1, MS fix it only up to monomials; no division: p.10's JD is one pair over ev(P), up to a monomial (point t^(-ρ)); any field, where P_λ exists. -/
def iteratedJonesValue (n : ℕ) (r v : Kˣ) {μ : YoungDiagram} {P : Laurent K n}
    (_hP : IsMacdonaldPolynomial (r ^ 2) v μ P) {ms : List (ℤ × ℤ)}
    {gs : List (FreeGroup (Fin 2))}
    (_hgs : List.Forall₂ IsCableWord ms gs) : K :=
  evalPow v (gs.foldr (cableMap n r v) P)

end DAHA.TypeA

end
