import Canon.RingTheory.EuclideanDomain.Gcd
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Content

noncomputable section

open Polynomial

universe u

namespace Polynomial

variable {F : Type*} [Field F]

/-- **Reducible polynomial.** `f ∈ F[X]` is reducible if it is non-constant (`deg f > 0`) and
not irreducible; equivalently `f = g h` with `deg g, deg h < deg f`. Constants, including `0`
and the units, are neither irreducible nor reducible.
See more: shoup-computational-intro, §16.3, unnumbered (p. 430, prose).
Catalogue: nt-def-irreducible-polynomial. -/
def IsReducible (f : F[X]) : Prop :=
  0 < f.degree ∧ ¬ Irreducible f

/-- **Greatest common divisor of polynomials.** `d` is a greatest common divisor of `g` and
`h` in `F[X]`: `d` is monic or zero, `d ∣ g`, `d ∣ h`, and every common divisor of `g` and `h`
divides `d`. It exists and is unique, and equals `gcd g h`; for `g = h = 0` it is `0`.
See more: shoup-computational-intro, §16.3, unnumbered (p. 431, prose).
Catalogue: nt-def-greatest-common-divisor-of-polynomials. -/
def IsMonicGcd (d g h : F[X]) : Prop :=
  (d.Monic ∨ d = 0) ∧ IsGreatestCommonDivisor d g h

variable [DecidableEq F]

/-- **Euclid's algorithm for polynomials.** On input `g, h ∈ F[X]`: `r ← g`, `r' ← h`; while
`r' ≠ 0`, `(r, r') ← (r', r mod r')`; output `d := r / lc(r)`. The loop is Mathlib's
`EuclideanDomain.gcd h g` (which recurses on its first argument); the output is `gcd(g, h)`,
monic or zero, and `0` on `(0, 0)`.
See more: shoup-computational-intro, §17.3, unnumbered (p. 470, algorithm box).
Catalogue: nt-con-euclidean-algorithm-polynomial-version. -/
def euclidGcd (g h : F[X]) : F[X] :=
  C (EuclideanDomain.gcd h g).leadingCoeff⁻¹ * EuclideanDomain.gcd h g

/-- **The extended Euclidean algorithm for polynomials.** On input `g, h ∈ F[X]`:
`(r, s, t, r', s', t') ← (g, 1, 0, h, 0, 1)`; while `r' ≠ 0`, write `r = r' q + r''` with
`deg r'' < deg r'` and set `(r, s, t, r', s', t') ← (r', s', t', r'', s − s' q, t − t' q)`; then
with `c = lc(r)` output `(d, s, t) = (r/c, s/c, t/c)`, so that `g s + h t = d = gcd(g, h)`. The
loop is Mathlib's `EuclideanDomain.xgcdAux h 1 0 g 0 1`, whose triples `(r, a, b)` satisfy
`r = h a + g b`: Shoup's `s` is its `b` and Shoup's `t` its `a`.
See more: shoup-computational-intro, §17.3, unnumbered (p. 472, algorithm box).
Catalogue: nt-con-extended-euclidean-algorithm-polynomial-version. -/
def extendedEuclid (g h : F[X]) : F[X] × F[X] × F[X] :=
  let out := EuclideanDomain.xgcdAux h 1 0 g 0 1
  let c := C out.1.leadingCoeff⁻¹
  (c * out.1, c * out.2.2, c * out.2.1)

end Polynomial

namespace MvPolynomial

/-- **Absolutely irreducible polynomial.** A polynomial `f` over a field `k` (in any family of
variables; Milne's `F(X, Y, Z)`) is absolutely irreducible when it remains irreducible over
every extension field `K` of `k`: its image under `algebraMap k K` is irreducible for every
`K`. Taking `K = k` gives irreducibility over `k`. For a plane curve this says the curve is
geometrically irreducible.
Original citation: Milne, Abelian Varieties, Chapter IV.
See more: Wikipedia, Absolute irreducibility, second paragraph; Clark, Algebraic Curves: An Algebraic
Approach.
Catalogue: nt-def-absolutely-irreducible-polynomial. -/
def IsAbsolutelyIrreducible {σ : Type*} {k : Type u} [Field k] (f : MvPolynomial σ k) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K], Irreducible (map (algebraMap k K) f)

end MvPolynomial
