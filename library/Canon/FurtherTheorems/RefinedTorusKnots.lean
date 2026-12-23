/-
Elements of torus knots in the double affine Hecke algebra of type A.
-/
import Canon.DAHA.TypeA.EvaluationPairing

/-!
# Torus knots in the double affine Hecke algebra

The automorphisms of the double affine Hecke algebra that come from `SL(2, ℤ)` carry a symmetric
polynomial in `Y_1, …, Y_N` to an element for every torus knot.  Applied to `1` and evaluated, it
gives Cherednik's invariant of the knot.

## Main definitions

* `FurtherTheorems.RefinedTorusKnots.IsTorusKnotElement`: the elements `P_(m,l)`.
* `FurtherTheorems.RefinedTorusKnots.IsDAHASuperpolynomial`: their values at generic `q` and `t`.
-/

noncomputable section

open DAHA.TypeA

namespace FurtherTheorems.RefinedTorusKnots

/-- The element `H` of the spherical algebra at `q = r²`, `t = v²` is the element `P_(m,l)` of the
torus knot `T(m, l)` that the symmetric polynomial `f` gives: it is `γ(e f(Y_1, …, Y_N) e)`, where
`e` is the unit of the spherical algebra and `γ` the automorphism of a word in `τ₊`, `τ₋` whose
matrix has the second column `(m, l)`.  Macdonald polynomials give the elements of coloured knots,
power sums those of the multiples of `(m, l)`.

The `Y_j` have the factor `t^((N-1)/2)`, so that they take `1` to `t^(N-j)`, and the source's `τ₊`
and `τ₋` are given by formulas in these `Y_j`.  So the map `θ` that multiplies Cherednik's `Y_j` by
the factor comes after his `γ`.  With an integer `c` the factor is `t^(c/2)`.

See more: gorsky-negut-refined-knot-invariants p.7
See more: gorsky-negut-refined-knot-invariants p.8
See more: cherednik-jones-polynomials-torus p.8
Convention: `H` is given by a relation, as its independence of the word is a claim of the source. Corrected, as we read it, since sources differ: up to their factor, `Y_j`, `τ₊`, `τ₋` are Cherednik's, whom the source follows; the printed form, as we formalise it, gives the operator of `T(m, -l)`, up to powers of `q`, which looks like a misprint (`printed_one_variable`). -/
def IsTorusKnotElement {K : Type*} [Field K] {n : ℕ} (r v : Kˣ) (f : Laurent K n) (m l : ℤ)
    (H : Algebra n (r ^ 2) v) (c : ℤ := n) : Prop :=
  f ∈ symmetricLaurent K n ∧
    ∃ (g : FreeGroup (Fin 2)) (F : Laurent K n →ₐ[K] Algebra n (r ^ 2) v)
      (e : Algebra n (r ^ 2) v) (θ : Algebra n (r ^ 2) v →ₐ[K] Algebra n (r ^ 2) v),
      ((modularImage g).1 0 1 = m ∧ (modularImage g).1 1 1 = l) ∧
        (∀ j : Fin (n + 1), F (mon (eps j)) = (y j).val) ∧
        (e ∈ sphericalAlgebra n r v ∧ ∀ z ∈ sphericalAlgebra n r v, e * z = z ∧ z * e = z) ∧
        (∀ j, θ (tUnit j).val = (tUnit j).val ∧ θ (x j).val = (x j).val ∧
          θ (y j).val = (v ^ c).val • (y j).val) ∧
        H = θ (tauWord n r v g (e * F f * e))

/-- The rational function `x` in `q^(1/2)` and `t^(1/2)` is the DAHA-superpolynomial
`ε_N(P_(m,l) · 1)` of the torus knot `T(m, l)` in the colour `μ`, for `N = n + 1`.  Here `P_(m,l)`
is the element that the Macdonald polynomial of `μ` gives at generic `q` and `t`, and `ε_N` is the
value at the point `(t^(N-1), …, t, 1)`.

With an integer `c` the `Y_j` have the factor `t^(c/2)` in place of `t^((N-1)/2)`, and the point is
`t^(c/2) t^ρ`, where `ρ_j = (N + 1) / 2 - j`: for `c = 0` both are Cherednik's.

See more: gorsky-negut-refined-knot-invariants p.8
See more: gorsky-negut-refined-knot-invariants p.6
See more: cherednik-jones-polynomials-torus p.8
Convention: by default, `c = N - 1`, the normalisation is the source's. Cherednik's value, at the centred point, is `t^(-(N-1)(m+l)|μ|/2)` times it. Up to their factor the `Y_j` in `P_(m,l)` are Cherednik's, as in `IsTorusKnotElement`. -/
def IsDAHASuperpolynomial (n : ℕ) (μ : YoungDiagram) (m l : ℤ)
    (x : FractionRing (MvPolynomial (Fin 2) ℚ)) (c : ℤ := n) : Prop :=
  ∃ (R V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ)
    (G : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) n) (H : Algebra n (R ^ 2) V)
    (ε : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) n →ₐ[FractionRing (MvPolynomial (Fin 2) ℚ)]
      FractionRing (MvPolynomial (Fin 2) ℚ)),
    R.val = algebraMap (MvPolynomial (Fin 2) ℚ) _ (.X 0) ∧
      V.val = algebraMap (MvPolynomial (Fin 2) ℚ) _ (.X 1) ∧
      IsMacdonaldPolynomial (R ^ 2) V μ G ∧ IsTorusKnotElement R V G m l H c ∧
      (∀ j : Fin (n + 1), ε (mon (eps j)) = (V ^ (c + n - 2 * (j : ℤ))).val) ∧
      x = ε (polynomialRep n (R ^ 2) V H 1)

end FurtherTheorems.RefinedTorusKnots
