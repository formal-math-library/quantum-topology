/-
DAHA-Jones values of torus knots in type A.
-/
import Canon.DAHA.TypeA.Macdonald
import Canon.DAHA.TypeA.Polynomial
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# DAHA-Jones polynomials of torus knots

A word in two letters is sent to the automorphisms `τ₊`, `τ₋` and to the matrices
`[[1, 1], [0, 1]]`, `[[1, 0], [1, 1]]`.  For a polynomial `P` in the variables the value
`{ĝ(P(X))}_ev / {P(X)}_ev` is the DAHA-Jones value of the word `ĝ`.

## Main definitions

* `DAHA.TypeA.modularImage`: the matrix of a word.
* `DAHA.TypeA.IsTorusKnotWord`: the words of a torus knot.
* `DAHA.TypeA.tauWord`, `DAHA.TypeA.weightTauWord`: the automorphism of a word.
* `DAHA.TypeA.IsJonesPolynomial`: the DAHA-Jones polynomials of torus knots in the form of `GL_N`.
* `DAHA.TypeA.IsWeightJonesPolynomial`: the DAHA-Jones polynomials of `A_n` of torus knots.
-/

noncomputable section

namespace DAHA.TypeA

/-- The matrix `[[1, 1], [0, 1]]`. -/
def upperLetter : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 0, 1], by simp⟩

/-- The matrix `[[1, 0], [1, 1]]`. -/
def lowerLetter : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; 1, 1], by simp⟩

/-- The matrix of a word in `τ₊`, `τ₋`: the letter `0` is `[[1, 1], [0, 1]]` and the letter `1` is
`[[1, 0], [1, 1]]`.

See more: cherednik-jones-polynomials-torus p.9
See more: gorsky-negut-refined-knot-invariants p.7 -/
def modularImage : FreeGroup (Fin 2) →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  FreeGroup.lift ![upperLetter, lowerLetter]

/-- The word `g` in `τ₊`, `τ₋` is a word `γ_(r,s)` of the torus knot of type `(r, s)`: the first
column of its image in `PSL_2(ℤ)` is `(r, s)`, so that of its matrix is `(r, s)` or `(-r, -s)`.
Such words exist only for coprime `r` and `s`.

See more: cherednik-jones-polynomials-torus p.9
Convention: PSL_2(ℤ) is read in SL_2(ℤ) up to one common sign of the column. -/
def IsTorusKnotWord (r s : ℤ) (g : FreeGroup (Fin 2)) : Prop :=
  ((modularImage g).1 0 0 = r ∧ (modularImage g).1 1 0 = s) ∨
    ((modularImage g).1 0 0 = -r ∧ (modularImage g).1 1 0 = -s)

variable {K : Type*} [Field K] {n : ℕ}

/-- The automorphism of a word in `τ₊`, `τ₋` for the form of `GL_N`, where `q = r²`.

See more: cherednik-jones-polynomials-torus p.9
See more: standard textbooks
Convention: r = q^(1/2), as (ε_1, ε_1) = 1, so τ₊(Y_1) = q^(-1/2) X_1 Y_1 and φ exchanges the letters (`tauWord_plus_y`, `tauWord_phi`). -/
def tauWord (n : ℕ) (r v : Kˣ) :
    FreeGroup (Fin 2) →* (Algebra n (r ^ 2) v ≃ₐ[K] Algebra n (r ^ 2) v) :=
  FreeGroup.lift ![tauPlus r, tauMinus r]

/-- The automorphism of a word in `τ₊`, `τ₋` on the weight lattice of `A_n`.

See more: cherednik-jones-polynomials-torus p.9
See more: standard textbooks -/
def weightTauWord (n : ℕ) (u v : Kˣ) :
    FreeGroup (Fin 2) →* (WeightAlgebra n u v ≃ₐ[K] WeightAlgebra n u v) :=
  FreeGroup.lift ![weightTauPlus n u v, weightTauMinus n u v]

/-- `F` is the DAHA-Jones polynomial of the torus knot of type `(a, b)` and the colour `μ` in the
form of `GL_N`, `N = n + 1`, computed with some word: the quotient `{ĝ(P_μ)}_ev / {P_μ}_ev` for
the symmetric Macdonald polynomial `P_μ` at `q = r²`, `t = v²`, of evaluation not `0`, and a word
`ĝ` whose matrix in `SL(2, ℤ)` has first column `(a, b)`.  It is `q^(-a b |μ|² / (2N))` times that
of `A_n`, so both forms have one tilde-normalisation.

See more: cherednik-jones-polynomials-torus p.9
See more: gorsky-negut-refined-knot-invariants p.8
Convention: p.9's formula in the GL_N form (lattice ℤ^N, (ε_i, ε_j) = δ_ij), in which words map onto SL_2(ℤ); A_n's JD is a monomial times this and J̃D is the same. The source's independence of the word is a claim, so F is a relation; it is empty unless P_μ exists and {P_μ}_ev ≠ 0, as for generic q, t. -/
def IsJonesPolynomial (n : ℕ) (r v : Kˣ) (a b : ℤ) (μ : YoungDiagram) (F : K) : Prop :=
  ∃ (P : Laurent K n) (g : FreeGroup (Fin 2)),
    IsMacdonaldPolynomial (r ^ 2) v μ P ∧ evalRho v P ≠ 0 ∧
      ((modularImage g).1 0 0 = a ∧ (modularImage g).1 1 0 = b) ∧
      evaluation n (r ^ 2) v (tauWord n r v g (ofLaurent P)) / evalRho v P = F

/-- `F` is the DAHA-Jones polynomial `JD_(r,s)(b)` of `A_n`, computed with some word of the torus
knot of type `(r, s)`: the quotient `{ĝ(P_b)}_ev / {P_b}_ev` on the weight lattice for the
symmetric Macdonald polynomial `P_b` at `q = u^(2N)`, `t = v²`, `N = n + 1`, of evaluation not `0`.
The colour `b` is the dominant weight of a partition with at most `N` parts.

See more: cherednik-jones-polynomials-torus p.9
See more: cherednik-jones-polynomials-torus p.10
Convention: b is a partition (λ gives Σ (λ_i - λ_(i+1)) ω_i) and u = q^(1/(2N)); the source's independence of the word is a claim, so F is a relation and not assumed unique. q, t need be only as generic as P_b and the division ask; otherwise there is no F. -/
def IsWeightJonesPolynomial (n : ℕ) (u v : Kˣ) (r s : ℤ) (b : YoungDiagram) (F : K) : Prop :=
  ∃ (P : Laurent K n) (g : FreeGroup (Fin 2)),
    IsMacdonaldPolynomial (u ^ (2 * (n + 1))) v b P ∧ evalRho v P ≠ 0 ∧ IsTorusKnotWord r s g ∧
      weightEvaluation n u v (weightTauWord n u v g (toWeight n u v (scaledOfLaurent P))) /
        evalRho v P = F

end DAHA.TypeA
