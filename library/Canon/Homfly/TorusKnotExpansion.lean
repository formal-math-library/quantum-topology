/-
Coloured invariants of torus knots and their expansion in connected correlators.
-/
import Canon.Combinatorics.Young.Diagram
import Canon.Combinatorics.Young.Kappa
import Canon.Lemmas.SymmetricFunction.SchurBasis
import Canon.SymmetricFunction.PowerSumSpecialization
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.PNat.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Analysis.Complex.Basic

/-!
# Coloured invariants of torus knots as series in the string coupling

With `q = exp g` the invariants are Laurent series in the coupling `g` whose coefficients depend
on a number `l`, the square root of `λ`.  The formula of Rosso and Jones gives them from quantum
dimensions and the Adams operation on symmetric functions.

## Main definitions

* `Homfly.TorusKnot.qPow a`: the series `q^a`.
* `Homfly.TorusKnot.quantumDimension l R`: the quantum dimension of `R`.
* `Homfly.TorusKnot.colouredTorusKnot P Q l R`: the invariant of the torus knot coloured by `R`.
* `Homfly.TorusKnot.connectedCorrelator W w`: the connected amplitude `W^(c)_k` of the word `w`,
  from the logarithm of `∑_R W R s_R` in products of power sums.
-/

noncomputable section

namespace Homfly.TorusKnot

open SymmetricFunction

/-- The power `q^a = exp (a g)` as a Laurent series in the coupling `g`.

See more: bem-torus-knots-mirror p.4
See more: bem-torus-knots-mirror p.9
See more: standard textbooks -/
def qPow (a : ℂ) : LaurentSeries ℂ :=
  HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale a (PowerSeries.exp ℂ))

/-- The quantum dimension of `R`: the product over the cells of
`(l q^(c/2) - l⁻¹ q^(-c/2)) / (q^(h/2) - q^(-h/2))`, with `c` the content, `h` the hook length.

See more: bem-torus-knots-mirror p.7
See more: standard textbooks
Convention: `l` is the square root of `λ = exp t`; the content of the cell `(i, j)` is `j - i`. -/
def quantumDimension (l : ℂˣ) (R : YoungDiagram) : LaurentSeries ℂ :=
  ∏ c ∈ R.cells,
    (HahnSeries.C (l : ℂ) * qPow (((c.2 : ℂ) - c.1) / 2) -
        HahnSeries.C ((l⁻¹ : ℂˣ) : ℂ) * qPow (-(((c.2 : ℂ) - c.1) / 2))) /
      (qPow ((R.hookLength c : ℂ) / 2) - qPow (-((R.hookLength c : ℂ) / 2)))

/-- The Adams operation `p_k ↦ p_(P k)` on symmetric functions with rational coefficients. -/
def adams (P : ℕ) : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
  specializePowerSum fun k => powerSum ℚ (P * k)

/-- The numbers `c^V_(R,P)`: the coefficients of `s_R` after the Adams operation on the basis of
Schur functions. -/
def adamsCoefficient (P : ℕ) (R : YoungDiagram) : YoungDiagram →₀ ℚ :=
  (schurBasis ℚ).repr (adams P (schur ℚ R))

/-- The invariant of the torus knot `T(P, Q)` coloured by `R`, in the framing `P Q`: the sum over
`V` of `c^V_(R,P) q^(κ_V Q / (2 P)) λ^(Q |R| / 2) dim_q V`.

See more: bem-torus-knots-mirror p.7
Convention: `P` winds the diagrams and `Q / P` is the fractional twist; meant for coprime positive `P`, `Q`; `λ^(|V| / 2)` to the power `Q / P` is read as `l^(Q |R|)`, as `|V| = P |R|`. -/
def colouredTorusKnot (P Q : ℕ) (l : ℂˣ) (R : YoungDiagram) : LaurentSeries ℂ :=
  (adamsCoefficient P R).sum fun V c =>
    HahnSeries.C ((c : ℂ) * (l : ℂ) ^ (Q * R.cells.card)) *
      qPow ((V.kappa : ℂ) * Q / (2 * P)) * quantumDimension l V

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The degree of a monomial in power sums, the variable with index `j` being `p_(j+1)`. -/
def weightedDegree (m : ℕ →₀ ℕ) : ℕ :=
  m.sum fun j k => (j + 1) * k

/-- The series `∑_R W R s_R` in the power sums: the coefficient of a monomial of degree `d` is
collected from the diagrams with `d` cells, whose Schur functions are homogeneous of degree `d`. -/
def generatingFunction (W : YoungDiagram → K) : MvPowerSeries ℕ K := fun m =>
  ∑ᶠ (R : YoungDiagram) (_ : R.cells.card = weightedDegree m),
    MvPolynomial.coeff m
      (specializePowerSum (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ ℚ)) (schur ℚ R)) • W R

/-- The connected amplitude `W^(c)_k` of the invariants `W` at the vector `k` of the word
`w = (w₁, …, w_h)`, `k_j` being the number of parts equal to `j`: the numbers with
`log (∑_R W R s_R) = ∑_k (1 / z_k) W^(c)_k ∏_j p_j ^ k_j`, where `z_k = ∏_j k_j! j ^ k_j`.  So it
is `z_k` times the coefficient of the monomial of `w` in the logarithm.

See more: bem-torus-knots-mirror p.8
Convention: meant for `W ⊥ = 1`, where the logarithm exists; only its first `h` terms reach a monomial of `h` factors; for `h = 0` the value is `0`. -/
def connectedCorrelator (W : YoungDiagram → K) {h : ℕ} (w : Fin h → ℕ+) : K :=
  ((∑ i, Finsupp.single ((w i : ℕ) - 1) 1 : ℕ →₀ ℕ).prod fun j k =>
      k.factorial * (j + 1) ^ k) •
    ∑ k ∈ Finset.Icc 1 h, ((-1) ^ (k + 1) / k : ℚ) •
      MvPowerSeries.coeff (∑ i, Finsupp.single ((w i : ℕ) - 1) 1)
        ((generatingFunction W - 1) ^ k)

end Homfly.TorusKnot
