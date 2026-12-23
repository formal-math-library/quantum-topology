/-
Integrals of ψ and Hodge classes over the moduli spaces of stable curves.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Rational
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Hodge integrals

The integrals over `M̄_{g,n}` of polynomials in the Chern classes `λ_j` of the Hodge bundle `𝔼`
(`StableNodalCurve.IsHodgeClasses`) and in the cotangent line classes `ψ_i`
(`FurtherTheory.DeligneMumford.psi`).  The integral of a product of these classes is a rational
number.  It does not depend on the labels of the marked points, so the exponents of the `ψ_i` form a
multiset, one element for each marked point.

## Main definitions

* `GromovWitten.psiIntegral`: `⟨τ_{d_1} ⋯ τ_{d_n}⟩_g`.
* `GromovWitten.hodgeIntegral`: the integral of a polynomial in the `λ_j` against `∏ ψ_i^{d_i}`.
* `GromovWitten.hodgeCharIntegral`: the same for Chern characters of odd degree of `𝔼`.
* `GromovWitten.chernClassPolynomial`: `λ_j` as a polynomial in those Chern characters.
* `GromovWitten.dualHodgePolynomial`: `∑ (-1)^i λ_i w^{g-i}`.

## Main results

* `GromovWitten.monomialIntegral_eq_integral`: these numbers are the integrals over `M̄_{g,n}`.
-/

noncomputable section

open FurtherTheory Finset

namespace GromovWitten

/-- The integral of `∏_{j ∈ s} λ_j ∏_i ψ_i^{d_i}` over `M̄_{g,n}`, a rational number. -/
def monomialIntegral (g : ℕ) (s d : Multiset ℕ) : ℚ :=
  (existsUnique_rat_eq_integral g s d).choose

/-- This number is the integral, for any order of the classes and of the marked points. -/
theorem monomialIntegral_eq_integral {g n : ℕ}
    {c : ℕ → ComplexCohomology (StableNodalCurve.Moduli g n)} (hc : StableNodalCurve.IsHodgeClasses c)
    (l : List ℕ) (k : Fin n → ℕ) :
    (monomialIntegral g l (univ.val.map k) : ℂ) = DeligneMumford.integral g n
      ((l.map c).prod * (List.ofFn fun i => DeligneMumford.psi i ^ k i).prod) := by
  obtain ⟨d, hd⟩ : ∃ d, univ.val.map k = d := ⟨_, rfl⟩
  obtain rfl : d.card = n := by rw [← hd, Multiset.card_map, card_val, card_fin]
  rw [hd]
  exact (existsUnique_rat_eq_integral g l d).choose_spec.1 c hc l k rfl hd

/-- The **intersection number** `⟨τ_{d_1} ⋯ τ_{d_n}⟩_g = ∫ ψ_1^{d_1} ⋯ ψ_n^{d_n}` over
`M̄_{g,n}` (`GromovWitten.psiIntegral_eq_integral`).

See more: faber-pandharipande-hodge-integrals-gromov p.1
Convention: unstable numbers are 0. -/
def psiIntegral (g : ℕ) (d : Multiset ℕ) : ℚ :=
  monomialIntegral g 0 d

/-- The **Hodge integral** `∫ P(λ_1, λ_2, …) ∏_i ψ_i^{d_i}` over `M̄_{g,n}`
(`GromovWitten.hodgeIntegral_eq_integral`), linear in the polynomial `P`, whose variable `X j`
stands for `λ_j`; `λ_0 = 1`.

See more: faber-pandharipande-hodge-integrals-gromov p.1
Convention: unstable integrals are 0. -/
def hodgeIntegral {R : Type*} [CommRing R] [Algebra ℚ R] (g : ℕ) (d : Multiset ℕ)
    (P : MvPolynomial ℕ R) : R :=
  ∑ s ∈ P.support, P.coeff s * algebraMap ℚ R (monomialIntegral g (Finsupp.toMultiset s) d)

/-- The Chern character `ch_{2j+1}` of a vector bundle as a polynomial in its Chern classes, for which
the variables `X i` stand: the coefficient of `t^{2j}` in `c'(t) / c(t)`, divided by `(2j+1)!`, for
`c(t) = 1 + c_1 t + c_2 t^2 + ⋯`. -/
def chernCharacterPolynomial (j : ℕ) : MvPolynomial ℕ ℚ :=
  let c : PowerSeries (MvPolynomial ℕ ℚ) := .mk fun i => if i = 0 then 1 else MvPolynomial.X i
  MvPolynomial.C (1 / (Nat.factorial (2 * j + 1) : ℚ)) *
    PowerSeries.coeff (2 * j) (PowerSeries.derivative _ c * c.invOfUnit 1)

/-- The integral `∫ ∏_{j ∈ c} ch_{2j+1}(𝔼) ∏_i ψ_i^{d_i}` over `M̄_{g,n}`
(`GromovWitten.hodgeCharIntegral_eq_integral`).

See more: faber-pandharipande-hodge-integrals-gromov p.7 ; faber-pandharipande-hodge-integrals-gromov p.5
Convention: the target `X` is a point; an element `j` of `c` stands for the character of odd degree `2j+1`, as the page has odd degrees alone. -/
def hodgeCharIntegral (g : ℕ) (c d : Multiset ℕ) : ℚ :=
  hodgeIntegral g d (c.map chernCharacterPolynomial).prod

/-- The Chern class `λ_j` of the Hodge bundle as a polynomial in variables `X i` standing for
`ch_{2i+1}(𝔼)`: Newton's identity `(j+1) λ_{j+1} = ∑ (2i+1)! ch_{2i+1} λ_{j-2i}`, the characters
of even positive degree being zero.  At the Chern characters of a family of roots whose characters
of even positive degree vanish it is their elementary symmetric polynomial
(`FurtherNotions.aeval_chernClassPolynomial`).  For the Hodge bundle over the space of stable curves the
Chern characters of even positive degree are zero, and `λ_j` is the value of this polynomial at
those of odd degree (`GromovWitten.exists_hodgeClass_eq_aeval`).

See more: faber-pandharipande-hodge-integrals-gromov p.5
Convention: the positive even Chern characters of 𝔼 vanish, as in Mumford's formula. -/
def chernClassPolynomial : ℕ → MvPolynomial ℕ ℚ
  | 0 => 1
  | j + 1 => MvPolynomial.C (1 / (j + 1 : ℚ)) *
      ∑ i : Fin (j / 2 + 1), MvPolynomial.C (Nat.factorial (2 * (i : ℕ) + 1) : ℚ) *
        MvPolynomial.X (i : ℕ) * chernClassPolynomial (j - 2 * i)
  termination_by j => j
  decreasing_by omega

/-- The polynomial `Λ^∨_g(w) = ∑_{i=0}^g (-1)^i λ_i w^{g-i}`, the equivariant Euler class of the
dual Hodge bundle twisted by a weight `w`, in the variables `X i` that stand for `λ_i`. At the Chern
classes of the Hodge bundle its value is this Euler class
(`GromovWitten.aeval_dualHodgePolynomial_eq_eulerAt`).

See more: lllz-mathematical-theory-topological p.12
Convention: the variable X 0 stands for λ_0 = 1, as `hodgeIntegral` substitutes, so the leading term is w^g. -/
def dualHodgePolynomial {R : Type*} [CommRing R] (g : ℕ) (w : R) : MvPolynomial ℕ R :=
  ∑ i ∈ range (g + 1), MvPolynomial.C ((-1) ^ i * w ^ (g - i)) * MvPolynomial.X i

end GromovWitten

end
