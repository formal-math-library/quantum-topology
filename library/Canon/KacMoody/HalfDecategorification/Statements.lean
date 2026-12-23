import Canon.KacMoody.HalfDecategorification
import Canon.KacMoody.CartanMatrix
import Canon.KacMoody.DividedPower
import Canon.KacMoody.EnvelopingIdempotented
import Canon.KacMoody.EnvelopingPositive
import Canon.KacMoody.QMatrix
import Canon.QuantumGroup.Idempotented
import Canon.QuantumGroup.IntegralForm
import Canon.QuantumGroup.LusztigIntegralForm

/-!
# Decategorification of the category `B` and of the 2-category `A`: statement

Rouquier, §4.2.4: the divided powers `e_s^{(r)}` of the positive part of the enveloping algebra
go to the classes `[E_s^{(r)}]` of the divided powers of the category `B`, by a ring morphism
from `U_1^+(g)` to the split Grothendieck ring `B_i^{≤1}` and, for a symmetrizable Cartan
matrix, by a morphism of algebras over `ℤ[v, v⁻¹]` from Lusztig's integral form `U_v^+(g)` to
the graded version `B_{•i}^{≤1}`. Likewise the divided powers `e_s^{(r)} 1_λ` and
`f_s^{(r)} 1_λ` of the idempotented enveloping algebra go to the classes of the divided powers
of the 2-category `A`, by a functor from `U_1(g)` to `A_{≤1}^i` and, in the symmetrizable case,
by a functor from `U_v(g)` to the graded version `A_{•≤1}^i`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory

namespace KacMoody

/-- Rouquier, §4.2.4 (decategorification). Let `a = (a_st)` be a Cartan matrix on a set `I`,
let `α_s` be elements of an abelian group `X` and `h_s` additive maps from `X` to `ℤ` with
`h_s(α_t) = a_st`, and let `Q` be a matrix of polynomials over a commutative ring `k` of the
kind attached to `a` (`KacMoody.IsQMatrix`). Then:

* there is a ring morphism from `U_1^+(g)` to the ring `B_i^{≤1}` of the category `B` that sends
  `e_s^{(r)}` to `[E_s^{(r)}]` for all `s` and `r`;
* there is an additive functor from `U_1(g)` to the category `A_{≤1}^i` of the 2-category `A`
  that is the identity on the weights and sends `e_s^{(r)} 1_λ` to `[E_s^{(r)} 1_λ]` and
  `f_s^{(r)} 1_λ` to `[F_s^{(r)} 1_λ]`: additive maps `γ` on the morphisms that preserve the
  identities and the composition.

If moreover `a` is symmetrizable, with symmetrizers `d_s` (the Cartan datum `C`), and each
`Q_st` is homogeneous for the gradings of `B` and `A`, then:

* writing `q` for the variable of `ℚ(q)`, there is a ring morphism from Lusztig's integral form
  of `U_v^+(g)` over `ℤ[q, q⁻¹]` to `B_{•i}^{≤1}` that is linear over `ℤ[q, q⁻¹]`, the variable
  acting on `B_{•i}^{≤1}` by the grading shift by one, and that sends the quantum divided power
  `e_s^{(r)}` to `[E_s^{(r)}]` for all `s` and `r`;
* there is a functor from the integral form of the idempotented quantum group `U_v(g)` to the
  graded category `A_{•≤1}^i`, linear over the Laurent polynomials with integer coefficients,
  that is the identity on the weights and sends the quantum divided powers `e_s^{(r)} 1_λ` and
  `f_s^{(r)} 1_λ` to `[E_s^{(r)} 1_λ]` and `[F_s^{(r)} 1_λ]`.

Catalogue: qt-prop-khovanov-lauda-rouquier-categorification-theorem-decategorif
Convention: `k` is any commutative ring with a matrix `Q` of the form of the source's 3.2.3, whose ring `k` is the universal case; in the graded statements each `Q_st` is weighted homogeneous, as after the source's base change to its quotient ring `k•`, over which it grades `B` and `A`; any symmetrizers `d_s`.
First proved or stated (we believe): Rouquier (2008), 2-Kac-Moody algebras; Khovanov, Lauda (2009), A diagrammatic approach to categorification of quantum groups I [positive half, simply laced, independently]; Khovanov, Lauda (2011), A diagrammatic approach to categorification of quantum groups II [positive half, any Cartan datum, independently]. -/
theorem exists_ringHom_divClass {I : Type u} {X : Type v} [AddCommGroup X] (a : Matrix I I ℤ)
    (α : I → X) (h : I → X →+ ℤ) (hα : ∀ s t, h s (α t) = a s t)
    (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (hQa : IsQMatrix a Q) :
    (∃ f : U1Plus a →+* B.K0 k Q,
      ∀ (s : I) (r : ℕ), f (U1Plus.divPow a s r) = B.divClass k Q s r) ∧
    (∃ γ : ∀ lam mu : X, U1.Hom α h lam mu →+
        ((SplitGrothendieck.mk (A.obj k α h Q lam) : SplitGrothendieck (A k α h Q)) ⟶
          SplitGrothendieck.mk (A.obj k α h Q mu)),
      (∀ lam : X, γ lam lam (U1.one α h lam) = 𝟙 _) ∧
      (∀ (lam mu nu : X) (x : U1.Hom α h mu nu) (y : U1.Hom α h lam mu),
        γ lam nu (U1.comp α h lam mu nu x y) = γ lam mu y ≫ γ mu nu x) ∧
      ∀ (ε : ℤˣ) (s : I) (r : ℕ) (lam mu : X)
        (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, s, r)] = mu),
        γ lam mu (U1.divWord α h [(ε, s, r)] lam mu hw) =
          A.divClass k α h Q hQa.diag [(ε, s, r)] lam mu hw) ∧
    ∀ (C : QuantumGroup.CartanDatum I) (hC : ∀ s t, h s (α t) = C.cartan s t)
      (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
        (Q i j) (-(2 * C.pairing i j))),
      (∃ γ : QuantumGroup.LusztigAlgebraB.integralForm C →+* B.gradedK0 k Q C hQ,
          (∀ x y : QuantumGroup.LusztigAlgebraB.integralForm C,
            (y : QuantumGroup.LusztigAlgebraB C) =
              (RatFunc.X : RatFunc ℚ) • (x : QuantumGroup.LusztigAlgebraB C) →
            γ y = (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • γ x) ∧
          ∀ (s : I) (r : ℕ) (x : QuantumGroup.LusztigAlgebraB.integralForm C),
            (x : QuantumGroup.LusztigAlgebraB C) = QuantumGroup.dividedPowerB
              (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d s)
              (QuantumGroup.LusztigAlgebraB.theta C s) r →
            γ x = B.gradedDivClass k Q C hQ s r) ∧
      (letI := A.grading k α h Q C hC hQa.diag hQ
      ∃ γ : ∀ lam mu : X, QuantumGroup.AUdot.Hom C α h lam mu →ₗ[LaurentPolynomial ℤ]
          ((SplitGrothendieck.mk (Shifted.mk (A.obj k α h Q lam)) :
            SplitGrothendieck (Shifted (A k α h Q))) ⟶
              SplitGrothendieck.mk (Shifted.mk (A.obj k α h Q mu))),
        (∀ lam : X, γ lam lam (QuantumGroup.AUdot.one C α h lam) = 𝟙 _) ∧
        (∀ (lam mu nu : X) (x : QuantumGroup.AUdot.Hom C α h mu nu)
            (y : QuantumGroup.AUdot.Hom C α h lam mu),
          γ lam nu (QuantumGroup.AUdot.comp C α h lam mu nu x y) = γ lam mu y ≫ γ mu nu x) ∧
        ∀ (ε : ℤˣ) (s : I) (r : ℕ) (lam mu : X)
          (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, s, r)] = mu),
          γ lam mu (QuantumGroup.AUdot.divWord C α h [(ε, s, r)] lam mu hw) =
            A.gradedDivClass k α h Q C hC hQa.diag hQ [(ε, s, r)] lam mu hw) := sorry

end KacMoody
