import Canon.Bridge.Proofs.KacMoody.Decategorification
import Canon.Bridge.Proofs.KacMoody.HalfDecategorification
import Canon.KacMoody.HalfDecategorification.Statements

/-!
# Decategorification of the category `B` and of the 2-category `A`: proof
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory

namespace KacMoody

/-- The ring morphisms from the halves to the classes of `B` and the functors from the
idempotented forms to the classes of `A`.

Route: the source deduces the maps from the halves from its Proposition 4.2 (the Serre relations
between divided powers in `B`) and the maps from the idempotented forms from the defining relations
of `A`, by its isomorphisms between `E_s^(m) F_t^(n)` and `F_t^(n) E_s^(m)`. Proposition 4.2 is
`Canon.isDividedFamily_quiverHeckeDividedClass`, giving `KacMoody.exists_ringHom_U1Plus_K0`; the
isomorphisms enter as the identities of classes `Canon.twoKacMoodyDividedFamily_straighten_self` for
`s = t` and `Canon.twoKacMoodyDividedFamily_value_pos_neg_comm` for `s ≠ t`, with their graded forms
`Canon.gradedTwoKacMoodyFamily_straighten_self` and
`Canon.gradedTwoKacMoodyFamily_value_pos_neg_comm`. Departures: in the graded case not only the
Serre relations but all relations of Lusztig's integral form are shown among the classes of
projective modules over quiver Hecke algebras, by change of coefficients
(`Canon.KLR.wordsToK0_eq_zero`, `Canon.exists_gradedQuiverHecke_dividedPower_algHom`), giving
`KacMoody.exists_ringHom_integralForm_gradedK0`; the relations are proved in a second presentation
of `B` and `A`, by slices; the classes are carried to those of `KacMoody.A` on lattices with
finitely many colours (`KacMoody.RouquierBridge.k0Map_dividedSummand`), and so the values extend to
the idempotented forms for any colours and weights (`KacMoody.exists_hom_U1_divClass`,
`KacMoody.exists_linearMap_AUdot_gradedDivClass`). -/
theorem exists_ringHom_divClass_proved {I : Type u} {X : Type v} [AddCommGroup X] (a : Matrix I I ℤ)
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
            A.gradedDivClass k α h Q C hC hQa.diag hQ [(ε, s, r)] lam mu hw) := by
  obtain ⟨ha, hQ0, hQs, hQu, hQm⟩ := hQa
  refine ⟨exists_ringHom_U1Plus_K0 a ha Q hQ0 hQs hQu hQm, ?_, fun C hC hQ => ?_⟩
  · obtain ⟨γ, h1, h2, h3⟩ := exists_hom_U1_divClass α h Q a ha hα hQ0 hQs hQu hQm
    exact ⟨γ, h1, h2, fun ε s r lam mu hw => h3 _ lam mu hw⟩
  have hu : ∀ s t, s ≠ t →
      IsUnit (MvPolynomial.coeff (Finsupp.single 0 (-C.cartan s t).toNat) (Q s t)) :=
    fun s t hst => by rw [← hC, hα]; exact hQu s t hst
  refine ⟨exists_ringHom_integralForm_gradedK0 C Q hQ0 hQs hu hQ, ?_⟩
  let _ := A.grading k α h Q C hC hQ0 hQ
  obtain ⟨γ, h1, h2, h3⟩ := exists_linearMap_AUdot_gradedDivClass α h Q C hC hQ0 hQs hu hQ
  exact ⟨γ, h1, h2, fun ε s r lam mu hw => h3 _ lam mu hw⟩

end KacMoody
