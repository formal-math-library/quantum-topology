/-
The maps from the halves of enveloping algebras and quantum groups to the category `B`.
-/
import Canon.Bridge.Proofs.KacMoody.HalfCategory
import Canon.Bridge.Proofs.QuantumGroup.Halves
import Canon.Other.Proofs.DiagramAlgebra.TwoKacMoody.Comparison.Proofs

/-!
# The halves of enveloping algebras and quantum groups map to the category `B`

The ring morphisms from `U_1^+(g)` and from the integral form of Lusztig's algebra `f` to the
Grothendieck rings of the category of quiver Hecke algebras, with values the classes of the
divided powers, carried to `KacMoody.U1Plus`, `QuantumGroup.LusztigAlgebraB.integralForm` and
`KacMoody.B`.

## Main statements

* `KacMoody.exists_ringHom_U1Plus_K0`, `KacMoody.exists_ringHom_integralForm_gradedK0`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Bicategory

universe u w

namespace KacMoody

variable {I : Type u} {k : Type w} [CommRing k]

/-- The zeroth divided power of `B` is the unit. -/
theorem B.divClass_zero_eq_one (Q : I → I → MvPolynomial (Fin 2) k) (s : I) :
    B.divClass k Q s 0 = 1 := by
  refine Eq.trans ?_ (SplitGrothendieck.classOf_id (B.obj k Q))
  exact SplitGrothendieck.classOfIdem_congr _ (halfDivCell_zero s) _ _

/-- The zeroth graded divided power of `B` is the unit. -/
theorem B.gradedDivClass_zero_eq_one (Q : I → I → MvPolynomial (Fin 2) k)
    (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (s : I) :
    B.gradedDivClass k Q C hQ s 0 = 1 := by
  let := B.grading k Q C hQ
  refine Eq.trans ?_ (SplitGrothendieck.classOf_id (Shifted.mk (B.obj k Q)))
  have e : B.divShift C s 0 = 0 := by simp [B.divShift]
  unfold B.gradedDivClass SplitGrothendieck.classOfShiftedIdem
  refine SplitGrothendieck.classOfIdem_eq_of_factor _ _ (eqToHom (Shifted.Hom.ext rfl e))
    (eqToHom (Shifted.Hom.ext rfl e.symm)) ?_ ?_
  · rw [eqToHom_trans, eqToHom_refl]
    exact Subtype.ext (halfDivCell_zero s).symm
  · rw [eqToHom_trans, eqToHom_refl]

/-- The divided powers of the positive part map to the classes of the divided powers of `B`. -/
theorem exists_ringHom_U1Plus_K0 (a : Matrix I I ℤ) (ha : IsCartanMatrix a)
    (Q : I → I → MvPolynomial (Fin 2) k) (hQ0 : ∀ s, Q s s = 0)
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t))
    (hQu : ∀ s t, s ≠ t →
      IsUnit (MvPolynomial.coeff (Finsupp.single 0 (-a s t).toNat) (Q s t)))
    (hQm : ∀ s t, s ≠ t → ∀ m ∈ (Q s t).support,
      m = Finsupp.single 0 (-a s t).toNat ∨ m = Finsupp.single 1 (-a t s).toNat ∨
        (m 0 < (-a s t).toNat ∧ m 1 < (-a t s).toNat)) :
    ∃ f : U1Plus a →+* B.K0 k Q,
      ∀ (s : I) (r : ℕ), f (U1Plus.divPow a s r) = B.divClass k Q s r := by
  obtain ⟨φ, hφ⟩ := (Canon.exists_decategorificationFunctor_proved (X := ℤ) (I := I) k).1
    ha.toOther ⟨Q, hQ0, fun i j => (hQs i j).symm, fun i j h => hQm i j h, fun i j h => hQu i j h⟩
  refine ⟨((QuiverHeckeBridge.k0Hom _).comp φ).comp (U1Plus.ofOther ha).symm.toRingHom,
    fun s r => ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [B.divClass_zero_eq_one, ← map_one (((QuiverHeckeBridge.k0Hom _).comp φ).comp
      (U1Plus.ofOther ha).symm.toRingHom)]
    exact congrArg _ (Subtype.ext (by simp [U1Plus.divPow, dividedPowerB]))
  · rw [← U1Plus.ofOther_dividedPower ha s r]
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply]
    rw [hφ s r hr]
    exact QuiverHeckeBridge.k0Hom_dividedPower _ s r

/-- Homogeneous parameters for a Cartan datum as parameters of the other part of the library. -/
def klrParameters (C : QuantumGroup.CartanDatum I) (Q : I → I → MvPolynomial (Fin 2) k)
    (hQ0 : ∀ s, Q s s = 0) (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t))
    (hQu : ∀ s t, s ≠ t →
      IsUnit (MvPolynomial.coeff (Finsupp.single 0 (-C.cartan s t).toNat) (Q s t)))
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) : Canon.KLRParameters C.toOther k where
  Q := Q
  Q_self := hQ0
  Q_swap i j := (hQs i j).symm
  isWeightedHomogeneous i j h := by
    have e : ∀ a b, C.toOther.dot a b = C.pairing a b := fun a b => rfl
    simpa only [e, neg_mul] using hQ i j h
  isUnit_coeff i j h := hQu i j h

/-- The divided powers of the integral form of `f` map to the classes of the graded divided
powers of `B`. -/
theorem exists_ringHom_integralForm_gradedK0 (C : QuantumGroup.CartanDatum I)
    (Q : I → I → MvPolynomial (Fin 2) k)
    (hQ0 : ∀ s, Q s s = 0) (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t))
    (hQu : ∀ s t, s ≠ t →
      IsUnit (MvPolynomial.coeff (Finsupp.single 0 (-C.cartan s t).toNat) (Q s t)))
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) :
    ∃ γ : QuantumGroup.LusztigAlgebraB.integralForm C →+* B.gradedK0 k Q C hQ,
      (∀ x y : QuantumGroup.LusztigAlgebraB.integralForm C,
        (y : QuantumGroup.LusztigAlgebraB C) =
          (RatFunc.X : RatFunc ℚ) • (x : QuantumGroup.LusztigAlgebraB C) →
        γ y = (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • γ x) ∧
      ∀ (s : I) (r : ℕ) (x : QuantumGroup.LusztigAlgebraB.integralForm C),
        (x : QuantumGroup.LusztigAlgebraB C) = QuantumGroup.dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d s)
          (QuantumGroup.LusztigAlgebraB.theta C s) r →
        γ x = B.gradedDivClass k Q C hQ s r := by
  obtain ⟨φ, hφ⟩ := (Canon.exists_decategorificationFunctor_proved (X := ℤ) (I := I) k).2.2.1
    C.toOther (klrParameters C Q hQ0 hQs hQu hQ)
  let g : Canon.TwoPresentation.MonoidalK0Ring
      (Canon.gradedQuiverHeckeCategory (klrParameters C Q hQ0 hQs hQu hQ)) →+*
        B.gradedK0 k Q C hQ :=
    QuiverHeckeBridge.gradedK0Hom (klrParameters C Q hQ0 hQs hQu hQ) C (fun _ _ => rfl) hQ
  refine ⟨(g.comp φ.toRingHom).comp
      (QuantumGroup.LusztigAlgebraB.integralFormOfOther C).symm.toRingHom,
    fun x y hxy => ?_, fun s r x hx => ?_⟩
  · show g (φ ((QuantumGroup.LusztigAlgebraB.integralFormOfOther C).symm y)) =
      (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
        g (φ ((QuantumGroup.LusztigAlgebraB.integralFormOfOther C).symm x))
    rw [QuantumGroup.LusztigAlgebraB.integralFormOfOther_symm_of_eq_X_smul C hxy, map_smul]
    exact QuiverHeckeBridge.gradedK0Hom_smul _ C _ hQ _ _
  · show g (φ ((QuantumGroup.LusztigAlgebraB.integralFormOfOther C).symm x)) = _
    rw [QuantumGroup.LusztigAlgebraB.integralFormOfOther_symm_dividedPower C s r x hx]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h1 : (⟨Canon.NegativeHalf.dividedPower s 0,
          Canon.NegativeHalf.dividedPower_mem_integralForm s 0⟩ :
          Canon.NegativeHalf.integralForm C.toOther) = 1 :=
        Subtype.ext (by simp [Canon.NegativeHalf.dividedPower, Canon.qFactorial])
      rw [h1, map_one, map_one, B.gradedDivClass_zero_eq_one]
    · rw [hφ s r hr]
      exact QuiverHeckeBridge.gradedK0Hom_dividedPower _ C _ hQ (fun _ => rfl) s r

end KacMoody
