/-
Homotopy invariance of the class of a complex of finite type, and the class of a projector.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.SignedClass

/-!
# The class of a complex of finite type

Over the rationals the class of a complex of finite type of shifted crossingless tangles with
the unshifted identity as its only summand without turnbacks, made contractible by every
turnback, is the Jones–Wenzl idempotent.

## Main results

* `BarNatan.eulerClass_eq_signedClass`: the class is the signed class for the sign `1`.
* `BarNatan.exists_jonesWenzl_eulerClass_eq`: the class is the Jones–Wenzl idempotent.
-/

open CategoryTheory HahnSeries
open scoped LaurentSeries RatFunc

namespace BarNatan

open TemperleyLiebB (Diagram TL)

variable {n : ℕ} {c : ComplexShape ℤ} {P Q : HomologicalComplex (Mat_ (ShiftedDotted ℚ (n + n))) c}

/-- Finite type as the hypothesis of the lemmas on series. -/
theorem IsFiniteType.hasFiniteType (hP : IsFiniteType P) : ShiftedDotted.HasFiniteType 1 P :=
  fun N => (hP.2 N).subset fun x hx => by
    simp only [Set.mem_ofPred_eq, ShiftedDotted.leastExponent, Units.val_one, one_mul] at hx ⊢
    exact hx

/-- The class is the signed class for the sign `1`. -/
theorem eulerClass_eq_signedClass (hP : IsFiniteType P) :
    eulerClass P hP = signedClass hP.hasFiniteType := by
  refine Finset.sum_congr rfl fun E _ => congrArg (· • _) ?_
  ext m
  show eulerCoeff P E m = _
  rw [ShiftedDotted.classSeries, SummableFamily.coeff_hsum]
  refine finsum_congr fun x => ((coeff_classTerm_diagramPairing P E x m).trans ?_).symm
  rw [Units.val_one, one_mul]
  rfl

/-- The class of a complex of finite type with the unshifted identity as its only summand without
turnbacks, which every turnback on top makes contractible, is the expansion of the one
Jones–Wenzl idempotent over the rational functions. -/
theorem exists_jonesWenzl_eulerClass_eq (hc : StepsByOne c) (hP : IsFiniteType P)
    (hb : boundedAbove P)
    (hid : ∃ x : Σ p, (P.X p).ι, x.1 = 0 ∧ ((P.X x.1).X x.2).shift = 0 ∧
      IsIdentityTangle ((P.X x.1).X x.2) ∧
      ∀ y, y ≠ x → HasTurnback ((P.X y.1).X y.2).smoothing.toDiagram)
    (hgen : ∀ i (hi : i + 1 < n), IsContractibleComplex
      (stackComplex hc (turnbackComplex ℚ c i hi) P
        (boundedAbove_turnbackComplex c i hi) hb)) :
    ∃ p : TL (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n,
      TemperleyLiebB.IsJonesWenzlIdempotent p ∧
      (∀ p', TemperleyLiebB.IsJonesWenzlIdempotent p' → p' = p) ∧
      eulerClass P hP = laurentExpand p := by
  have hΔ : ∀ j : ℕ, j < n →
      IsUnit ((Polynomial.Chebyshev.S (RatFunc ℚ) j).eval (RatFunc.X + RatFunc.X⁻¹)) :=
    fun j _ => isUnit_eval_S_loopValue j
  refine ⟨TemperleyLiebB.jonesWenzl (RatFunc ℚ) _ n,
    TemperleyLiebB.isJonesWenzlIdempotent_jonesWenzl hΔ, fun p' hp' => ?_, ?_⟩
  · exact (TemperleyLiebB.isInternalClasp_jonesWenzl hΔ).eq
      ((TemperleyLiebB.isInternalClasp_iff_isJonesWenzlIdempotent p').2 hp')
  · rw [eulerClass_eq_signedClass]
    exact signedClass_eq_laurentExpand hc _ hb hid hgen

end BarNatan
