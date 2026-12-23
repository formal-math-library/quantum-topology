import Canon.BMW.GenericRing
import Canon.Lemmas.Algebra.LinearRelationDomain
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The generic ring of the Kauffman tangle algebras is a domain

With `B = ℤ[λ^±1][δ^±1]` the generic ring is `B[z] / ((δ - 1) z - (λ⁻¹ - λ))`; as `δ - 1` is a
prime of `B` that does not divide `λ⁻¹ - λ`, it is a domain in which `z` is not zero.

## Main results

* `BWMAlgebra.GenericRing.isDomain`, `BWMAlgebra.GenericRing.z_ne_zero`.
* `BWMAlgebra.GenericRing.lam_inv_sub_lam`: the equation of the ring.
-/

open LaurentPolynomial

namespace LaurentPolynomial

variable {A : Type*} [CommRing A]

/-- A Laurent polynomial vanishes at one exactly when `T - 1` divides it. -/
theorem T_one_sub_one_dvd_iff {f : A[T;T⁻¹]} :
    T 1 - 1 ∣ f ↔ eval₂ (RingHom.id A) (1 : Aˣ) f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [map_mul, map_sub, map_one, eval₂_T, one_zpow, Units.val_one, sub_self, zero_mul]
  · intro h
    obtain ⟨n, f', hf'⟩ := exists_T_pow f
    have h1 : Polynomial.eval₂ (RingHom.id A) 1 f' = 0 := by
      rw [← Units.val_one, ← eval₂_toLaurent, hf', map_mul, h, zero_mul]
    have h2 := map_dvd Polynomial.toLaurent (Polynomial.dvd_iff_isRoot.2 h1)
    rw [map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C, map_one, hf'] at h2
    exact (isUnit_T (n : ℤ)).dvd_mul_right.1 h2

/-- In Laurent polynomials over a domain `T - 1` is prime. -/
theorem prime_T_one_sub_one [IsDomain A] : Prime (T 1 - 1 : A[T;T⁻¹]) := by
  refine ⟨sub_ne_zero.2 fun h => ?_, fun hu => ?_, fun a b hab => ?_⟩
  · have := congrArg LaurentPolynomial.degree h
    rw [degree_T, ← map_one C, degree_C one_ne_zero] at this
    exact absurd (WithBot.coe_inj.1 this) one_ne_zero
  · have h := (T_one_sub_one_dvd_iff (f := (1 : A[T;T⁻¹]))).1 hu.dvd
    rw [map_one] at h
    exact one_ne_zero h
  · rw [T_one_sub_one_dvd_iff, map_mul, mul_eq_zero] at hab
    exact hab.imp T_one_sub_one_dvd_iff.2 T_one_sub_one_dvd_iff.2

end LaurentPolynomial

namespace BWMAlgebra

namespace GenericRing

-- The quotient of polynomials over the iterated Laurent polynomials needs a deeper search.
set_option maxSynthPendingDepth 3

/-- The base `ℤ[λ^±1][δ^±1]`. -/
abbrev UnitsPart : Type :=
  LaurentPolynomial (LaurentPolynomial ℤ)

/-- The element `δ - 1` of the base. -/
noncomputable def deltaSubOne : UnitsPart :=
  T 1 - 1

/-- The element `λ⁻¹ - λ` of the base. -/
noncomputable def lamDifference : UnitsPart :=
  C (T (-1) - T 1)

/-- `λ⁻¹ - λ` is not zero. -/
theorem lamDifference_ne_zero : lamDifference ≠ 0 := by
  intro h
  have h1 := congrArg (eval₂ (RingHom.id _) (1 : (LaurentPolynomial ℤ)ˣ)) h
  rw [lamDifference, eval₂_C, map_zero, RingHom.id_apply, sub_eq_zero] at h1
  have := congrArg LaurentPolynomial.degree h1
  rw [degree_T, degree_T] at this
  exact absurd (WithBot.coe_inj.1 this) (by norm_num)

/-- `δ - 1` does not divide `λ⁻¹ - λ`. -/
theorem not_deltaSubOne_dvd : ¬deltaSubOne ∣ lamDifference := by
  intro h
  have h1 := LaurentPolynomial.T_one_sub_one_dvd_iff.1 h
  rw [lamDifference, eval₂_C, RingHom.id_apply, sub_eq_zero] at h1
  exact lamDifference_ne_zero (by rw [lamDifference, h1, sub_self, map_zero])

/-- The ideal of the relation `(δ - 1) z = λ⁻¹ - λ` over the base. -/
noncomputable def relationIdeal : Ideal (Polynomial UnitsPart) :=
  Ideal.span {Polynomial.C deltaSubOne * Polynomial.X - Polynomial.C lamDifference}

/-- The equation of the generic ring. -/
theorem lam_inv_sub_lam :
    ((lam⁻¹ : GenericRingˣ) : GenericRing) - lam = z * ((delta : GenericRing) - 1) := by
  show mk (MvPolynomial.X 1) - mk (MvPolynomial.X 0) =
    mk (MvPolynomial.X 4) * (mk (MvPolynomial.X 2) - 1)
  rw [← map_one mk, ← map_sub, ← map_sub, ← map_mul]
  exact mk_eq_of_mem (Ideal.subset_span (by simp))

/-- The five indeterminates in the polynomials over the base. -/
noncomputable def images : Fin 5 → Polynomial UnitsPart :=
  ![Polynomial.C (C (T 1)), Polynomial.C (C (T (-1))), Polynomial.C (T 1), Polynomial.C (T (-1)),
    Polynomial.X]

/-- The generic ring as a quotient of polynomials over the base: the map to the quotient. -/
noncomputable def toRelationQuotient : GenericRing →+* Polynomial UnitsPart ⧸ relationIdeal :=
  Ideal.Quotient.lift genericIdeal
    ((Ideal.Quotient.mk relationIdeal).comp
      (MvPolynomial.eval₂Hom (Int.castRingHom _) images))
    (fun p hp => by
      refine RingHom.mem_ker.1 (Ideal.span_le.2 ?_ hp)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply]
      rcases hx with rfl | rfl | rfl
      · simp only [map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_X', images, Matrix.cons_val]
        rw [← map_mul, ← map_mul Polynomial.C, ← map_mul C, ← T_add, add_neg_cancel, T_zero,
          map_one, map_one, map_one, sub_self]
      · simp only [map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_X', images, Matrix.cons_val]
        rw [← map_mul, ← map_mul Polynomial.C, ← T_add, add_neg_cancel, T_zero, map_one,
          map_one, sub_self]
      · rw [Ideal.Quotient.eq_zero_iff_mem]
        simp only [map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_X', images, Matrix.cons_val]
        rw [show Polynomial.C (C (T (-1))) - Polynomial.C (C (T 1)) -
            Polynomial.X * (Polynomial.C (T 1) - 1) =
            -(Polynomial.C deltaSubOne * Polynomial.X - Polynomial.C lamDifference) by
          simp only [deltaSubOne, lamDifference, map_sub, map_one]; ring]
        exact neg_mem (Ideal.subset_span rfl))

/-- The base in the generic ring. -/
noncomputable def ofUnitsPart : UnitsPart →+* GenericRing :=
  eval₂ (eval₂ (Int.castRingHom GenericRing) lam) delta

/-- The inverse map from the quotient. -/
noncomputable def ofRelationQuotient : Polynomial UnitsPart ⧸ relationIdeal →+* GenericRing :=
  Ideal.Quotient.lift relationIdeal (Polynomial.eval₂RingHom ofUnitsPart z) fun p hp => by
    refine RingHom.mem_ker.1 ((Ideal.span_singleton_le_iff_mem _).2 ?_ hp)
    rw [RingHom.mem_ker]
    simp only [deltaSubOne, lamDifference, ofUnitsPart, map_sub, map_mul, map_one,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X, eval₂_C, eval₂_T, zpow_one, zpow_neg]
    rw [lam_inv_sub_lam]
    ring

/-- The two maps compose to the identity of the generic ring. -/
theorem ofRelationQuotient_comp :
    ofRelationQuotient.comp toRelationQuotient = RingHom.id GenericRing := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun k => ?_) fun i => ?_)
  · exact RingHom.congr_fun (RingHom.ext_int
      (((ofRelationQuotient.comp toRelationQuotient).comp (Ideal.Quotient.mk genericIdeal)).comp
        MvPolynomial.C)
      (((RingHom.id GenericRing).comp (Ideal.Quotient.mk genericIdeal)).comp MvPolynomial.C)) k
  · change Polynomial.eval₂ ofUnitsPart z
      (MvPolynomial.eval₂Hom (Int.castRingHom _) images (MvPolynomial.X i)) = mk (MvPolynomial.X i)
    rw [MvPolynomial.eval₂Hom_X']
    fin_cases i <;>
      simp [images, ofUnitsPart] <;>
      rfl

/-- The map to the quotient over the base is injective. -/
theorem toRelationQuotient_injective : Function.Injective toRelationQuotient :=
  Function.LeftInverse.injective (g := ofRelationQuotient) fun x =>
    RingHom.congr_fun ofRelationQuotient_comp x

/-- **The generic ring is a domain.** -/
theorem isDomain : IsDomain GenericRing :=
  haveI : relationIdeal.IsPrime :=
    Polynomial.isPrime_span_C_mul_X_sub_C LaurentPolynomial.prime_T_one_sub_one not_deltaSubOne_dvd
  toRelationQuotient_injective.isDomain _

/-- The element `z` of the generic ring is not zero. -/
theorem z_ne_zero : z ≠ 0 := by
  intro h
  have h1 : toRelationQuotient z = Ideal.Quotient.mk relationIdeal Polynomial.X := by
    simp only [z, toRelationQuotient, mk]
    erw [Ideal.Quotient.lift_mk]
    simp [images]
  rw [h, map_zero] at h1
  exact Polynomial.X_notMem_span_C_mul_X_sub_C LaurentPolynomial.prime_T_one_sub_one
    lamDifference_ne_zero (Ideal.Quotient.eq_zero_iff_mem.1 h1.symm)

end GenericRing

end BWMAlgebra
