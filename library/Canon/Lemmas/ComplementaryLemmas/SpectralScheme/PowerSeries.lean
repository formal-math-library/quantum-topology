import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.FlatComposition
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.PointClass
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The homotopy ring of a ring of power series

The ring `π₀` of the ring spectrum `R⟦q⟧` is the ring of power series in `q` over `π₀R`.

## Main definitions

* `ComplementaryLemmas.SpectralScheme.seriesValue`: the value of a power series at an element `q` of a ring
  that is complete for the powers of `q`.

## Main results

* `ComplementaryLemmas.SpectralScheme.exists_powerSeries_ringEquiv`: the ring `π₀R⟦q⟧`.
-/

open CategoryTheory FurtherNotions FurtherTheory Polynomial
open scoped PowerSeries

noncomputable section

namespace ComplementaryLemmas.SpectralScheme

section Algebra

variable {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (q : B)

/-- The value of a polynomial at `q` is determined modulo `qⁿ` by the coefficients below `n`. -/
theorem mk_eval₂_eq {n : ℕ} {P Q : A[X]} (h : ∀ i < n, P.coeff i = Q.coeff i) :
    Ideal.Quotient.mk (Ideal.span {q} ^ n) (P.eval₂ f q) =
      Ideal.Quotient.mk (Ideal.span {q} ^ n) (Q.eval₂ f q) := by
  rw [Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← eval₂_sub]
  obtain ⟨T, hT⟩ := (X_pow_dvd_iff (f := P - Q)).2 fun i hi => by
    rw [coeff_sub, h i hi, sub_self]
  rw [hT, eval₂_mul, eval₂_X_pow]
  exact dvd_mul_right _ _

/-- The value of a power series at `q`, modulo `qⁿ`. -/
def seriesValueMod (n : ℕ) : A⟦X⟧ →+* B ⧸ Ideal.span {q} ^ n where
  toFun P := Ideal.Quotient.mk _ ((PowerSeries.trunc n P).eval₂ f q)
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {q} ^ n)), ← eval₂_one f q]
    exact mk_eval₂_eq f q fun i hi => by
      rw [PowerSeries.coeff_trunc, if_pos hi, PowerSeries.coeff_one, coeff_one]
  map_mul' P Q := by
    rw [← map_mul, ← eval₂_mul]
    exact mk_eval₂_eq f q fun i hi => by
      rw [PowerSeries.coeff_trunc, if_pos hi, PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc P Q hi,
        ← Polynomial.coe_mul, Polynomial.coeff_coe]
  map_zero' := by rw [map_zero, eval₂_zero, map_zero]
  map_add' P Q := by rw [map_add, eval₂_add, map_add]

theorem factorPow_comp_seriesValueMod {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow (Ideal.span {q}) h).comp (seriesValueMod f q n) =
      seriesValueMod f q m :=
  RingHom.ext fun P => mk_eval₂_eq f q fun i hi => by
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_pos hi, if_pos (hi.trans_le h)]

variable [IsAdicComplete (Ideal.span {q}) B]

/-- The value of a power series at `q`. -/
def seriesValue : A⟦X⟧ →+* B :=
  IsAdicComplete.liftRingHom _ (seriesValueMod f q) (factorPow_comp_seriesValueMod f q)

/-- Modulo `qⁿ` only the terms of degree below `n` count. -/
theorem mk_seriesValue (n : ℕ) (P : A⟦X⟧) :
    Ideal.Quotient.mk (Ideal.span {q} ^ n) (seriesValue f q P) =
      Ideal.Quotient.mk (Ideal.span {q} ^ n) ((PowerSeries.trunc n P).eval₂ f q) :=
  IsAdicComplete.mk_liftRingHom _ _ (factorPow_comp_seriesValueMod f q) n P

/-- The value of a polynomial. -/
theorem seriesValue_coe (P : A[X]) : seriesValue f q (P : A⟦X⟧) = P.eval₂ f q :=
  congrFun (IsHausdorff.funext' (Ideal.span {q}) (f := fun P : A[X] => seriesValue f q P)
    (g := fun P => P.eval₂ f q) fun n P => (mk_seriesValue f q n P).trans
      (mk_eval₂_eq f q fun i hi => by
        rw [PowerSeries.coeff_trunc, if_pos hi, Polynomial.coeff_coe])) P

/-- If each element is a polynomial in `q` modulo `qⁿ`, and a polynomial is divisible by `Xⁿ` if its
value is divisible by `qⁿ`, then the elements are the power series in `q`. -/
theorem bijective_seriesValue (h₁ : ∀ (n : ℕ) (y : B), ∃ P : A[X], q ^ n ∣ y - P.eval₂ f q)
    (h₂ : ∀ (n : ℕ) (P : A[X]), q ^ n ∣ P.eval₂ f q → X ^ n ∣ P) :
    Function.Bijective (seriesValue f q) := by
  have hmk (n : ℕ) (x y : B) : Ideal.Quotient.mk (Ideal.span {q} ^ n) x =
      Ideal.Quotient.mk (Ideal.span {q} ^ n) y ↔ q ^ n ∣ x - y := by
    rw [Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  refine ⟨(injective_iff_map_eq_zero _).2 fun P hP => PowerSeries.ext fun i => ?_, fun y => ?_⟩
  · have h := mk_seriesValue f q (i + 1) P
    rw [hP, eq_comm, hmk, sub_zero] at h
    have h' := X_pow_dvd_iff.1 (h₂ _ _ h) i i.lt_succ_self
    rwa [PowerSeries.coeff_trunc, if_pos i.lt_succ_self] at h'
  · choose P hP using fun n => h₁ n y
    refine ⟨PowerSeries.mk fun i => (P (i + 1)).coeff i, ?_⟩
    refine congrFun (IsHausdorff.funext' (Ideal.span {q}) (f := fun _ : Unit => seriesValue f q _)
      (g := fun _ => y) fun n _ => ?_) ()
    refine (mk_seriesValue f q n _).trans (Eq.trans (mk_eval₂_eq f q (Q := P n) fun i hi => ?_)
      ((hmk n _ _).2 ?_))
    · rw [PowerSeries.coeff_trunc, if_pos hi, PowerSeries.coeff_mk, ← sub_eq_zero, ← coeff_sub]
      refine X_pow_dvd_iff.1 (h₂ (i + 1) _ ?_) i i.lt_succ_self
      rw [eval₂_sub, ← sub_sub_sub_cancel_left _ _ y]
      exact dvd_sub ((pow_dvd_pow q hi).trans (hP n)) (hP (i + 1))
    · rw [← neg_sub]
      exact (dvd_neg (α := B)).2 (hP n)

end Algebra

variable {R : CommutativeRingSpectrum} (D : PowerSeriesRing R)

/-- The class of a power of a point is the power of its class. -/
theorem pointClass_pow {A : CommutativeRingSpectrum} (x : strictPoints.obj A) (n : ℕ) :
    pointClass (x ^ n) = pointClass x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pointClass_one]
  | succ n ih => rw [pow_succ, pow_succ, pointClass_mul, ih]

/-- The sums `∑ aᵢ qⁱ` are the values of polynomials. -/
theorem monoidSum_eq_eval₂ (a : Multiplicative ℕ →₀ HomotopyPiece R.obj 0) :
    monoidSum D.ofBase (powersHom _ D.parameter) 0 a =
      (a.sum fun m x => monomial m.toAdd x).eval₂ (pi0Map D.ofBase) (pointClass D.parameter) := by
  rw [← coe_eval₂RingHom, map_finsuppSum]
  refine Finsupp.sum_congr fun m _ => ?_
  rw [coe_eval₂RingHom, eval₂_monomial, mul_comm]
  exact congrArg (· • _) (pointClass_pow D.parameter m.toAdd)

/-- **The ring `π₀R⟦q⟧`** is the ring of power series in the class of `q` over `π₀R`. -/
theorem exists_powerSeries_ringEquiv :
    ∃ e : (HomotopyPiece R.obj 0)⟦X⟧ ≃+* HomotopyPiece D.ring.obj 0,
      e PowerSeries.X = pointClass D.parameter ∧
      ∀ a, e (PowerSeries.C a) = homotopyPieceMap D.ofBase 0 a := by
  have hq : powersHom _ D.parameter (Multiplicative.ofAdd 1) = D.parameter := pow_one _
  obtain ⟨hc, h⟩ := D.isCompletedMonoidAlgebra 0
  rw [hq] at hc h
  have h₁ (n : ℕ) (y : HomotopyPiece D.ring.obj 0) : ∃ P : (HomotopyPiece R.obj 0)[X],
      pointClass D.parameter ^ n ∣ y - P.eval₂ (pi0Map D.ofBase) (pointClass D.parameter) := by
    obtain ⟨a, z, rfl⟩ := (h n).1 y
    refine ⟨a.sum fun m x => monomial m.toAdd x, z, ?_⟩
    rw [monoidSum_eq_eval₂, add_sub_cancel_left]
    rfl
  have h₂ (n : ℕ) (P : (HomotopyPiece R.obj 0)[X]) (hP : pointClass D.parameter ^ n ∣
      P.eval₂ (pi0Map D.ofBase) (pointClass D.parameter)) : X ^ n ∣ P := by
    obtain ⟨z, hz⟩ := hP
    let a : Multiplicative ℕ →₀ HomotopyPiece R.obj 0 := P.toFinsupp.coeff
    have ha : (a.sum fun m x => monomial m.toAdd x) = P := P.as_sum_support.symm
    refine X_pow_dvd_iff.2 fun i hi => ?_
    by_contra hi'
    obtain ⟨c, hc⟩ := (h n).2 a z (by rw [monoidSum_eq_eval₂, ha]; exact hz)
      (Multiplicative.ofAdd i) (Finsupp.mem_support_iff.2 hi')
    have hi : i = n • 1 + c.toAdd := congrArg Multiplicative.toAdd hc
    rw [smul_eq_mul, mul_one] at hi
    omega
  refine ⟨.ofBijective _ (bijective_seriesValue (pi0Map D.ofBase) (pointClass D.parameter) h₁ h₂),
    ?_, fun a => ?_⟩
  · have := seriesValue_coe (pi0Map D.ofBase) (pointClass D.parameter) X
    rwa [Polynomial.coe_X, eval₂_X] at this
  · have := seriesValue_coe (pi0Map D.ofBase) (pointClass D.parameter) (C a)
    rwa [Polynomial.coe_C, eval₂_C] at this

end ComplementaryLemmas.SpectralScheme
