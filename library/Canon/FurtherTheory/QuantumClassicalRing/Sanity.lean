import Canon.FurtherTheory.QuantumClassicalRing
import Canon.RepresentationTheory.QuantumGroup.LusztigForm.Evaluation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for the local ring of the classical limit

The ring is the localisation of `ℂ[q]` at `(q - 1)`: the quotients `p / r` with `r 1 ≠ 0`, local,
with maximal ideal `(q - 1)`; evaluation is the only algebra map with `q ↦ 1`. It is the ring of
functions regular at `1` of `QuantumGroup.regularAt`.
-/

noncomputable section

namespace FurtherTheory.QuantumClassicalRingSanity

open Polynomial

/-- A polynomial in `ℂ(q)`. -/
abbrev poly : ℂ[X] →+* RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ)

/-- The ring is the localisation at `(q - 1)`: exactly the quotients `p / r` with `r 1 ≠ 0`. -/
theorem mem_classicalRing_iff (f : RatFunc ℂ) :
    f ∈ classicalRing ↔ ∃ p r : ℂ[X], r.eval 1 ≠ 0 ∧ f = poly p / poly r := by
  refine ⟨fun (h : Polynomial.eval₂ (RingHom.id ℂ) 1 f.denom ≠ 0) =>
    ⟨f.num, f.denom, by simpa using h, (RatFunc.num_div_denom f).symm⟩, ?_⟩
  rintro ⟨p, r, hr, rfl⟩ h
  have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (RatFunc.denom_div_dvd p r) h
  exact hr (by simpa using this)

/-- Polynomials lie in the ring. -/
theorem poly_mem (p : ℂ[X]) : poly p ∈ classicalRing :=
  (mem_classicalRing_iff _).2 ⟨p, 1, by simp, by simp⟩

/-- `1 / (q - b)` lies in the ring exactly for `b ≠ 1`, so it is neither `ℂ(q)` nor the ring of
Laurent polynomials. -/
theorem inv_sub_mem_iff (b : ℂ) :
    (poly (Polynomial.X - Polynomial.C b))⁻¹ ∈ classicalRing ↔ b ≠ 1 := by
  change Polynomial.eval₂ _ _ (RatFunc.denom _) ≠ 0 ↔ _
  rw [← one_div, ← map_one poly, RatFunc.denom_div _ (Polynomial.X_sub_C_ne_zero b)]
  simp [sub_eq_zero]
  exact ne_comm

/-- The value of a polynomial is its value at `1`. -/
theorem classicalEval_poly (p : ℂ[X]) : classicalEval ⟨poly p, poly_mem p⟩ = p.eval 1 := by
  change RatFunc.eval (RingHom.id ℂ) 1 (poly p) = _
  simp [RatFunc.eval, poly]

/-- The value of a quotient `p / r` is `p 1 / r 1`. -/
theorem classicalEval_div (p r : ℂ[X]) (hr : r.eval 1 ≠ 0) :
    classicalEval ⟨poly p / poly r, (mem_classicalRing_iff _).2 ⟨p, r, hr, rfl⟩⟩ =
      p.eval 1 / r.eval 1 := by
  refine (eq_div_iff hr).2 (((congrArg (classicalEval _ * ·) (classicalEval_poly r).symm).trans
    (map_mul classicalEval _ _).symm).trans
      ((congrArg classicalEval (Subtype.ext ?_)).trans (classicalEval_poly p)))
  rw [Subalgebra.coe_mul, div_mul_cancel₀]
  exact (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).2
    fun h => hr (by simp [h])

/-- The value of `1 / (q - b)` is `1 / (1 - b)`, whenever it is in the ring. -/
theorem classicalEval_inv_sub (b : ℂ)
    (h : (poly (Polynomial.X - Polynomial.C b))⁻¹ ∈ classicalRing) :
    classicalEval ⟨_, h⟩ = (1 - b)⁻¹ := by
  have hb : (Polynomial.X - Polynomial.C b).eval 1 ≠ 0 := by
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.2 ((inv_sub_mem_iff b).1 h).symm
  simpa using classicalEval_div 1 (Polynomial.X - Polynomial.C b) hb

/-- At `q` the value is `1`, and at `1 / (q + 1)` it is `1 / 2`. -/
theorem classicalEval_values :
    classicalEval ⟨poly Polynomial.X, poly_mem _⟩ = 1 ∧
      ∀ h : poly 1 / poly (Polynomial.X + 1) ∈ classicalRing,
        classicalEval ⟨_, h⟩ = 1 / 2 := by
  refine ⟨by rw [classicalEval_poly, eval_X], fun h => ?_⟩
  rw [classicalEval_div 1 (Polynomial.X + 1) (by norm_num)]
  norm_num

/-- A homomorphism of algebras on the ring that sends `q` to `1` is evaluation at `1`. -/
theorem eq_classicalEval (g : classicalRing →ₐ[ℂ] ℂ)
    (hg : g ⟨poly Polynomial.X, poly_mem _⟩ = 1) : g = classicalEval := by
  let P : ℂ[X] →ₐ[ℂ] classicalRing := Polynomial.aeval ⟨poly Polynomial.X, poly_mem _⟩
  have hP : ∀ p, ((P p : classicalRing) : RatFunc ℂ) = poly p := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [P, map_add] at hp hq ⊢
    | monomial n c => simp [P, poly, ← Polynomial.C_mul_X_pow_eq_monomial, RatFunc.algebraMap_eq_C]
  have hpoly : ∀ p, g (P p) = p.eval 1 := fun p => by
    rw [← Polynomial.aeval_algHom_apply, hg, Polynomial.coe_aeval_eq_eval]
  refine AlgHom.ext fun x => ?_
  obtain ⟨p, r, hr, hx⟩ := (mem_classicalRing_iff _).1 x.2
  have hmul : x * P r = P p := Subtype.ext (by
    rw [Subalgebra.coe_mul, hP, hP, hx, div_mul_cancel₀]
    exact (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).2
      fun h => hr (by simp [h]))
  have hval : classicalEval x = p.eval 1 / r.eval 1 := by
    rw [← classicalEval_div p r hr]
    exact congrArg classicalEval (Subtype.ext hx)
  rw [hval, eq_div_iff hr, ← hpoly r, ← map_mul, hmul, hpoly p]

/-- The units are the elements of non-zero value, so the ring is local. -/
theorem isUnit_iff (x : classicalRing) : IsUnit x ↔ classicalEval x ≠ 0 := by
  refine ⟨fun h => (h.map classicalEval).ne_zero, fun h => ?_⟩
  obtain ⟨p, r, hr, hx⟩ := (mem_classicalRing_iff _).1 x.2
  have hval : classicalEval x = p.eval 1 / r.eval 1 := by
    rw [← classicalEval_div p r hr]
    exact congrArg classicalEval (Subtype.ext hx)
  have hp : p.eval 1 ≠ 0 := fun h0 => h (by rw [hval, h0, zero_div])
  refine IsUnit.of_mul_eq_one ⟨_, (mem_classicalRing_iff _).2 ⟨r, p, hp, rfl⟩⟩ (Subtype.ext ?_)
  rw [Subalgebra.coe_mul, hx, Subalgebra.coe_one, div_mul_div_comm, mul_comm]
  refine div_self (mul_ne_zero ?_ ?_) <;>
    exact (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).2
      fun h0 => by simp_all

/-- The ring is Mathlib's localisation of `ℂ[q]` at the prime ideal generated by `q - 1`. -/
theorem isLocalization_atPrime :
    letI := (poly.codRestrict classicalRing poly_mem).toAlgebra
    haveI := (Ideal.span_singleton_prime (X_sub_C_ne_zero (1 : ℂ))).2 (prime_X_sub_C 1)
    IsLocalization.AtPrime classicalRing (Ideal.span {X - C (1 : ℂ)}) := by
  let := (poly.codRestrict classicalRing poly_mem).toAlgebra
  have := (Ideal.span_singleton_prime (X_sub_C_ne_zero (1 : ℂ))).2 (prime_X_sub_C 1)
  have hmem : ∀ r : ℂ[X], r ∈ (Ideal.span {X - C (1 : ℂ)}).primeCompl ↔ r.eval 1 ≠ 0 := fun r =>
    not_congr (Ideal.mem_span_singleton.trans Polynomial.dvd_iff_isRoot)
  refine { map_units := fun r => ?_, surj := fun x => ?_, exists_of_eq := fun {p r} h => ?_ }
  · exact (isUnit_iff _).2 fun h => (hmem r).1 r.2 ((classicalEval_poly r).symm.trans h)
  · obtain ⟨p, r, hr, hx⟩ := (mem_classicalRing_iff _).1 x.2
    refine ⟨(p, ⟨r, (hmem r).2 hr⟩), Subtype.ext ?_⟩
    change (x : RatFunc ℂ) * poly r = poly p
    rw [hx, div_mul_cancel₀]
    exact (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).2
      fun h => hr (by simp [h])
  · exact ⟨1, by rw [IsFractionRing.injective ℂ[X] (RatFunc ℂ) (congrArg Subtype.val h)]⟩

/-- The kernel of evaluation is generated by `q - 1`, so the residue field is `ℂ`. -/
theorem classicalEval_eq_zero_iff (x : classicalRing) :
    classicalEval x = 0 ↔
      ∃ y : classicalRing, x = ⟨poly (Polynomial.X - Polynomial.C 1), poly_mem _⟩ * y := by
  constructor
  · intro h
    obtain ⟨p, r, hr, hx⟩ := (mem_classicalRing_iff _).1 x.2
    have hp : p.eval 1 / r.eval 1 = 0 := (classicalEval_div p r hr).symm.trans
      ((congrArg classicalEval (Subtype.ext hx.symm)).trans h)
    obtain ⟨s, rfl⟩ := Polynomial.dvd_iff_isRoot.2 ((div_eq_zero_iff.1 hp).resolve_right hr)
    refine ⟨⟨_, (mem_classicalRing_iff _).2 ⟨s, r, hr, rfl⟩⟩, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, hx, map_mul, mul_div_assoc]
  · rintro ⟨y, rfl⟩
    rw [map_mul, classicalEval_poly]
    simp

/-- It is the ring of functions regular at `1`, with the same evaluation. -/
theorem eq_regularAt :
    classicalRing = QuantumGroup.regularAt ℂ (1 : ℂ) ∧
      ∀ (f : RatFunc ℂ) (h : f ∈ classicalRing) (h' : f ∈ QuantumGroup.regularAt ℂ (1 : ℂ)),
        classicalEval ⟨f, h⟩ = QuantumGroup.evalAt ℂ 1 ⟨f, h'⟩ :=
  ⟨rfl, fun _ _ _ => rfl⟩

end FurtherTheory.QuantumClassicalRingSanity

end
