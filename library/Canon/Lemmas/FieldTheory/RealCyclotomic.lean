/-
The real cyclotomic numbers: the members of `maxCyclotomicReal`, over the complex numbers and
under homomorphisms to the complex numbers.
-/
import Canon.FieldTheory.MaxCyclotomicReal
import Canon.Lemmas.FieldTheory.RootsOfUnityClosureExamples
import Mathlib.FieldTheory.Extension
import Mathlib.NumberTheory.Real.Irrational

/-!
# Real cyclotomic numbers

Lemmas on the subfield `maxCyclotomicReal k` of the elements of the maximal cyclotomic subfield
`maxCyclotomic k` that the complex conjugation `cyclotomicConj k` fixes.

## Main results

* `RealCyclotomic.mem_iff`: membership in `maxCyclotomicReal k`.
* `RealCyclotomic.map_conj`: in characteristic zero every ring homomorphism from
  `maxCyclotomic k` to `ℂ` turns `cyclotomicConj k` into complex conjugation, and so
  (`RealCyclotomic.im_map_eq_zero`) sends the members of `maxCyclotomicReal k` to real numbers.
* `RealCyclotomic.complex_mem_iff`: the members of `maxCyclotomicReal ℂ` are the real numbers of
  `maxCyclotomic ℂ`; `RealCyclotomic.ofReal_sqrt_two_mem`: the square root of two is one.
* `RealCyclotomic.exists_ringHom_sqrt_two_eq_neg`: `maxCyclotomicReal ℂ` has a ring homomorphism
  to `ℝ` that sends `√2` to `-√2`, so it has more than one embedding into the real numbers.
-/

namespace RealCyclotomic

open Polynomial

section Field

variable {k : Type*} [Field k]

/-- The members of `maxCyclotomicReal k` are the members of `maxCyclotomic k` that
`cyclotomicConj k` fixes. -/
theorem mem_iff {z : k} :
    z ∈ maxCyclotomicReal k ↔
      ∃ h : z ∈ maxCyclotomic k, cyclotomicConj k ⟨z, h⟩ = ⟨z, h⟩ := by
  unfold maxCyclotomicReal
  rw [Subfield.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, hw⟩
  · rintro ⟨h, hz⟩
    exact ⟨⟨z, h⟩, hz, rfl⟩

/-- `maxCyclotomicReal k` is contained in `maxCyclotomic k`. -/
theorem le_maxCyclotomic (k : Type*) [Field k] : maxCyclotomicReal k ≤ maxCyclotomic k :=
  fun _ hz => (mem_iff.1 hz).1

variable [CharZero k]

/-- In characteristic zero `cyclotomicConj k` inverts every root of unity. -/
theorem conj_apply_eq_inv (ζ : maxCyclotomic k) (hζ : ∃ n : ℕ, n ≠ 0 ∧ ζ ^ n = 1) :
    cyclotomicConj k ζ = ζ⁻¹ := by
  have hex : ∃ σ : maxCyclotomic k ≃+* maxCyclotomic k,
      ∀ ζ : maxCyclotomic k, (∃ n : ℕ, n ≠ 0 ∧ ζ ^ n = 1) → σ ζ = ζ⁻¹ :=
    RootsOfUnityClosure.exists_ringEquiv_inv k
  unfold cyclotomicConj
  rw [dif_pos hex]
  exact hex.choose_spec ζ hζ

/-- In characteristic zero every ring homomorphism from `maxCyclotomic k` to `ℂ` turns
`cyclotomicConj k` into complex conjugation. -/
theorem map_conj (ι : maxCyclotomic k →+* ℂ) (z : maxCyclotomic k) :
    ι (cyclotomicConj k z) = (starRingEnd ℂ) (ι z) :=
  RootsOfUnityClosure.map_apply_eq_conj (k := k)
    (cyclotomicConj k : maxCyclotomic k →+* maxCyclotomic k) conj_apply_eq_inv ι z

/-- In characteristic zero every ring homomorphism from `maxCyclotomic k` to `ℂ` sends the
members of `maxCyclotomicReal k` to real numbers. -/
theorem im_map_eq_zero (ι : maxCyclotomic k →+* ℂ) {z : maxCyclotomic k}
    (hz : (z : k) ∈ maxCyclotomicReal k) : (ι z).im = 0 := by
  obtain ⟨h, hfix⟩ := mem_iff.1 hz
  have h1 : (starRingEnd ℂ) (ι z) = ι z := by
    rw [← map_conj, hfix]
  exact Complex.conj_eq_iff_im.1 h1

/-- In characteristic zero a member of `maxCyclotomic k` that some ring homomorphism to `ℂ`
sends to a real number lies in `maxCyclotomicReal k`. -/
theorem mem_of_im_map_eq_zero (ι : maxCyclotomic k →+* ℂ) {z : maxCyclotomic k}
    (hz : (ι z).im = 0) : (z : k) ∈ maxCyclotomicReal k := by
  refine mem_iff.2 ⟨z.2, ι.injective ?_⟩
  rw [map_conj]
  exact Complex.conj_eq_iff_im.2 hz

end Field

/-- The members of `maxCyclotomicReal ℂ` are the real numbers of `maxCyclotomic ℂ`. -/
theorem complex_mem_iff {z : ℂ} :
    z ∈ maxCyclotomicReal ℂ ↔ z ∈ maxCyclotomic ℂ ∧ z.im = 0 := by
  constructor
  · intro hz
    have h : z ∈ maxCyclotomic ℂ := le_maxCyclotomic ℂ hz
    exact ⟨h, im_map_eq_zero (maxCyclotomic ℂ).subtype (z := ⟨z, h⟩) hz⟩
  · rintro ⟨h, hz⟩
    exact mem_of_im_map_eq_zero (maxCyclotomic ℂ).subtype (z := ⟨z, h⟩) hz

/-- The members of `maxCyclotomicReal ℂ` are real numbers. -/
theorem im_eq_zero {z : ℂ} (hz : z ∈ maxCyclotomicReal ℂ) : z.im = 0 :=
  (complex_mem_iff.1 hz).2

/-- A member of `maxCyclotomicReal ℂ` is the complex number of its real part. -/
theorem ofReal_re {z : ℂ} (hz : z ∈ maxCyclotomicReal ℂ) : ((z.re : ℝ) : ℂ) = z :=
  Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (im_eq_zero hz).symm)

/-- The square root of two lies in `maxCyclotomicReal ℂ`. -/
theorem ofReal_sqrt_two_mem : ((Real.sqrt 2 : ℝ) : ℂ) ∈ maxCyclotomicReal ℂ :=
  complex_mem_iff.2 ⟨RootsOfUnityClosure.complex_sqrt_two_mem, Complex.ofReal_im _⟩

/-- The minimal polynomial over `ℚ` of a square root of two in a field of characteristic zero
vanishes at every square root of two of every field of characteristic zero. -/
theorem aeval_minpoly_of_sq_eq_two {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    {x : K} (hx : x ^ 2 = 2) {y : L} (hy : y ^ 2 = 2) : aeval y (minpoly ℚ x) = 0 := by
  have hp : aeval x (X ^ 2 - C 2 : ℚ[X]) = 0 := by
    simp [hx]
  have hint : IsIntegral ℚ x := ⟨X ^ 2 - C 2, monic_X_pow_sub_C 2 (by norm_num), hp⟩
  have hdvd : minpoly ℚ x ∣ X ^ 2 - C 2 := minpoly.dvd ℚ x hp
  have hdeg : 2 ≤ (minpoly ℚ x).natDegree := by
    rw [minpoly.two_le_natDegree_iff hint]
    rintro ⟨q, hq⟩
    have hq2 : q ^ 2 = 2 := by
      have h1 : (algebraMap ℚ K) (q ^ 2) = (algebraMap ℚ K) 2 := by
        rw [map_pow, hq, hx, map_ofNat]
      exact (algebraMap ℚ K).injective h1
    have hirr : Irrational (Real.sqrt 2) := irrational_sqrt_two
    have h2 : ((|q| : ℚ) : ℝ) = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((|q| : ℚ) : ℝ))]
      congr 1
      rw [← Rat.cast_pow, sq_abs, hq2]
      norm_num
    exact hirr ⟨|q|, h2⟩
  have heq : (X ^ 2 - C 2 : ℚ[X]) = minpoly ℚ x :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (monic_X_pow_sub_C (2 : ℚ) (by norm_num : (2 : ℕ) ≠ 0)) hdvd
      (by rw [natDegree_X_pow_sub_C]; exact hdeg)
  rw [← heq]
  simp [hy]

/-- The field `maxCyclotomicReal ℂ` has more than one embedding into the real numbers: some ring
homomorphism from it to `ℝ` sends the square root of two to its opposite.  It is the real part
of a homomorphism from `maxCyclotomic ℂ` to `ℂ` that sends `√2` to `-√2`. -/
theorem exists_ringHom_sqrt_two_eq_neg :
    ∃ ψ : maxCyclotomicReal ℂ →+* ℝ,
      ψ ⟨((Real.sqrt 2 : ℝ) : ℂ), ofReal_sqrt_two_mem⟩ = -Real.sqrt 2 := by
  have halg : Algebra.IsAlgebraic ℚ (maxCyclotomic ℂ) := RootsOfUnityClosure.isAlgebraic_closure ℂ
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  let x : maxCyclotomic ℂ := ⟨((Real.sqrt 2 : ℝ) : ℂ), RootsOfUnityClosure.complex_sqrt_two_mem⟩
  have hx : x ^ 2 = 2 := Subtype.ext hsq
  have hy : (-((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by rw [neg_sq, hsq]
  obtain ⟨τ, hτ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (F := ℚ) (E := maxCyclotomic ℂ) (K := ℂ)
    (fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩)
    (x := x) (y := -((Real.sqrt 2 : ℝ) : ℂ)) (aeval_minpoly_of_sq_eq_two hx hy)
  have him : ∀ z : maxCyclotomicReal ℂ,
      (τ ⟨(z : ℂ), le_maxCyclotomic ℂ z.2⟩).im = 0 := fun z =>
    im_map_eq_zero (τ : maxCyclotomic ℂ →+* ℂ) (z := ⟨(z : ℂ), le_maxCyclotomic ℂ z.2⟩) z.2
  refine ⟨{ toFun := fun z => (τ ⟨(z : ℂ), le_maxCyclotomic ℂ z.2⟩).re
            map_one' := ?_
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_ }, ?_⟩
  · have h1 : (⟨((1 : maxCyclotomicReal ℂ) : ℂ), le_maxCyclotomic ℂ (1 : maxCyclotomicReal ℂ).2⟩ :
        maxCyclotomic ℂ) = 1 := rfl
    rw [h1, map_one, Complex.one_re]
  · intro z w
    have h1 : (⟨((z * w : maxCyclotomicReal ℂ) : ℂ), le_maxCyclotomic ℂ (z * w).2⟩ :
        maxCyclotomic ℂ) = ⟨(z : ℂ), le_maxCyclotomic ℂ z.2⟩ *
          ⟨(w : ℂ), le_maxCyclotomic ℂ w.2⟩ := rfl
    rw [h1, map_mul, Complex.mul_re, him z, zero_mul, sub_zero]
  · have h1 : (⟨((0 : maxCyclotomicReal ℂ) : ℂ), le_maxCyclotomic ℂ (0 : maxCyclotomicReal ℂ).2⟩ :
        maxCyclotomic ℂ) = 0 := rfl
    rw [h1, map_zero, Complex.zero_re]
  · intro z w
    have h1 : (⟨((z + w : maxCyclotomicReal ℂ) : ℂ), le_maxCyclotomic ℂ (z + w).2⟩ :
        maxCyclotomic ℂ) = ⟨(z : ℂ), le_maxCyclotomic ℂ z.2⟩ +
          ⟨(w : ℂ), le_maxCyclotomic ℂ w.2⟩ := rfl
    rw [h1, map_add, Complex.add_re]
  · change (τ x).re = -Real.sqrt 2
    rw [hτ, Complex.neg_re, Complex.ofReal_re]

end RealCyclotomic
