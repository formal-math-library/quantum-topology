import Canon.NumberTheory.GaloisRepresentation.WeilDeligne.WeilNumber
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Weil numbers in the sense of Fontaine and Ouyang

## Main results

* `ComplementaryLemmas.FontaineOuyang.isWeilNumber_algebraMap_iff`: the notion does not depend on the
  field that contains the number.
* `ComplementaryLemmas.FontaineOuyang.IsWeilNumber.zpow_mul`: the multiples by powers of `q`.
* `ComplementaryLemmas.FontaineOuyang.not_isWeilNumber_threeFourFifths`: the number `(3 + 4 i) / 5` has
  absolute value one in every embedding, but it is no Weil number relative to the field with two
  elements.
-/

open Polynomial

namespace ComplementaryLemmas.FontaineOuyang

section Field

variable {K : Type*} [Field K] [CharZero K] {q : ℕ} {w : ℤ} {α : K}

/-- If all complex roots of a polynomial over `ℚ` with root `α` have absolute value `q ^ (w / 2)`,
then so have all conjugates of `α`. -/
theorem isWeilNumber_of_aeval_eq_zero {P : ℚ[X]} (hP : P ≠ 0) (hα : aeval α P = 0)
    (h : ∀ β : ℂ, aeval β P = 0 → ‖β‖ = (q : ℝ) ^ ((w : ℝ) / 2)) : _root_.IsWeilNumber q w α := by
  refine ⟨⟨P, hP, hα⟩, fun β hβ ↦ h β ?_⟩
  obtain ⟨Q, hQ⟩ := minpoly.dvd ℚ α hα
  rw [hQ, map_mul, hβ, zero_mul]

/-- The conjugates of `qⁱ α` have the absolute values of the conjugates of `α`, times `qⁱ`. -/
theorem isWeilNumber_root_zpow_mul (hq : 0 < q) (h : _root_.IsWeilNumber q w α) (i : ℤ) :
    _root_.IsWeilNumber q (w + 2 * i) ((q : K) ^ i * α) := by
  have hq' : (q : ℚ) ^ i ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.2 hq.ne')
  have hqK : (q : K) ^ i ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.2 hq.ne')
  refine isWeilNumber_of_aeval_eq_zero (P := (minpoly ℚ α).comp (C ((q : ℚ) ^ i)⁻¹ * X)) ?_ ?_
    fun β hβ ↦ ?_
  · refine fun h0 ↦ minpoly.ne_zero h.1.isIntegral ?_
    have := congrArg (fun P : ℚ[X] ↦ P.comp (C ((q : ℚ) ^ i) * X)) h0
    simpa [comp_assoc, ← mul_assoc, ← C_mul, hq'] using this
  · have : aeval ((q : K) ^ i * α) (C ((q : ℚ) ^ i)⁻¹ * X) = α := by
      simp [inv_mul_cancel_left₀ hqK]
    rw [aeval_comp, this, minpoly.aeval]
  · rw [aeval_comp] at hβ
    have h1 := h.2 _ hβ
    rw [show aeval β (C ((q : ℚ) ^ i)⁻¹ * X) = ((q : ℂ) ^ i)⁻¹ * β by simp, norm_mul, norm_inv,
      norm_zpow, Complex.norm_natCast,
      inv_mul_eq_iff_eq_mul₀ (zpow_ne_zero _ (Nat.cast_ne_zero.2 hq.ne'))] at h1
    rw [h1, ← Real.rpow_intCast, ← Real.rpow_add (Nat.cast_pos.2 hq)]
    congr 1
    push_cast
    ring

/-- If `α` is a Weil number of weight `w` relative to a field with `q` elements, then `qⁱ α` is one
of weight `w + 2 i`, for every integer `i`. -/
theorem IsWeilNumber.zpow_mul (hq : 0 < q) (h : IsWeilNumber q w α) (i : ℤ) :
    IsWeilNumber q (w + 2 * i) ((q : K) ^ i * α) := by
  obtain ⟨n, hn⟩ := h.exists_isIntegral
  refine ⟨⟨n + i.natAbs, ?_⟩, isWeilNumber_root_zpow_mul hq h.isWeilNumber i⟩
  have hq' : (q : K) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  have h0 : 0 ≤ (i.natAbs : ℤ) + i := by omega
  have : (q : K) ^ (n + i.natAbs) * ((q : K) ^ i * α) =
      (q : K) ^ ((i.natAbs : ℤ) + i).toNat * ((q : K) ^ n * α) := by
    rw [← zpow_natCast (q : K) (Int.toNat _), Int.toNat_of_nonneg h0, zpow_add₀ hq', zpow_natCast,
      pow_add]
    ring
  rw [this]
  exact ((isIntegral_natCast (R := ℤ) (B := K) q).pow _).mul hn

/-- The number one is a Weil number of weight zero relative to every finite field. -/
theorem isWeilNumber_one (q : ℕ) : IsWeilNumber q 0 (1 : K) :=
  ⟨⟨0, by simpa using isIntegral_one⟩, isWeilNumber_of_aeval_eq_zero (P := X - C 1)
    (X_sub_C_ne_zero 1) (by simp) fun β hβ ↦ by
      rw [map_sub, aeval_X, aeval_C, map_one, sub_eq_zero] at hβ
      simp [hβ]⟩

/-- The powers of `q` are Weil numbers of even weight. -/
theorem isWeilNumber_zpow (hq : 0 < q) (i : ℤ) : IsWeilNumber q (2 * i) ((q : K) ^ i) := by
  simpa using (isWeilNumber_one (K := K) q).zpow_mul hq i

/-- Whether a number is a Weil number does not depend on the field that contains it. -/
theorem isWeilNumber_algebraMap_iff {L : Type*} [Field L] [CharZero L] [Algebra K L] :
    IsWeilNumber q w (algebraMap K L α) ↔ IsWeilNumber q w α := by
  have h1 (i : ℕ) : IsIntegral ℤ ((q : L) ^ i * algebraMap K L α) ↔
      IsIntegral ℤ ((q : K) ^ i * α) := by
    rw [← isIntegral_algebraMap_iff (B := L) (algebraMap K L).injective, map_mul, map_pow,
      map_natCast]
  have h2 : _root_.IsWeilNumber q w (algebraMap K L α) ↔ _root_.IsWeilNumber q w α := by
    rw [_root_.IsWeilNumber, _root_.IsWeilNumber, minpoly.algebraMap_eq (algebraMap K L).injective,
      isAlgebraic_algebraMap_iff (algebraMap K L).injective]
  exact ⟨fun h ↦ ⟨h.1.imp fun i ↦ (h1 i).1, h2.1 h.2⟩, fun h ↦ ⟨h.1.imp fun i ↦ (h1 i).2, h2.2 h.2⟩⟩

/-- A rational number is an algebraic integer only if it is an integer. -/
theorem exists_intCast_eq_of_isIntegral {r : ℚ} (h : IsIntegral ℤ (algebraMap ℚ K r)) :
    ∃ n : ℤ, (n : ℚ) = r :=
  IsIntegrallyClosed.isIntegral_iff.1
    ((isIntegral_algebraMap_iff (algebraMap ℚ K).injective).1 h)

end Field

/-- The complex number `(3 + 4 i) / 5`. -/
noncomputable def threeFourFifths : ℂ := (3 + 4 * Complex.I) / 5

theorem threeFourFifths_ne_zero : threeFourFifths ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [threeFourFifths] at this

/-- All conjugates of `(3 + 4 i) / 5` have absolute value one. -/
theorem isWeilNumber_root_threeFourFifths (q : ℕ) : _root_.IsWeilNumber q 0 threeFourFifths := by
  refine isWeilNumber_of_aeval_eq_zero (P := X ^ 2 - C (6 / 5) * X + C 1) (fun h ↦ ?_) ?_ ?_
  · simpa using congrArg (eval 0) h
  · have : threeFourFifths ^ 2 - 6 / 5 * threeFourFifths + 1 = 0 := by
      rw [threeFourFifths]
      linear_combination 16 / 25 * Complex.I_sq
    simpa using this
  · intro β hβ
    replace hβ : β ^ 2 - 6 / 5 * β + 1 = 0 := by simpa using hβ
    have h1 : (β - 3 / 5) ^ 2 = (4 / 5 * Complex.I) ^ 2 := by
      linear_combination hβ - 16 / 25 * Complex.I_sq
    have h2 : ‖β‖ ^ 2 = 1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
      all_goals
        rw [sub_eq_iff_eq_add.1 h, Complex.sq_norm, Complex.normSq_apply]
        simp
        norm_num
    simp [(pow_eq_one_iff_of_nonneg (norm_nonneg β) two_ne_zero).1 h2]

/-- No multiple of `(3 + 4 i) / 5` by a power of two is an algebraic integer: it is no Weil number
relative to the field with two elements. -/
theorem not_isWeilNumber_threeFourFifths (w : ℤ) : ¬ IsWeilNumber 2 w threeFourFifths := by
  rintro ⟨⟨i, hi⟩, -⟩
  have h1 := hi.add (hi.map (starRingEnd ℂ).toIntAlgHom)
  have h2 : (2 : ℂ) ^ i * threeFourFifths + (starRingEnd ℂ).toIntAlgHom (2 ^ i * threeFourFifths) =
      algebraMap ℚ ℂ (2 ^ i * 6 / 5) := by
    simp [threeFourFifths, map_div₀, map_ofNat (starRingEnd ℂ)]
    ring
  obtain ⟨n, hn⟩ := exists_intCast_eq_of_isIntegral (K := ℂ) (r := 2 ^ i * 6 / 5) (by
    rw [← h2]; simpa using h1)
  have h3 : n * 5 = 2 ^ i * 6 := by
    exact_mod_cast (by rw [hn]; ring : (n : ℚ) * 5 = 2 ^ i * 6)
  have h4 : (5 : ℤ) ∣ 2 ^ i * 6 := ⟨n, by rw [← h3]; ring⟩
  have h5 : IsCoprime (5 : ℤ) (2 ^ i) := IsCoprime.pow_right ⟨1, -2, by norm_num⟩
  have h6 := h5.dvd_of_dvd_mul_left h4
  omega

end ComplementaryLemmas.FontaineOuyang
