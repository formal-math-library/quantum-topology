/-
The curve of the figure-eight knot is an A-spectral curve.
-/
import Canon.Lemmas.ComplementaryLemmas.KTwo.FunctionField
import Canon.Lemmas.FurtherNotions.FigureEightComplete

/-!
# The marked point of the curve of the figure-eight knot

## Main result

* `ComplementaryLemmas.isASpectralPoint_figureEight`: with the point of the complete structure marked, the
  curve of the figure-eight knot is an A-spectral curve.
-/

noncomputable section

open Filter Set FurtherTheory.FigureEightCurve
open scoped OnePoint

namespace ComplementaryLemmas

/-- The eigenvalue of the longitude of the figure-eight knot is not a power of that of the meridian
up to a sign: over a number `s ≥ 3` there are two values, inverse to each other, and their sum is
greater than `2`. -/
theorem exists_figureEight_ne (k : ℤ) (n : ℕ) : ∃ p : Surface, meridianSq p = n + 3 ∧
    ∃ m : ℂ, m ^ 2 = meridianSq p ∧ (longitude p * m ^ k) ^ 2 ≠ 1 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (poly (n + 3)) two_pos
  obtain ⟨m, hm⟩ := IsAlgClosed.exists_pow_nat_eq (n + 3 : ℂ) two_pos
  have hs : (n + 3 : ℂ) ≠ 0 := by exact_mod_cast (n + 2).succ_ne_zero
  by_contra! h
  have h1 := h (point (n + 3, w) hw) rfl m hm
  have h2 := h (point (n + 3, -w) ((neg_sq w).trans hw)) rfl m hm
  rw [longitude_point] at h1 h2
  have h3 := longitudeValue_mul_neg (c := (n + 3, w)) hs hw
  have h4 : (longitudeValue (n + 3, w) + longitudeValue (n + 3, -w)) * (n + 3) ^ 2 =
      longitudePoly (n + 3) := by
    simp only [longitudeValue]
    field_simp
    ring
  generalize longitudeValue (n + 3, w) = a at *
  generalize longitudeValue (n + 3, -w) = b at *
  generalize m ^ k = c at *
  obtain ⟨q, hq, h5⟩ : ∃ q : ℕ, q ≠ 0 ∧ longitudePoly (n + 3) = (2 * (n + 3) ^ 2 + q : ℕ) := by
    refine ⟨n ^ 4 + 11 * n ^ 3 + 41 * n ^ 2 + 56 * n + 16, by positivity, ?_⟩
    rw [longitudePoly]
    push_cast
    ring
  have hc : c ^ 2 ≠ 0 := fun hc => by simp [mul_pow, hc] at h1
  have h6 : a ^ 2 = b ^ 2 := mul_right_cancel₀ hc (by rw [← mul_pow, ← mul_pow, h1, h2])
  have h7 : (a ^ 2 - 1) * (a ^ 2 + 1) = 0 := by
    linear_combination a ^ 2 * h6 + (a * b + 1) * h3
  rw [h5] at h4
  rcases mul_eq_zero.1 h7 with h8 | h8
  · have h9 : ((2 * (n + 3) ^ 2 + q : ℕ) : ℂ) ^ 2 = (2 * (n + 3) ^ 2) ^ 2 := by
      rw [← h4]
      linear_combination (n + 3 : ℂ) ^ 4 * (2 * h8 + 2 * h3 - h6)
    have h10 : (2 * (n + 3) ^ 2 + q) ^ 2 = (2 * (n + 3) ^ 2) ^ 2 := by exact_mod_cast h9
    exact hq (left_eq_add.1 (Nat.pow_left_injective two_ne_zero h10).symm)
  · have h9 : ((2 * (n + 3) ^ 2 + q : ℕ) : ℂ) ^ 2 = 0 := by
      rw [← h4]
      linear_combination (n + 3 : ℂ) ^ 4 * (2 * h8 + 2 * h3 - h6)
    exact hq (Nat.add_eq_zero_iff.1 (Nat.cast_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h9))).2

/-- The symbol of the two eigenvalues is zero in the function field. -/
theorem exists_symbol_eq_zero_figureEight :
    ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F) (a b : Fˣ),
      IsFunctionField meridianSq longitude a b ∧ KTwo.symbol a b = 0 := by
  have := FurtherNotions.FigureEightComplete.riemannSurface
  choose f hf _ using exists_figureEight_ne 0
  have hf' : Function.Injective f := fun n m h => by
    have h1 : (n + 3 : ℂ) = m + 3 := by rw [← hf n, ← hf m, h]
    exact_mod_cast add_right_cancel h1
  have : Infinite Surface := .of_injective f hf'
  have h1 : {p | meridianSq p ≠ 0}.Infinite := infinite_of_injective_forall_mem hf' fun n => by
    rw [mem_ofPred_eq, hf]
    exact_mod_cast (n + 2).succ_ne_zero
  have h2 : {p | longitude p ≠ 0}ᶜ.Finite := by
    refine eventually_finite_ne_zero.mono fun p hp h => ?_
    have h3 := aPolynomial_eq_zero hp.1 hp.2
    rw [h, zero_mul, zero_pow two_ne_zero, zero_mul, add_zero, add_zero] at h3
    exact pow_ne_zero 2 hp.2 h3
  have h3 : {p | longitude p ≠ 0}.Infinite := by
    rw [← compl_compl {p | longitude p ≠ 0}]
    exact h2.infinite_compl
  obtain ⟨F, _, _, a, b, h⟩ := exists_isFunctionField
    (fun p _ => (meromorphicNFAt_meridianSq p).meromorphicAt)
    (fun p _ => (meromorphicNFAt_longitude p).meromorphicAt) h1 h3
  refine ⟨F, inferInstance, inferInstance, a, b, h,
    KTwo.symbol_eq_zero_of_figureEight (fun h4 => ?_) ?_⟩
  · have h5 := (h.2 (.X 0 ^ 2 - 1)).1 (by simp [h4])
    refine infinite_of_injective_forall_mem hf' (fun n => ?_) h5
    rw [mem_ofPred_eq, map_sub, map_pow, map_one, MvPolynomial.eval_X, Matrix.cons_val_zero, hf]
    intro h6
    have h7 : (((n + 3) ^ 2 : ℕ) : ℂ) = (1 : ℕ) := by
      push_cast
      linear_combination h6
    have h8 := Nat.pow_eq_one.1 (Nat.cast_injective h7)
    omega
  · have h5 := (h.2 (.X 0 ^ 2 + .X 1 * (-1 + .X 0 + 2 * .X 0 ^ 2 + .X 0 ^ 3 - .X 0 ^ 4) +
      .X 1 ^ 2 * .X 0 ^ 2)).2 (eventually_finite_ne_zero.mono fun p hp =>
        by simpa using aPolynomial_eq_zero hp.1 hp.2)
    simpa using h5

/-- With the point of the complete structure marked, the curve of the figure-eight knot is an
A-spectral curve. -/
theorem isASpectralPoint_figureEight : IsASpectralPoint meridianSq longitude 2 complete := by
  refine ⟨⟨1, by rw [complete, meridianSq_point, one_pow], one_pow 2⟩,
    by rw [longitude_complete]; norm_num, fun k => ?_, ?_⟩
  · choose f hf hf' using exists_figureEight_ne k
    refine infinite_of_injective_forall_mem (f := f) (fun n m h => ?_) hf'
    have h1 : (n + 3 : ℂ) = m + 3 := by rw [← hf n, ← hf m, h]
    exact_mod_cast add_right_cancel h1
  · obtain ⟨F, h1, h2, a, b, h, h0⟩ := exists_symbol_eq_zero_figureEight
    exact ⟨F, h1, h2, a, b, h, h0 ▸ .zero⟩

end ComplementaryLemmas

end
