/-
The tamed complex structures form a convex set in the coordinate given by the deviation from `i`.
-/
import Canon.Lemmas.FloerAnalysis.Stab.CayleyTransform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Convexity of the tamed structures in the deviation

For a map `μ` anticommuting with `i` that shrinks the norm of a positive form `B` the structure
`(1 + μ) i (1 + μ)⁻¹` is tamed, and a combination with weights of sum at most one of the
deviations of tamed structures is again such a `μ`.  So finitely many tamed structures are
interpolated through tamed structures, compatibly with complex changes of coordinates.

## Main results

* `FloerAnalysis.Scaling.ofDeviation_deviation`: a structure comes back from its deviation.
* `FloerAnalysis.Scaling.combination_lt`: combinations of shrinking deviations shrink.
* `FloerAnalysis.Scaling.ofDeviation_conj`: the structure commutes with changes of coordinates.
-/

noncomputable section

namespace FloerAnalysis
namespace Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The zero deviation gives multiplication by `i`. -/
theorem ofDeviation_zero : ofDeviation (0 : E →L[ℝ] E) = mulI E := by
  simp [ofDeviation]

omit [FiniteDimensional ℝ E] in
/-- The structure of the deviation of `J` is `J`. -/
theorem ofDeviation_deviation {J : E →L[ℝ] E} (hJ : J * J = -1) (hu : IsUnit (J + mulI E)) :
    ofDeviation (deviation J) = J := by
  rw [← one_smul ℝ (deviation J)]; exact scaleToI_one hJ hu

omit [FiniteDimensional ℝ E] in
/-- Passing to the structure of a deviation commutes with conjugation by a unit that commutes with
`i`. -/
theorem ofDeviation_conj (u : (E →L[ℝ] E)ˣ) (hu : (u : E →L[ℝ] E) * mulI E = mulI E * u)
    {μ : E →L[ℝ] E} (hμ : IsUnit (1 + μ)) :
    ofDeviation ((u : E →L[ℝ] E) * μ * (↑u⁻¹ : E →L[ℝ] E)) =
      (u : E →L[ℝ] E) * ofDeviation μ * (↑u⁻¹ : E →L[ℝ] E) := by
  have hone : 1 + (u : E →L[ℝ] E) * μ * (↑u⁻¹ : E →L[ℝ] E) =
      (u : E →L[ℝ] E) * (1 + μ) * (↑u⁻¹ : E →L[ℝ] E) := by
    rw [mul_add, add_mul, mul_one, u.mul_inv]
  rw [ofDeviation, ofDeviation, hone, inverse_conj u hμ]
  conv_lhs => rw [← conj_mulI u hu]
  simp [mul_assoc]

section Form

variable (B : E →L[ℝ] E →L[ℝ] ℝ)

variable (hsymm : ∀ v w, B v w = B w v)

omit [FiniteDimensional ℝ E] in
include hsymm in
/-- For a positive form the value of a pairing is at most the mean of the two norms. -/
theorem two_mul_apply_le (hpos : ∀ v, v ≠ 0 → 0 < B v v) (x y : E) :
    2 * B x y ≤ B x x + B y y := by
  rcases eq_or_ne (x - y) 0 with h | h
  · rw [sub_eq_zero.1 h]; linarith
  · have := hpos _ h
    simp only [map_sub, sub_apply, hsymm y x] at this
    linarith

variable {ι : Type*} (s : Finset ι) {c : ι → ℝ} {μ : ι → E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
include hsymm in
/-- **A combination, with non-negative weights of sum at most one, of maps that shrink the norm of
a positive form shrinks it.** -/
theorem combination_lt (hpos : ∀ v, v ≠ 0 → 0 < B v v) (hc : ∀ k ∈ s, 0 ≤ c k)
    (hsum : ∑ k ∈ s, c k ≤ 1) (hμ : ∀ k ∈ s, ∀ a, a ≠ 0 → B (μ k a) (μ k a) < B a a) {a : E}
    (ha : a ≠ 0) :
    B ((∑ k ∈ s, c k • μ k) a) ((∑ k ∈ s, c k • μ k) a) < B a a := by
  have h0 := hpos a ha
  have e : B ((∑ k ∈ s, c k • μ k) a) ((∑ k ∈ s, c k • μ k) a) =
      ∑ j ∈ s, ∑ k ∈ s, c j * c k * B (μ j a) (μ k a) := by
    simp only [sum_apply, smul_apply, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  set N := ∑ k ∈ s, c k * B (μ k a) (μ k a) with hN
  have hle : ∑ j ∈ s, ∑ k ∈ s, c j * c k * B (μ j a) (μ k a) ≤ (∑ k ∈ s, c k) * N := by
    calc ∑ j ∈ s, ∑ k ∈ s, c j * c k * B (μ j a) (μ k a)
        ≤ ∑ j ∈ s, ∑ k ∈ s,
            c j * c k * ((B (μ j a) (μ j a) + B (μ k a) (μ k a)) / 2) := by
          refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hc j hj) (hc k hk))
          linarith [two_mul_apply_le B hsymm hpos (μ j a) (μ k a)]
      _ = (∑ k ∈ s, c k) * N := by
          have h1 : ∑ j ∈ s, ∑ k ∈ s, c j * c k * (B (μ j a) (μ j a) / 2) =
              (∑ k ∈ s, c k) * N / 2 := by
            rw [hN, Finset.sum_mul_sum, Finset.sum_comm, Finset.sum_div]
            exact Finset.sum_congr rfl fun k _ => by
              rw [Finset.sum_div]
              exact Finset.sum_congr rfl fun j _ => by ring
          have h2 : ∑ j ∈ s, ∑ k ∈ s, c j * c k * (B (μ k a) (μ k a) / 2) =
              (∑ k ∈ s, c k) * N / 2 := by
            rw [hN, Finset.sum_mul_sum, Finset.sum_div]
            exact Finset.sum_congr rfl fun j _ => by
              rw [Finset.sum_div]
              exact Finset.sum_congr rfl fun k _ => by ring
          simp only [add_div, mul_add, Finset.sum_add_distrib, h1, h2]
          ring
  refine hle.trans_lt ?_
  by_cases hzero : ∀ k ∈ s, c k = 0
  · rw [Finset.sum_eq_zero hzero, zero_mul]; exact h0
  push Not at hzero
  obtain ⟨k₀, hk₀, hne⟩ := hzero
  have hC : 0 < ∑ k ∈ s, c k :=
    lt_of_lt_of_le (lt_of_le_of_ne (hc k₀ hk₀) (Ne.symm hne)) (Finset.single_le_sum hc hk₀)
  have hNlt : N < (∑ k ∈ s, c k) * B a a := by
    rw [hN, Finset.sum_mul]
    exact Finset.sum_lt_sum (fun k hk => mul_le_mul_of_nonneg_left (hμ k hk a ha).le (hc k hk))
      ⟨k₀, hk₀, mul_lt_mul_of_pos_left (hμ k₀ hk₀ a ha)
        (lt_of_le_of_ne (hc k₀ hk₀) (Ne.symm hne))⟩
  calc (∑ k ∈ s, c k) * N < (∑ k ∈ s, c k) * ((∑ k ∈ s, c k) * B a a) :=
        mul_lt_mul_of_pos_left hNlt hC
    _ ≤ 1 * (1 * B a a) := by gcongr
    _ = B a a := by ring

omit [FiniteDimensional ℝ E] in
/-- A combination of maps that anticommute with `i` anticommutes with `i`. -/
theorem combination_anticomm (h : ∀ k ∈ s, mulI E * μ k = -(μ k * mulI E)) :
    mulI E * (∑ k ∈ s, c k • μ k) = -((∑ k ∈ s, c k • μ k) * mulI E) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [mul_smul_comm, smul_mul_assoc, h k hk, smul_neg]

end Form

end Scaling
end FloerAnalysis
