import Canon.Lemmas.QuantumGroup.QuantumAffine.FieldRational
import Canon.Lemmas.StatementNotions.MeromorphicTensor.ContourTerm
import Canon.Lemmas.StatementNotions.MeromorphicTensor.LoopTensor.Kernel

/-!
# Series over the diagonals of double sequences

Let `p` and `r` be coprime polynomials, and let `b` be a double sequence with the recurrence `p` in
the first variable and `r` in the second.  The combination of shifts that inverts the difference of
the unit shifts on such sequences gives the values of the rational functions whose expansions at
infinity have the terms of `b` on the diagonals as coefficients.

## Main results

* `Checks.DiagonalSeries.value_eq_of_recursion`
* `Checks.DiagonalSeries.value_diagonal`
-/

noncomputable section

open Polynomial Finset LinearRecurrence
open QuantumGroup.GTL QuantumGroup.QuantumAffine StatementNotions.MeromorphicTensor

namespace Checks.DiagonalSeries

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {ζ : ℂ} {g : ℂ[X]}

/-- **The value of a rational series by a recursion.** -/
theorem value_eq_of_recursion {c R : ℕ → M} (hR : ∀ n, R (n + 1) = ζ • R n - c n)
    (hg : IsGeneratingPoly g R) (hζ : g.eval ζ ≠ 0) : RationalSeries.value c ζ = R 0 := by
  have hev : ∀ f, evalSeq c f = ζ • evalSeq R f - evalSeq R (X * f) := fun f => by
    induction f using Polynomial.induction_on' with
    | add f h hf hh =>
      rw [mul_add, map_add, map_add, map_add, hf, hh, smul_add]
      abel
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ', ← smul_eq_C_mul, ← smul_eq_C_mul,
        map_smul, map_smul, map_smul, evalSeq_X_pow, evalSeq_X_pow, evalSeq_X_pow, hR]
      module
  have hgc : IsGeneratingPoly g c := isGeneratingPoly_iff.2 fun h => by
    rw [hev, isGeneratingPoly_iff.1 hg, ← mul_assoc, isGeneratingPoly_iff.1 hg, smul_zero, sub_zero]
  have hsum : ∀ k, ∑ r ∈ range k, ζ ^ (k - 1 - r) • c r = ζ ^ k • R 0 - R k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, hR, pow_succ', mul_smul, ← sub_add, ← smul_sub, ← ih, smul_sum]
      congr 1
      · refine sum_congr rfl fun r hr => ?_
        rw [mem_range] at hr
        rw [smul_smul, ← pow_succ', show k + 1 - 1 - r = k - 1 - r + 1 by omega]
      · simp
  have key := eval_smul_value hgc hζ
  simp only [RationalSeries.numerator, hsum, smul_sub, smul_smul] at key
  have h0 := isGeneratingPoly_iff.1 hg 1
  rw [one_mul, evalSeq_apply, starProd] at h0
  unfold Polynomial.sum at h0 key
  rw [sum_sub_distrib, h0, ← sum_smul, sub_zero] at key
  rw [eval_eq_sum] at key hζ
  exact smul_right_injective M hζ key

/-- Scaling the variable of a polynomial scales the terms of the sequence. -/
theorem evalSeq_pow_smul (ζ : ℂ) (c : ℕ → M) (f : ℂ[X]) :
    evalSeq (fun n => ζ ^ n • c n) f = evalSeq c (f.comp (C ζ * X)) := by
  induction f using Polynomial.induction_on' with
  | add f h hf hh => rw [map_add, add_comp, map_add, hf, hh]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, smul_comp, X_pow_comp, mul_pow, ← map_pow,
      ← smul_eq_C_mul, map_smul, map_smul, map_smul, evalSeq_X_pow, evalSeq_X_pow]

/-- Linear combinations of sequences with a recurrence have it. -/
theorem isGeneratingPoly_sum {ι : Type*} (s : Finset ι) (a : ι → ℂ) {c : ι → ℕ → M}
    (h : ∀ i ∈ s, IsGeneratingPoly g (c i)) : IsGeneratingPoly g fun n => ∑ i ∈ s, a i • c i n :=
  isGeneratingPoly_iff.2 fun f => by
    simp only [evalSeq_apply, starProd, Polynomial.sum, smul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    have := isGeneratingPoly_iff.1 (h i hi) f
    simp only [evalSeq_apply, starProd, Polynomial.sum] at this
    simp only [smul_comm _ (a i), ← smul_sum, this, smul_zero]

section Diagonal

variable {p r : ℂ[X]} (K : ShiftKernel p r) {b : ℤ → ℤ → M}
  (hp : ∀ m n, IsGeneratingPoly p fun i : ℕ => b (m + i) n)
  (hr : ∀ m n, IsGeneratingPoly r fun j : ℕ => b m (n + j))
include K hp hr

/-- A recurrence of the diagonals stays one when its factors `X - 1` are left out. -/
theorem exists_eval_one_ne_zero (hg0 : g ≠ 0)
    (hg : ∀ m n, IsGeneratingPoly g fun N : ℕ => b (m - N) (n + N)) :
    ∃ g' : ℂ[X], g'.eval 1 ≠ 0 ∧ ∀ m n, IsGeneratingPoly g' fun N : ℕ => b (m - N) (n + N) := by
  obtain ⟨f, hf, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hg0 1
  refine ⟨f, fun h => hnd (dvd_iff_isRoot.2 h), ?_⟩
  generalize g.rootMultiplicity 1 = k at hf
  rw [hf] at hg
  clear hf hg0 hnd
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    refine ih fun m n => ?_
    set h := (X - C 1) ^ k * f with hh
    set w : ℤ → ℤ → M := fun m n => evalSeq (fun N : ℕ => b (m - N) (n + N)) h with hw
    have hX : ∀ m n (u : ℂ[X]), evalSeq (fun N : ℕ => b (m - N) (n + N)) (X * u) =
        evalSeq (fun N : ℕ => b (m - 1 - N) (n + 1 + N)) u := fun m n u => by
      rw [← pow_one X, evalSeq_X_pow_mul]
      congr 2
      funext N
      push_cast
      rw [sub_sub, add_assoc]
    have hw1 : ∀ m n, w (m - 1) (n + 1) = w m n := fun m n => by
      have := isGeneratingPoly_iff.1 (hg m n) 1
      rw [one_mul, pow_succ', mul_assoc, ← hh, sub_mul, map_sub, hX, map_one, one_mul,
        sub_eq_zero] at this
      exact this
    have hwb : ∀ m n, w m n = ∑ j ∈ h.support, h.coeff j • b (m - j) (n + j) := fun m n => rfl
    have hw0 : ∀ m n, w m n = 0 := fun m n => by
      rw [← K.sum_sub (b := w) (fun m n => ?_) (fun m n => ?_) m n, sub_eq_zero]
      · refine sum_congr rfl fun t _ => ?_
        rw [← hw1 (m + 1 + K.fst t)]
        congr 2 <;> ring
      · simp only [hwb, add_sub_right_comm m]
        exact isGeneratingPoly_sum _ _ fun j _ => hp _ _
      · refine isGeneratingPoly_sum _ _ fun j _ => ?_
        simpa only [add_right_comm n (j : ℤ)] using hr (m - j) (n + j)
    intro i
    rw [← evalSeq_apply, evalSeq_X_pow_mul]
    refine (congrArg (fun c => evalSeq c h) (funext fun N => ?_)).trans (hw0 (m - i) (n + i))
    push_cast
    rw [sub_sub, add_assoc]

/-- **The values of the series over the diagonals.** -/
theorem value_diagonal (hg0 : g ≠ 0)
    (hg : ∀ m n, IsGeneratingPoly g fun N : ℕ => b (m - N) (n + N)) (hζ : ζ ≠ 0) (m n : ℤ) :
    RationalSeries.value (fun N : ℕ => ζ ^ (N + 1) • b (m - N) (n + N)) ζ = -K.sum b (m + 1) n := by
  obtain ⟨f, hf1, hf⟩ := exists_eval_one_ne_zero K hp hr hg0 hg
  have hc : IsGeneratingPoly f fun N : ℕ => -K.sum b (m + 1 - N) (n + N) := by
    refine isGeneratingPoly_map (isGeneratingPoly_sum _ _ fun t _ => ?_) (-LinearMap.id)
    simpa only [add_right_comm n (K.snd t : ℤ), add_sub_right_comm] using
      hf (m + 1 + K.fst t) (n + K.snd t)
  refine (value_eq_of_recursion (R := fun N : ℕ => ζ ^ N • -K.sum b (m + 1 - N) (n + N))
    (g := f.comp (C ζ⁻¹ * X)) (fun N => ?_) (isGeneratingPoly_iff.2 fun u => ?_)
    (by simpa [eval_comp, hζ] using hf1)).trans (by simp)
  · rw [← K.sum_sub hp hr (m - N) (n + N)]
    push_cast
    rw [show m + 1 - (N + 1 : ℤ) = m - N by ring, show m - N + 1 = m + 1 - (N : ℤ) by ring,
      show n + (N + 1 : ℤ) = n + N + 1 by ring]
    module
  · rw [evalSeq_pow_smul, mul_comp, comp_assoc]
    simpa [← mul_assoc, ← C_mul, hζ] using isGeneratingPoly_iff.1 hc (u.comp (C ζ * X))

end Diagonal

end Checks.DiagonalSeries
