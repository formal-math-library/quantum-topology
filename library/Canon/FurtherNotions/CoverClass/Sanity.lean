/-
Tests for the part of a cover of an invariant line in the virtual normal bundle.
-/
import Canon.Lemmas.FurtherNotions.FixedLocus.Cover

/-!
# Tests for the covers of invariant lines

* The formula of the source for a line in projective space (`coverClass_projectiveSpace`), and the
  covers of a line with the normal bundle `O(-1) ⊕ O(-1)` (`coverClass_conifold`).
* Both ends of the line give the same (`coverClass_reverse`).
* Fixed sections do not count, fixed obstructions give zero (`coverClass_trivial`,
  `coverClass_obstructed`).
* The contribution of an edge divides by the automorphisms of the cover (`coverClass_div`).
-/

namespace FurtherNotions.CoverClass.Sanity

open Finset GromovWitten EdgeWeights

variable {K : Type*} [Field K] {r : ℕ}

/-- **The other end of the line** has the tangent weight `-t`, and the weight of a line bundle of
degree `l` changes by `-l t`. -/
theorem coverClass_reverse (t : K) (a : Fin r → K) (l : Fin r → ℤ) {d : ℕ} (hd : (d : K) ≠ 0) :
    coverClass (-t) (fun i => a i - l i * t) l d = coverClass t a l d := by
  classical
  have h (i : Fin r) (k : ℤ) :
      a i - l i * t - ((l i * d - k : ℤ) : K) * (-t / d) = a i - k * (t / d) := by
    push_cast
    field_simp
    ring
  rw [coverClass_eq_prod, coverClass_eq_prod]
  refine prod_congr rfl fun i _ => congrArg₂ _ ?_ ?_
  · exact (prod_nbij' (l i * d - ·) (l i * d - ·) (by simp only [mem_Ioo]; omega)
      (by simp only [mem_Ioo]; omega) (by simp) (by simp) fun k _ => (h i k).symm).symm
  · rw [prod_filter, prod_filter]
    exact (prod_nbij' (l i * d - ·) (l i * d - ·) (by simp only [mem_Icc]; omega)
      (by simp only [mem_Icc]; omega) (by simp) (by simp) fun k _ => by rw [h]).symm

/-- **The sections of a trivial line bundle** are constant, with one weight.  If this is zero they
do not count. -/
theorem coverClass_trivial [DecidableEq K] (t a : K) (d : ℕ) :
    coverClass t ![a] ![0] d = if a = 0 then 1 else a⁻¹ := by
  rw [coverClass_eq_prod, Fin.prod_univ_one]
  simp [prod_filter]
  split_ifs <;> simp_all

/-- **A fixed obstruction** gives zero: the normal bundle `O(-2) ⊕ O` of a line, where the torus
preserves the two-form that pairs the line with the summand `O(-2)`. -/
theorem coverClass_obstructed (t a : K) : coverClass t ![t, -t, a] ![2, -2, 0] 1 = 0 := by
  classical
  rw [coverClass_eq_prod]
  refine prod_eq_zero (mem_univ 1) (div_eq_zero_iff.2 (.inl (prod_eq_zero (i := -1) ?_ ?_))) <;>
    simp

/-- **The cover of degree `d` of a line in projective space**: the formula of the source for an
edge. -/
theorem coverClass_projectiveSpace [CharZero K] {t : K} (ht : t ≠ 0) (b : Fin r → K) {d : ℕ}
    (hd : d ≠ 0) (hb : ∀ i, ∀ k ≤ d, b i - k * (t / d) ≠ 0) :
    coverClass t (Fin.cons t b) (Fin.cons 2 fun _ => 1) d =
      (-1) ^ d * (d : K) ^ (2 * d) / ((d.factorial : K) ^ 2 * t ^ (2 * d)) *
        ∏ i, ∏ k ∈ range (d + 1), (b i - k * (t / d))⁻¹ := by
  classical
  rw [coverClass, Fin.prod_univ_succ]
  refine congrArg₂ _ ?_ (prod_congr rfl fun i _ => ?_)
  · change LinearMap.det (obstructionAction (t / d) t (2 * d)) /
      movingDet (globalAction (t / d) t (2 * d)) = _
    rw [movingDet_tangent ht hd, det_obstructionAction, Ioo_eq_empty (by omega), prod_empty]
    obtain h | h := neg_one_pow_eq_or K d <;> rw [h] <;> field_simp
  · change LinearMap.det (obstructionAction (t / d) (b i) (1 * d)) /
      movingDet (globalAction (t / d) (b i) (1 * d)) = _
    rw [det_obstructionAction, Ioo_eq_empty (by omega), prod_empty, movingDet_globalAction, one_mul,
      filter_true_of_mem, prod_Icc_int, one_div, prod_inv_distrib]
    · simp
    · intro k hk
      lift k to ℕ using (mem_Icc.1 hk).1
      exact_mod_cast hb i k (by simpa using hk)

/-- It is `d` times the contribution of an edge, which divides out the automorphisms. -/
theorem coverClass_div [Algebra ℚ K] {t : K} (ht : t ≠ 0) (b c : K) {d : ℕ} (hd : d ≠ 0) :
    coverClass t ![t, b, c] ![2, -1, -1] d / d = edgeContribution t b c (-1) (-1) d := by
  have := algebraRat.charZero K
  have h := coverClass_eq_edgeContribution (a := ![t, b, c]) (l := ![2, -1, -1]) ht rfl hd
    fun i hi k hk => by
      have := (mem_Icc.1 hk).1.trans (mem_Icc.1 hk).2
      fin_cases i
      exacts [(hi rfl).elim, absurd this (by simpa using hd), absurd this (by simpa using hd)]
  exact (congrArg (· / (d : K)) h).trans (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hd))

/-- **The cover of degree `d`** of a line with normal bundle `O(-1) ⊕ O(-1)`. -/
theorem coverClass_conifold [CharZero K] {t : K} (ht : t ≠ 0) (b c : K) {d : ℕ} (hd : d ≠ 0) :
    coverClass t ![t, b, c] ![2, -1, -1] d =
      (∏ j ∈ Ico 1 d, (b + j * t / d) * (c + j * t / d)) /
        ((-1) ^ d * (d.factorial : K) ^ 2 * t ^ (2 * d) / (d : K) ^ (2 * d)) := by
  classical
  have h (x : K) : movingDet (globalAction (t / d) x (-1 * d)) = 1 := by
    rw [movingDet_globalAction, Icc_eq_empty (by omega), filter_empty, prod_empty]
  rw [coverClass, Fin.prod_univ_three]
  change LinearMap.det (obstructionAction (t / d) t (2 * d)) /
      movingDet (globalAction (t / d) t (2 * d)) *
    (LinearMap.det (obstructionAction (t / d) b (-1 * d)) /
      movingDet (globalAction (t / d) b (-1 * d))) *
    (LinearMap.det (obstructionAction (t / d) c (-1 * d)) /
      movingDet (globalAction (t / d) c (-1 * d))) = _
  rw [movingDet_tangent ht hd, det_obstructionAction _ t, Ioo_eq_empty (by omega), prod_empty, h, h,
    neg_one_mul, det_tautological, det_tautological, prod_mul_distrib]
  ring

end FurtherNotions.CoverClass.Sanity
