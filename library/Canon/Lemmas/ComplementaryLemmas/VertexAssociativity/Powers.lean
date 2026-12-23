/-
The coefficients of a convergent sum of complex powers are determined by its values.
-/
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Sums of complex powers

The exponents of the sums below lie in finitely many translates of the natural numbers. Such a sum
is zero for all small positive arguments only if all its coefficients are zero.

## Main results

* `ComplementaryLemmas.VertexAssociativity.eq_zero_of_hasSum_cpow`: uniqueness of the coefficients.
-/

open Complex Filter Set Topology

noncomputable section

namespace ComplementaryLemmas.VertexAssociativity

/-- A finite sum of oscillating exponentials tends to zero only if its coefficients are zero. -/
theorem eq_zero_of_tendsto_sum_exp {ρ : ℝ} (P : Finset ℂ) (hP : ∀ p ∈ P, p.re = ρ) (c : ℂ → ℂ)
    (h : Tendsto (fun s : ℝ => ∑ p ∈ P, c p * exp (s * (ρ - p))) atTop (𝓝 0)) :
    ∀ p ∈ P, c p = 0 := by
  classical
  induction P using Finset.induction_on generalizing c with
  | empty => simp
  | insert ν P hν ih =>
    have h1 : ∀ p ∈ P, c p = 0 := by
      intro p hp
      have hne : p - ν ≠ 0 := sub_ne_zero.2 (ne_of_mem_of_not_mem hp hν)
      have hre : (p - ν).re = 0 := by
        rw [sub_re, hP p (Finset.mem_insert_of_mem hp), hP ν (Finset.mem_insert_self _ _), sub_self]
      have him : (p - ν).im ≠ 0 := fun h => hne (Complex.ext hre h)
      let δ : ℝ := Real.pi / (p - ν).im
      have h2 := ih (fun q hq => hP q (Finset.mem_insert_of_mem hq))
        (fun q => c q * (exp (δ * (ρ - q)) - exp (δ * (ρ - ν)))) (by
          have h3 := (h.comp (tendsto_atTop_add_const_right atTop δ tendsto_id)).sub
            (h.const_mul (exp (δ * (ρ - ν))))
          rw [mul_zero, sub_zero] at h3
          refine h3.congr fun s => ?_
          simp only [Function.comp_apply, id_eq, Finset.sum_insert hν, mul_add, Finset.mul_sum]
          have h4 (q : ℂ) :
              exp ((s + δ : ℝ) * (ρ - q)) = exp (s * (ρ - q)) * exp (δ * (ρ - q)) := by
            rw [← exp_add]
            congr 1
            push_cast
            ring
          simp only [h4]
          rw [add_sub_add_comm, show c ν * (exp (s * (ρ - ν)) * exp (δ * (ρ - ν))) -
            exp (δ * (ρ - ν)) * (c ν * exp (s * (ρ - ν))) = 0 by ring, zero_add,
            ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun q _ => by ring) p hp
      refine (mul_eq_zero.1 h2).resolve_right ?_
      have h5 : (δ : ℂ) * (ρ - p) = δ * (ρ - ν) - Real.pi * I := by
        have : (p - ν : ℂ) = (p - ν).im * I := by
          conv_lhs => rw [← re_add_im (p - ν), hre]
          simp
        have h6 : (δ : ℂ) * (p - ν) = Real.pi * I := by
          rw [this, ← mul_assoc, ← ofReal_mul, div_mul_cancel₀ _ him]
        linear_combination -h6
      rw [h5, exp_sub, exp_pi_mul_I, div_neg, div_one, ← neg_add', neg_eq_zero, ← two_mul]
      exact mul_ne_zero two_ne_zero (exp_ne_zero _)
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · have h2 : Tendsto (fun _ : ℝ => ‖c p‖) atTop (𝓝 ‖(0 : ℂ)‖) := h.norm.congr fun s => by
        rw [Finset.sum_insert hν, Finset.sum_eq_zero fun q hq => by rw [h1 q hq, zero_mul],
          add_zero, norm_mul, norm_exp, re_ofReal_mul, sub_re, ofReal_re,
          hP p (Finset.mem_insert_self _ _), sub_self, mul_zero, Real.exp_zero, mul_one]
      rw [norm_zero] at h2
      exact norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h2)
    · exact h1 p hp

/-- **Uniqueness of the coefficients** of a sum of complex powers. -/
theorem eq_zero_of_hasSum_cpow {c : ℂ → ℂ} {T : Finset ℂ}
    (hc : ∀ p, c p ≠ 0 → ∃ a ∈ T, ∃ n : ℕ, p = a + n)
    (h : ∀ t : ℝ, 0 < t → t < 1 → HasSum (fun p => c p * (t : ℂ) ^ p) 0) (p : ℂ) : c p = 0 := by
  classical
  by_contra h0
  -- the exponents with a given bound on the real part are finite in number
  have hfin (B : ℝ) : {q | c q ≠ 0 ∧ q.re ≤ B}.Finite := by
    refine (T.finite_toSet.biUnion fun a _ =>
      ((Finset.range (⌊B - a.re⌋₊ + 1)).finite_toSet.image fun n : ℕ => a + n)).subset ?_
    rintro q ⟨hq, hB⟩
    obtain ⟨a, ha, n, rfl⟩ := hc q hq
    refine mem_biUnion ha ⟨n, ?_, rfl⟩
    rw [Finset.coe_range, mem_Iio, Nat.lt_succ_iff]
    exact Nat.le_floor (by simpa [le_sub_iff_add_le, add_comm] using hB)
  -- an exponent with the smallest real part
  obtain ⟨q, ⟨hq, -⟩, hmin⟩ := exists_min_image _ re (hfin p.re) ⟨p, h0, le_rfl⟩
  have hmin' : ∀ r, c r ≠ 0 → q.re ≤ r.re := fun r hr => by
    rcases le_total r.re p.re with h | h
    · exact hmin r ⟨hr, h⟩
    · exact (hmin p ⟨h0, le_rfl⟩).trans h
  let P : Finset ℂ := (hfin q.re).toFinset
  have hP : ∀ r, r ∈ P ↔ c r ≠ 0 ∧ r.re ≤ q.re := fun r => by simp [P]
  refine hq (eq_zero_of_tendsto_sum_exp (ρ := q.re) P
    (fun r hr => le_antisymm ((hP r).1 hr).2 (hmin' r ((hP r).1 hr).1)) c ?_ q
      ((hP q).2 ⟨hq, le_rfl⟩))
  -- the sum with the exponent `s * (ρ - r)`
  have hs (s : ℝ) (h0 : 0 < s) : HasSum (fun r => c r * exp (s * (q.re - r))) 0 := by
    have h1 := (h (Real.exp (-s)) (Real.exp_pos _) (by rwa [Real.exp_lt_one_iff, neg_lt_zero])
      ).mul_left (exp (s * q.re))
    rw [mul_zero] at h1
    refine h1.congr_fun fun r => ?_
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.exp_ne_zero _)),
      ← ofReal_log (Real.exp_pos _).le, Real.log_exp, mul_left_comm, ← exp_add]
    congr 2
    push_cast
    ring
  have hlim : Tendsto (fun s : ℝ => ∑' r, (if r ∈ P then 0 else c r * exp (s * (q.re - r)))) atTop
      (𝓝 (∑' _ : ℂ, 0)) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun r => ‖c r * exp ((1 : ℝ) * (q.re - r))‖) (hs 1 one_pos).summable.norm
      (fun r => ?_) (eventually_atTop.2 ⟨1, fun s hs r => ?_⟩)
    · split_ifs with hr
      · exact tendsto_const_nhds
      rcases eq_or_ne (c r) 0 with h1 | h1
      · simp [h1]
      have h2 : q.re - r.re < 0 := sub_neg.2 (not_le.1 fun h => hr ((hP r).2 ⟨h1, h⟩))
      rw [← mul_zero (c r)]
      refine Tendsto.const_mul _ (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
      simp only [norm_exp, re_ofReal_mul, sub_re, ofReal_re]
      exact Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg h2)
    · split_ifs with hr
      · rw [norm_zero]
        exact norm_nonneg _
      rcases eq_or_ne (c r) 0 with h1 | h1
      · simp [h1]
      rw [norm_mul, norm_mul, norm_exp, norm_exp, re_ofReal_mul, re_ofReal_mul, sub_re, ofReal_re]
      gcongr ?_ * Real.exp ?_
      exact mul_le_mul_of_nonpos_right hs (sub_nonpos.2 (hmin' r h1))
  rw [tsum_zero] at hlim
  refine (neg_zero (G := ℂ) ▸ hlim.neg).congr' (eventually_atTop.2 ⟨1, fun s h1 => ?_⟩)
  have h2 := (hs s (one_pos.trans_le h1)).sub (hasSum_sum_of_ne_finset_zero (s := P)
    (f := fun r => if r ∈ P then c r * exp (s * (q.re - r)) else 0) fun r hr => if_neg hr)
  rw [zero_sub, Finset.sum_congr rfl fun r hr => if_pos hr] at h2
  rw [neg_eq_iff_eq_neg, ← h2.tsum_eq]
  exact tsum_congr fun r => by split_ifs <;> simp

/-- **Uniqueness of the coefficients** of a sum of complex powers of two variables. -/
theorem eq_zero_of_hasSum_cpow_mul_cpow {c : ℂ → ℂ → ℂ} {T T' : Finset ℂ}
    (hc : ∀ m p, c m p ≠ 0 → (∃ a ∈ T, ∃ n : ℕ, m = a + n) ∧ ∃ a ∈ T', ∃ n : ℕ, p = a + n)
    (h : ∀ s t : ℝ, 0 < s → s < 1 → 0 < t → t < 1 →
      HasSum (fun k : ℂ × ℂ => c k.1 k.2 * ((s : ℂ) ^ k.1 * (t : ℂ) ^ k.2)) 0) (m p : ℂ) :
    c m p = 0 := by
  have hs {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) (m : ℂ) :
      Summable fun p => c m p * (t : ℂ) ^ p := by
    refine (((h s t hs0 hs1 ht0 ht1).summable.prod_factor m).mul_right ((s : ℂ) ^ m)⁻¹).congr
      fun p => ?_
    have : (s : ℂ) ^ m ≠ 0 := cpow_ne_zero_iff.2 (.inl (ofReal_ne_zero.2 hs0.ne'))
    field_simp
  have h1 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (m : ℂ) : ∑' p, c m p * (t : ℂ) ^ p = 0 := by
    refine eq_zero_of_hasSum_cpow (c := fun m => ∑' p, c m p * (t : ℂ) ^ p) (T := T)
      (fun m hm => ?_) (fun s hs0 hs1 => ?_) m
    · obtain ⟨p, hp⟩ : ∃ p, c m p ≠ 0 := by
        by_contra! h
        exact hm (by simp [h])
      exact (hc m p hp).1
    · refine (h s t hs0 hs1 ht0 ht1).prod_fiberwise fun m => ?_
      refine ((hs hs0 hs1 ht0 ht1 m).hasSum.mul_right ((s : ℂ) ^ m)).congr_fun fun p => ?_
      dsimp only
      ring
  refine eq_zero_of_hasSum_cpow (c := c m) (T := T') (fun p hp => (hc m p hp).2)
    (fun t ht0 ht1 => ?_) p
  rw [← h1 ht0 ht1 m]
  exact (hs ht0 ht1 ht0 ht1 m).hasSum

end ComplementaryLemmas.VertexAssociativity
