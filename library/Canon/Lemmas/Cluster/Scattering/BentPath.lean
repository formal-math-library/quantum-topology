/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.Generic

/-!
# Generic paths bent along an integer direction

Let `b` and `b + s p` lie on no rational hyperplane, for integer vectors `p` and a real `s`.
For all but countably many `ρ` the quadratic path from `b + ρ e` through `b + s p` to `b - ρ e`
is generic, if some covector vanishes on `p` and not on `e`.

## Main statements

* `Cluster.countable_setOf_not_isGenericPath_bent`.
-/

namespace Cluster

open Matrix

variable {ι : Type*} [Fintype ι]

/-- The path from `b + ρ e` through `b + s p` to `b - ρ e`. -/
noncomputable def bentPath (b : ι → ℝ) (e p : ι → ℤ) (s ρ : ℝ) : ℝ → ι → ℝ :=
  quadraticPath b (-(ρ • fun i => (e i : ℝ))) (s • fun i => (p i : ℝ))

/-- The values of a covector along a bent path, in `σ = 1 - 2 t`. -/
theorem intPairing_bentPath (c : ι → ℤ) (b : ι → ℝ) (e p : ι → ℤ) (s ρ t : ℝ) :
    intPairing c (bentPath b e p s ρ t) = intPairing c b + (1 - 2 * t) * ρ * (c ⬝ᵥ e : ℤ) +
      (1 - (1 - 2 * t) ^ 2) * s * (c ⬝ᵥ p : ℤ) := by
  have h : intPairing c (-(ρ • fun i => (e i : ℝ))) = -(ρ * (c ⬝ᵥ e : ℤ)) := by
    rw [← neg_smul, intPairing_smul_right, intPairing_intCast, neg_mul]
  rw [bentPath, intPairing_quadraticPath, h, intPairing_smul_right, intPairing_intCast]
  ring

/-- The values of a covector on the velocity of a bent path. -/
theorem intPairing_deriv_bentPath (c : ι → ℤ) (b : ι → ℝ) (e p : ι → ℤ) (s ρ t : ℝ) :
    intPairing c (deriv (bentPath b e p s ρ) t) =
      -2 * ρ * (c ⬝ᵥ e : ℤ) + 4 * (1 - 2 * t) * s * (c ⬝ᵥ p : ℤ) := by
  rw [bentPath, (hasDerivAt_quadraticPath _ _ _ t).deriv, intPairing_add_right,
    intPairing_smul_right, intPairing_smul_right, intPairing_smul_right, intPairing_intCast,
    ← neg_smul, intPairing_smul_right, intPairing_intCast]
  ring

/-- For all but countably many `ρ` the bent path is generic. -/
theorem countable_setOf_not_isGenericPath_bent {b : ι → ℝ} {e p : ι → ℤ} {s : ℝ}
    (hb : IsGenericOn 0 b) (hbs : IsGenericOn 0 (b + s • fun i => (p i : ℝ))) (hs : s ≠ 0)
    {c₀ : ι → ℤ} (hc₀p : c₀ ⬝ᵥ p = 0) (hc₀e : c₀ ⬝ᵥ e ≠ 0) :
    {ρ : ℝ | ρ ≠ 0 ∧ ¬ IsGenericPath (bentPath b e p s ρ)}.Countable := by
  classical
  let E : ι → ℝ := fun i => (e i : ℝ)
  let P : ι → ℝ := s • fun i => (p i : ℝ)
  let bad : Set ℝ :=
    ((⋃ c ∈ {c : ι → ℤ | c ⬝ᵥ e ≠ 0}, {ρ : ℝ | intPairing c b + ρ * intPairing c E = 0}) ∪
      (⋃ c ∈ {c : ι → ℤ | c ⬝ᵥ e ≠ 0}, {ρ : ℝ | intPairing c b + ρ * -intPairing c E = 0}) ∪
      (⋃ c ∈ {c : ι → ℤ | c ⬝ᵥ e ≠ 0}, {ρ : ℝ | ρ ^ 2 = -4 * intPairing c P *
        (intPairing c b + intPairing c P) / intPairing c E ^ 2})) ∪
    ⋃ q ∈ {q : (ι → ℤ) × (ι → ℤ) | intPairing q.1 P ≠ 0 ∧ intPairing q.2 P * intPairing q.1 (-E) -
        intPairing q.1 P * intPairing q.2 (-E) ≠ 0},
      {ρ : ℝ | ∃ t, 2 * t - 1 ≠ 0 ∧ intPairing q.1 (quadraticPath b (ρ • -E) P t) = 0 ∧
        intPairing q.2 (quadraticPath b (ρ • -E) P t) = 0}
  have hE : ∀ c : ι → ℤ, intPairing c E = (c ⬝ᵥ e : ℤ) := fun c => intPairing_intCast c e
  have hP : ∀ c : ι → ℤ, intPairing c P = s * (c ⬝ᵥ p : ℤ) := fun c => by
    rw [intPairing_smul_right, intPairing_intCast]
  have hbad : bad.Countable :=
    ((((Set.to_countable _).biUnion fun c hc =>
        countable_setOf_add_mul_eq_zero (by rw [hE]; exact Int.cast_ne_zero.2 hc)).union
      ((Set.to_countable _).biUnion fun c hc => countable_setOf_add_mul_eq_zero
        (neg_ne_zero.2 (by rw [hE]; exact Int.cast_ne_zero.2 hc)))).union
      ((Set.to_countable _).biUnion fun c _ => countable_setOf_sq_eq _)).union
      ((Set.to_countable _).biUnion fun q hq => countable_bad_scales hq.1 hq.2)
  refine hbad.mono ?_
  rintro ρ ⟨hρ0, hgeneric⟩
  by_contra hρ
  refine hgeneric ?_
  simp only [bad, Set.mem_union, Set.mem_iUnion, not_or, Set.mem_ofPred_eq, exists_prop,
    not_exists, not_and] at hρ
  obtain ⟨⟨⟨hρ1, hρ2⟩, hρ3⟩, hρ4⟩ := hρ
  have hfun : bentPath b e p s ρ = quadraticPath b (ρ • -E) P := by
    simp [bentPath, E, P]
  have hval := fun c t => intPairing_bentPath c b e p s ρ t
  have hder := fun c t => intPairing_deriv_bentPath c b e p s ρ t
  -- a covector with both values zero does not vanish on the path
  have hne : ∀ (c : ι → ℤ) (t : ℝ), c ≠ 0 → c ⬝ᵥ e = 0 → c ⬝ᵥ p = 0 →
      intPairing c (bentPath b e p s ρ t) ≠ 0 := by
    intro c t hc he hp h0
    rw [hval, he, hp, Int.cast_zero, mul_zero, mul_zero, add_zero, add_zero] at h0
    exact hc (hb.eq_zero h0)
  have hmid : ∀ (c : ι → ℤ) (t : ℝ), c ≠ 0 → intPairing c (bentPath b e p s ρ t) = 0 →
      1 - 2 * t ≠ 0 := by
    intro c t hc h0 ht
    refine hc (hbs.eq_zero ?_)
    rw [hval, ht] at h0
    rw [intPairing_add_right, intPairing_smul_right, intPairing_intCast]
    linarith
  refine ⟨?_, fun t _ hd => ?_, ?_, ?_, fun t _ c hc hct => ⟨⟨hct, fun a ha => ?_⟩, ?_⟩⟩
  · exact (contDiff_const.add (((contDiff_const.mul contDiff_id).sub contDiff_const).smul
      contDiff_const)).add ((contDiff_const.sub (((contDiff_const.mul contDiff_id).sub
      contDiff_const).pow 2)).smul contDiff_const)
  · have h := hder c₀ t
    rw [hd, hc₀p, Int.cast_zero, mul_zero, add_zero] at h
    exact mul_ne_zero (mul_ne_zero (by norm_num) hρ0) (Int.cast_ne_zero.2 hc₀e)
      (h.symm.trans (by simp [intPairing]))
  · refine isGenericOn_zero fun c hc h0 => ?_
    rw [hval] at h0
    by_cases he : c ⬝ᵥ e = 0
    · rw [he] at h0
      exact hc (hb.eq_zero (by norm_num at h0; exact h0))
    · exact hρ1 c he (by rw [hE]; linarith)
  · refine isGenericOn_zero fun c hc h0 => ?_
    rw [hval] at h0
    by_cases he : c ⬝ᵥ e = 0
    · rw [he] at h0
      exact hc (hb.eq_zero (by norm_num at h0; exact h0))
    · exact hρ2 c he (by rw [hE]; linarith)
  · have ht0 := hmid c t hc hct
    have ht' : 2 * t - 1 ≠ 0 := fun h => ht0 (by linarith)
    by_cases hcp : c ⬝ᵥ p = 0
    · have hce : c ⬝ᵥ e ≠ 0 := fun he => hne c t hc he hcp hct
      by_cases hap : a ⬝ᵥ p = 0
      · refine ⟨c ⬝ᵥ e, a ⬝ᵥ e, hce, sub_eq_zero.1 ?_⟩
        by_contra h0
        refine hne _ t h0 ?_ ?_ ?_
        · simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
        · simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, hcp, hap]; ring
        · rw [sub_eq_add_neg, ← neg_smul]
          simp only [intPairing, dotProduct, Function.comp_apply, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Int.cast_add, Int.cast_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
            ← Finset.mul_sum]
          simp only [intPairing, dotProduct, Function.comp_apply] at ha hct
          rw [ha, hct, mul_zero, mul_zero, add_zero]
      · refine absurd ha fun ha => hρ4 (a, c) ⟨?_, ?_⟩ t ht' (hfun ▸ ha) (hfun ▸ hct)
        · rw [hP]; exact mul_ne_zero hs (Int.cast_ne_zero.2 hap)
        · rw [hP, hP, hcp, ← neg_one_smul ℝ E, intPairing_smul_right, intPairing_smul_right, hE, hE]
          simp [hs, hap, hce]
    · by_cases hdet : (a ⬝ᵥ p) * (c ⬝ᵥ e) - (c ⬝ᵥ p) * (a ⬝ᵥ e) = 0
      · refine ⟨c ⬝ᵥ p, a ⬝ᵥ p, hcp, sub_eq_zero.1 ?_⟩
        by_contra h0
        refine hne _ t h0 ?_ ?_ ?_
        · simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]; linarith
        · simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
        · rw [sub_eq_add_neg, ← neg_smul]
          simp only [intPairing, dotProduct, Function.comp_apply, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Int.cast_add, Int.cast_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
            ← Finset.mul_sum]
          simp only [intPairing, dotProduct, Function.comp_apply] at ha hct
          rw [ha, hct, mul_zero, mul_zero, add_zero]
      · refine absurd ha fun ha => hρ4 (c, a) ⟨?_, ?_⟩ t ht' (hfun ▸ hct) (hfun ▸ ha)
        · rw [hP]; exact mul_ne_zero hs (Int.cast_ne_zero.2 hcp)
        · rw [hP, hP, ← neg_one_smul ℝ E, intPairing_smul_right, intPairing_smul_right, hE, hE]
          intro h0
          refine hdet (Int.cast_injective (α := ℝ) ?_)
          rw [Int.cast_zero]
          push_cast
          exact (mul_eq_zero.1 (show -s * _ = (0 : ℝ) by linear_combination h0)).resolve_left
            (neg_ne_zero.2 hs)
  · intro hd
    have ht0 := hmid c t hc hct
    rw [hder] at hd
    rw [hval] at hct
    by_cases hce : c ⬝ᵥ e = 0
    · by_cases hcp : c ⬝ᵥ p = 0
      · rw [hce, hcp] at hct
        exact hc (hb.eq_zero (by simpa using hct))
      · rw [hce, Int.cast_zero, mul_zero, zero_add] at hd
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero four_ne_zero ht0) hs) (Int.cast_ne_zero.2 hcp)
          hd
    · refine hρ3 c hce ?_
      rw [hP, hE, eq_div_iff (pow_ne_zero 2 (Int.cast_ne_zero.2 hce))]
      linear_combination (-(ρ * (c ⬝ᵥ e : ℤ) - 2 * (1 - 2 * t) * s * (c ⬝ᵥ p : ℤ)) / 2) * hd +
        (4 * s * (c ⬝ᵥ p : ℤ)) * hct

end Cluster
