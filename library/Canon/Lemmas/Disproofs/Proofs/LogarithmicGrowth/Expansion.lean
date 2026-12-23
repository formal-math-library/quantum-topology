/-
A sequence that grows like a power times a logarithm has no oscillating expansion in powers.
-/
import Canon.Gauge.AsymptoticExpansion.Proofs.ConjectureProofs.PhaseUniqueness

/-!
# Oscillating expansions and logarithms

Let a sequence grow faster than the power `a` of the level, but slower than every larger power.
Then no finite sum of phases times powers comes as near to it as the power `a`: the terms with
larger exponents cancel, and the others are of the size of this power.

## Main results

* `Disproofs.not_isBigO_sub_sum_phase`
-/

namespace Disproofs

open Filter Asymptotics Finset ConjectureProofs.AsymptoticExpansion

variable {c a : ℝ} {f : ℕ → ℂ}

/-- **No expansion in powers.** -/
theorem not_isBigO_sub_sum_phase
    (h1 : Tendsto (fun k : ℕ => ‖f k‖ / ((k : ℝ) + c) ^ a) atTop atTop)
    (h2 : ∀ ε : ℝ, 0 < ε → f =o[atTop] fun k : ℕ => ((k : ℝ) + c) ^ (a + ε))
    {ι : Type*} [Fintype ι] (co w : ι → ℂ) (ex : ι → ℝ) (hw : ∀ i, ‖w i‖ = 1) :
    ¬ (fun k : ℕ => f k - ∑ i, co i * w i ^ k * ((((k : ℝ) + c) ^ ex i : ℝ) : ℂ)) =O[atTop]
      fun k : ℕ => ((k : ℝ) + c) ^ a := by
  classical
  intro hO
  -- the least exponent above `a`
  obtain ⟨d, had, hd⟩ : ∃ d, a < d ∧ ∀ i, a < ex i → d ≤ ex i := by
    by_cases hne : (univ.filter fun i => a < ex i).Nonempty
    · obtain ⟨i, hi, hmin⟩ := exists_min_image _ ex hne
      exact ⟨ex i, (mem_filter.1 hi).2, fun j hj => hmin j (mem_filter.2 ⟨mem_univ _, hj⟩)⟩
    · exact ⟨a + 1, by linarith, fun i hi => absurd ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩ hne⟩
  have hsum : (fun k : ℕ => ∑ i, co i * w i ^ k * ((((k : ℝ) + c) ^ ex i : ℝ) : ℂ))
      =o[atTop] fun k : ℕ => ((k : ℝ) + c) ^ d := by
    have h3 := h2 (d - a) (sub_pos.2 had)
    rw [add_sub_cancel] at h3
    refine (h3.sub (hO.trans_isLittleO (isLittleO_level_rpow c had))).congr_left fun k => ?_
    ring
  -- the terms above `a` cancel
  have hzero : ∀ k : ℕ,
      ∑ i with a < ex i, co i * w i ^ k * ((((k : ℝ) + c) ^ ex i : ℝ) : ℂ) = 0 := by
    intro k
    rw [← sum_fiberwise_of_maps_to (t := univ.image fun i => (w i, ex i))
      (g := fun i => (w i, ex i)) fun i _ => mem_image_of_mem _ (mem_univ i)]
    refine sum_eq_zero fun p hpi => ?_
    by_cases hp : a < p.2
    · have h3 : ∀ i ∈ (univ.filter fun i => a < ex i).filter fun i => (w i, ex i) = p,
          co i * w i ^ k * ((((k : ℝ) + c) ^ ex i : ℝ) : ℂ) =
            co i * (p.1 ^ k * ((((k : ℝ) + c) ^ p.2 : ℝ) : ℂ)) := by
        intro i hi
        rw [← (mem_filter.1 hi).2, mul_assoc]
      obtain ⟨i₀, -, hi₀⟩ := mem_image.1 hpi
      have h4 := sum_fibre_eq_zero co w ex hw hsum p.1 p.2 (by
        rw [← hi₀] at hp ⊢
        exact hd i₀ hp)
      have h5 : (univ.filter fun i => a < ex i).filter (fun i => (w i, ex i) = p) =
          univ.filter fun i => w i = p.1 ∧ ex i = p.2 := by
        ext i
        simp only [mem_filter, mem_univ, true_and, Prod.ext_iff]
        exact ⟨fun h => h.2, fun h => ⟨by rwa [h.2], h⟩⟩
      rw [sum_congr rfl h3, ← sum_mul, h5, h4, zero_mul]
    · refine sum_eq_zero fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
      rw [← hi2] at hp
      exact absurd (mem_filter.1 hi1).2 hp
  -- the others are of the size of the power `a`
  have hsmall : (fun k : ℕ => ∑ i with ¬ a < ex i,
      co i * w i ^ k * ((((k : ℝ) + c) ^ ex i : ℝ) : ℂ)) =O[atTop]
        fun k : ℕ => ((k : ℝ) + c) ^ a := by
    refine (IsBigO.sum fun i hi => ?_).congr_left fun k => sum_apply k _ _
    have h3 : (fun k : ℕ => co i * w i ^ k * ((((k : ℝ) + c) ^ ex i : ℝ) : ℂ)) =O[atTop]
        fun k : ℕ => ((k : ℝ) + c) ^ ex i :=
      IsBigO.of_bound ‖co i‖ (Eventually.of_forall fun k => by
        simp [norm_pow, hw, Complex.norm_real])
    rcases (not_lt.1 (mem_filter.1 hi).2).lt_or_eq with h4 | h4
    · exact (h3.trans_isLittleO (isLittleO_level_rpow c h4)).isBigO
    · rw [h4] at h3 ⊢
      exact h3
  have hf : f =O[atTop] fun k : ℕ => ((k : ℝ) + c) ^ a := by
    refine (hO.add hsmall).congr_left fun k => ?_
    have h3 := sum_filter_add_sum_filter_not univ (fun i => a < ex i)
      fun i => co i * w i ^ k * ((((k : ℝ) + c) ^ ex i : ℝ) : ℂ)
    rw [hzero, zero_add] at h3
    rw [h3, sub_add_cancel]
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨k, hk1, hk2, hk3⟩ := (hC.and ((eventually_level_pos c).and
    (h1.eventually_gt_atTop C))).exists
  have h4 : 0 < ((k : ℝ) + c) ^ a := Real.rpow_pos_of_pos hk2 _
  rw [Real.norm_of_nonneg h4.le, ← div_le_iff₀ h4] at hk1
  exact absurd hk3 hk1.not_gt

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
