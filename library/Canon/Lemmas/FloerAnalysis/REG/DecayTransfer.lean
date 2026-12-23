/-
Exponential decay of all derivatives under a change of coordinates.
-/
import Canon.Lemmas.FloerAnalysis.REG.DecayDerivatives
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Decay in other coordinates

If all derivatives of a map `f` of a half strip decay at the rate `δ`, so do those of `G ∘ f - G 0`
for a smooth `G`, at the same rate: in the bound for the derivatives of a composite the derivative
of order `i ≤ n` of `f` is compared with the `i`-th power of `e^{-δ t / n}`.

## Main results

* `FloerAnalysis.exists_exp_decay_mono`: decay passes to a smaller half strip.
* `FloerAnalysis.exists_comp_exp_decay`: decay passes to other coordinates.
-/

open Set
open scoped ContDiff

namespace FloerAnalysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : ℝ × ℝ → E} {R δ : ℝ}

/-- The decay of all derivatives passes to a smaller half strip. -/
theorem exists_exp_decay_mono {R' : ℝ} (hR : R ≤ R') (hf : ContDiffOn ℝ ∞ f (halfStrip R))
    (hdec : ∀ n : ℕ, ∃ D : ℝ, ∀ p ∈ halfStrip R,
      ‖iteratedFDerivWithin ℝ n f (halfStrip R) p‖ ≤ D * Real.exp (-δ * p.2)) (n : ℕ) :
    ∃ D : ℝ, ∀ p ∈ halfStrip R',
      ‖iteratedFDerivWithin ℝ n f (halfStrip R') p‖ ≤ D * Real.exp (-δ * p.2) := by
  have hsub : halfStrip R' ⊆ halfStrip R := prod_mono Subset.rfl (Ici_subset_Ici.2 hR)
  obtain ⟨D, hD⟩ := hdec n
  refine ⟨D, fun p hp => ?_⟩
  rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_halfStrip R') (uniqueDiffOn_halfStrip R)
    (hf.of_le (by exact_mod_cast le_top)) hp]
  exact hD p (hsub hp)

/-- If the derivatives of all orders of `f` decay at the rate `δ`, so do those of `G ∘ f - G 0`
for `G` smooth near a ball about `0` that contains the values of `f`. -/
theorem exists_comp_exp_decay [FiniteDimensional ℝ E] {G : E → F} {U : Set E} (hU : IsOpen U)
    {r : ℝ} (hrU : Metric.closedBall (0 : E) r ⊆ U) (hG : ContDiffOn ℝ ∞ G U) (hR : 0 ≤ R)
    (hδ : 0 ≤ δ) (hf : ContDiffOn ℝ ∞ f (halfStrip R))
    (hmaps : MapsTo f (halfStrip R) (Metric.closedBall 0 r))
    (hdec : ∀ n : ℕ, ∃ D : ℝ, ∀ p ∈ halfStrip R,
      ‖iteratedFDerivWithin ℝ n f (halfStrip R) p‖ ≤ D * Real.exp (-δ * p.2)) (n : ℕ) :
    ∃ D : ℝ, ∀ p ∈ halfStrip R,
      ‖iteratedFDerivWithin ℝ n (fun q => G (f q) - G 0) (halfStrip R) p‖ ≤
        D * Real.exp (-δ * p.2) := by
  have hK : IsCompact (Metric.closedBall (0 : E) r) := isCompact_closedBall 0 r
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn
      ((hG.continuousOn_fderiv_of_isOpen hU (by simp)).mono hrU)
    obtain ⟨D₀, hD₀⟩ := hdec 0
    refine ⟨|C₁| * |D₀|, fun p hp => ?_⟩
    rw [norm_iteratedFDerivWithin_zero]
    have h0 : (0 : E) ∈ Metric.closedBall (0 : E) r :=
      Metric.mem_closedBall_self (dist_nonneg.trans (Metric.mem_closedBall.1 (hmaps hp)))
    have hfp : ‖f p‖ ≤ |D₀| * Real.exp (-δ * p.2) := by
      have h := hD₀ p hp
      rw [norm_iteratedFDerivWithin_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self D₀) (Real.exp_pos _).le)
    have h := (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun y hy => (hG.contDiffAt (hU.mem_nhds (hrU hy))).differentiableAt (by simp))
      (fun y hy => (hC₁ y hy).trans (le_abs_self C₁)) h0 (hmaps hp)
    rw [sub_zero] at h
    exact (h.trans (mul_le_mul_of_nonneg_left hfp (abs_nonneg C₁))).trans_eq (by ring)
  · have hg : ContDiffOn ℝ ∞ (fun y => G y - G 0) U := hG.sub contDiffOn_const
    have hfin : ∀ i : ℕ, ∃ C : ℝ, ∀ y ∈ Metric.closedBall (0 : E) r,
        ‖iteratedFDerivWithin ℝ i (fun y => G y - G 0) U y‖ ≤ C := fun i =>
      hK.exists_bound_of_continuousOn ((hg.continuousOn_iteratedFDerivWithin
        (by exact_mod_cast le_top) hU.uniqueDiffOn).mono hrU)
    choose C hC using hfin
    choose D hD using hdec
    set Cn := ∑ i ∈ Finset.range (n + 1), |C i| with hCn
    set Kn := 1 + ∑ i ∈ Finset.range (n + 1), |D i| with hKn
    have hK1 : 1 ≤ Kn := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg (D i))
    refine ⟨n.factorial * Cn * Kn ^ n, fun p hp => ?_⟩
    set η := Kn * Real.exp (-δ * p.2 / n) with hη
    have hηn : η ^ n = Kn ^ n * Real.exp (-δ * p.2) := by
      rw [hη, mul_pow, ← Real.exp_nat_mul]
      congr 2
      field_simp
    have hbf : ∀ i, 1 ≤ i → i ≤ n →
        ‖iteratedFDerivWithin ℝ i f (halfStrip R) p‖ ≤ η ^ i := by
      intro i h1 h2
      rw [hη, mul_pow, ← Real.exp_nat_mul]
      refine (hD i p hp).trans (mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (by positivity))
      · have h : |D i| ≤ Kn := le_add_of_nonneg_of_le zero_le_one
          (Finset.single_le_sum (fun j _ => abs_nonneg (D j))
            (Finset.mem_range.2 (Nat.lt_succ_of_le h2)))
        exact ((le_abs_self _).trans h).trans (le_self_pow₀ hK1 (by omega))
      · have ht : 0 ≤ δ * p.2 := mul_nonneg hδ (hR.trans hp.2)
        have hi : (i : ℝ) ≤ n := by exact_mod_cast h2
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        rw [mul_div_assoc', le_div_iff₀ hn']
        nlinarith
    have hbg : ∀ i, i ≤ n → ‖iteratedFDerivWithin ℝ i (fun y => G y - G 0) U (f p)‖ ≤ Cn :=
      fun i hi => ((hC i _ (hmaps hp)).trans (le_abs_self _)).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (C j))
          (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
    have h := norm_iteratedFDerivWithin_comp_le (n := n) hg hf (by exact_mod_cast le_top)
      hU.uniqueDiffOn (uniqueDiffOn_halfStrip R) (fun q hq => hrU (hmaps hq)) hp hbg hbf
    refine h.trans_eq ?_
    rw [hηn]
    ring

end FloerAnalysis
