import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear equations on an interval

A solution of `j' = -c j` that vanishes at one time vanishes at all times. The same holds if it
tends to zero at the left end of the interval and `c` is not negative there.
-/

open Set Filter
open scoped Topology

namespace ComplementaryLemmas.ZPath

variable {j c : ℝ → ℝ} {U : Set ℝ}

/-- A solution of a linear equation that vanishes at one time vanishes at all times. -/
theorem eq_zero_of_eq_zero (hU : IsOpen U) (hU' : U.OrdConnected)
    (hj : ∀ t ∈ U, HasDerivAt j (-(c t * j t)) t) (hc : ContinuousOn c U) {t₀ : ℝ} (h₀ : t₀ ∈ U)
    (h : j t₀ = 0) : ∀ t ∈ U, j t = 0 := by
  have hd : ∀ t ∈ U, HasDerivAt (fun t ↦ ∫ x in t₀..t, c x) (c t) t := fun t ht ↦
    intervalIntegral.integral_hasDerivAt_right
      (hc.mono (hU'.uIcc_subset h₀ ht)).intervalIntegrable (hc.stronglyMeasurableAtFilter hU t ht)
      (hc.continuousAt (hU.mem_nhds ht))
  have hE : ∀ t ∈ U, HasDerivAt (fun t ↦ j t * Real.exp (∫ x in t₀..t, c x)) 0 t := fun t ht ↦
    ((hj t ht).mul (hd t ht).exp).congr_deriv (by ring)
  intro t ht
  have := hU.is_const_of_deriv_eq_zero hU'.isPreconnected
    (fun t ht ↦ (hE t ht).differentiableAt.differentiableWithinAt) (fun t ht ↦ (hE t ht).deriv)
    ht h₀
  simp only [h, zero_mul, mul_eq_zero, Real.exp_ne_zero, or_false] at this
  exact this

/-- A solution of a linear equation that is contracting near the left end of an interval vanishes if
it tends to zero there. -/
theorem eq_zero_of_tendsto_left (hU : IsOpen U) (hU' : U.OrdConnected)
    (hj : ∀ t ∈ U, HasDerivAt j (-(c t * j t)) t) (hc : ContinuousOn c U) {l : Filter ℝ} [l.NeBot]
    (hl : l.HasBasis (· ∈ U) fun t ↦ U ∩ Iic t) (hpos : ∀ᶠ t in l, 0 ≤ c t)
    (h : Tendsto j l (𝓝 0)) : ∀ t ∈ U, j t = 0 := by
  obtain ⟨t₀, h₀, hsub⟩ := hl.mem_iff.1 hpos
  refine eq_zero_of_eq_zero hU hU' hj hc h₀ ?_
  have hanti : AntitoneOn (fun t ↦ j t ^ 2) (U ∩ Iic t₀) := by
    refine antitoneOn_of_deriv_nonpos (hU'.inter ordConnected_Iic).convex
      (fun t ht ↦ ((hj t ht.1).continuousAt.pow 2).continuousWithinAt)
      (fun t ht ↦ ((hj t (interior_subset ht).1).pow 2).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht' := interior_subset ht
    rw [((hj t ht'.1).fun_pow 2).deriv]
    have := mul_nonneg (hsub ht') (sq_nonneg (j t))
    norm_num
    nlinarith
  have h2 : j t₀ ^ 2 ≤ 0 ^ 2 := ge_of_tendsto (h.pow 2) <|
    mem_of_superset (hl.mem_of_mem h₀) fun s hs ↦ hanti hs ⟨h₀, self_mem_Iic⟩ hs.2
  nlinarith [sq_nonneg (j t₀)]

/-- A solution of a linear equation that is expanding near the right end of an interval vanishes if
it tends to zero there. -/
theorem eq_zero_of_tendsto_right (hU : IsOpen U) (hU' : U.OrdConnected)
    (hj : ∀ t ∈ U, HasDerivAt j (c t * j t) t) (hc : ContinuousOn c U) {l : Filter ℝ} [l.NeBot]
    (hl : l.HasBasis (· ∈ U) fun t ↦ U ∩ Ici t) (hpos : ∀ᶠ t in l, 0 ≤ c t)
    (h : Tendsto j l (𝓝 0)) : ∀ t ∈ U, j t = 0 := by
  have key := eq_zero_of_tendsto_left (j := fun t ↦ j (-t)) (c := fun t ↦ c (-t)) (U := -U)
    (l := l.map Neg.neg) hU.neg (hU'.preimage_anti fun _ _ h ↦ neg_le_neg h)
    (fun t ht ↦ ((hj _ ht).comp t (hasDerivAt_neg t)).congr_deriv (by ring))
    (hc.comp continuousOn_neg fun _ ht ↦ ht) ?_ (eventually_map.2 (by simpa using hpos))
    (tendsto_map'_iff.2 (by simpa [Function.comp_def] using h))
  · intro t ht
    simpa using key (-t) (by simpa using ht)
  · refine (hl.map Neg.neg).to_hasBasis (fun t ht ↦ ⟨-t, by simpa using ht, fun s hs ↦ ?_⟩)
      fun t ht ↦ ⟨-t, ht, ?_⟩
    · exact ⟨-s, ⟨hs.1, le_neg_of_le_neg (mem_Iic.1 hs.2)⟩, neg_neg s⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨by simpa using hs.1, neg_le_of_neg_le (mem_Ici.1 hs.2)⟩

end ComplementaryLemmas.ZPath
