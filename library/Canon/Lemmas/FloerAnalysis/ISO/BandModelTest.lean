/-
The test points of the quadruple of a short step.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandDomainTest
import Canon.Lemmas.FloerAnalysis.ISO.Step

/-!
# Test points of a short step

Near the two zeros of the wave `η sin (t - φ)` the wave `r sin t` has opposite signs and is the
larger one, as `sin φ ≠ 0`.  So a multi-periodic domain of the quadruple of a short step that is
non-negative on the witness and in the strips between the cores and the small wave is zero.

## Main result

* `FloerAnalysis.Isotopy.eq_zero_of_nonneg_bandQuadruple`: the test for a short step.
-/

open Set Topology Filter Function Manifold3 HeegaardFloer
open scoped Real

noncomputable section

namespace FloerAnalysis.Isotopy

/-- The two waves of a short step take all four combinations of signs where the second is the
thinner one. -/
theorem exists_angle_signs {r η φ : ℝ} (hr : 0 < r) (hη : 0 < η) (hφ : Real.sin φ ≠ 0)
    (s₀ s₁ : Bool) :
    ∃ t, 0 < (if s₀ then r * Real.sin t else -(r * Real.sin t)) ∧
      0 < (if s₁ then η * Real.sin (t - φ) else -(η * Real.sin (t - φ))) ∧
      |η * Real.sin (t - φ)| < |r * Real.sin t| := by
  obtain ⟨t₀, h0, h0'⟩ : ∃ t₀, Real.sin (t₀ - φ) = 0 ∧
      0 < (if s₀ then r * Real.sin t₀ else -(r * Real.sin t₀)) := by
    rcases hφ.lt_or_gt with h | h <;> cases s₀
    · exact ⟨φ, by simp, by simp; exact mul_neg_of_pos_of_neg hr h⟩
    · exact ⟨φ + π, by simp, by simp [Real.sin_add_pi]; exact mul_neg_of_pos_of_neg hr h⟩
    · exact ⟨φ + π, by simp, by simp [Real.sin_add_pi]; exact mul_pos hr h⟩
    · exact ⟨φ, by simp, by simp; exact mul_pos hr h⟩
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ),
      0 < (if s₀ then r * Real.sin (t₀ + δ) else -(r * Real.sin (t₀ + δ))) ∧
        |η * Real.sin (t₀ + δ - φ)| < |r * Real.sin (t₀ + δ)| := by
    refine (continuousAt_const.eventually_lt ?_ (by simpa using h0')).and
      (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_)
    · cases s₀ <;> simp <;> fun_prop
    · simp only [add_zero, h0, mul_zero, abs_zero]
      refine abs_pos.2 fun e => ?_
      rw [e] at h0'
      cases s₀ <;> simp at h0'
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 hev
  have hc : Real.cos (t₀ - φ) ≠ 0 := fun h => by
    have := Real.sin_sq_add_cos_sq (t₀ - φ)
    rw [h0, h] at this
    norm_num at this
  set μ : ℝ := min (ε / 2) 1
  have hμ : 0 < μ := lt_min (half_pos hε) one_pos
  have hμpi : μ < π := (min_le_right _ _).trans_lt (lt_of_le_of_lt (by norm_num) Real.pi_gt_three)
  have hsin : 0 < Real.sin μ := Real.sin_pos_of_pos_of_lt_pi hμ hμpi
  obtain ⟨δ, hδ, hs⟩ : ∃ δ, |δ| = μ ∧
      0 < (if s₁ then η * Real.sin (t₀ + δ - φ) else -(η * Real.sin (t₀ + δ - φ))) := by
    have e : ∀ δ, Real.sin (t₀ + δ - φ) = Real.cos (t₀ - φ) * Real.sin δ := fun δ => by
      rw [add_sub_right_comm, Real.sin_add, h0, zero_mul, zero_add]
    rcases hc.lt_or_gt with h | h <;> cases s₁
    · exact ⟨μ, abs_of_pos hμ, by
        simp [e]; exact mul_neg_of_pos_of_neg hη (mul_neg_of_neg_of_pos h hsin)⟩
    · exact ⟨-μ, by rw [abs_neg, abs_of_pos hμ], by
        simp [e]; exact mul_neg_of_pos_of_neg hη (mul_neg_of_neg_of_pos h hsin)⟩
    · exact ⟨-μ, by rw [abs_neg, abs_of_pos hμ], by
        simp [e]; exact mul_pos hη (mul_pos h hsin)⟩
    · exact ⟨μ, abs_of_pos hμ, by simp [e]; exact mul_pos hη (mul_pos h hsin)⟩
  obtain ⟨h1, h2⟩ := @hε' δ (by
    rw [Real.dist_eq, sub_zero, hδ]
    exact (min_le_left _ _).trans_lt (half_lt_self hε))
  exact ⟨t₀ + δ, h1, hs, h2⟩

variable {D : PointedDiagram} {z : Finset D.Surface} {Q : Set D.Surface}
  {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- **The test for a short step.**  A multi-periodic domain that is non-negative on the witness and
in the strips between the cores and the small wave vanishes off the circles. -/
theorem eq_zero_of_nonneg_bandQuadruple {r η φ : ℝ} (hr : 0 < r) (hη : 0 < η)
    (hφ : Real.sin φ ≠ 0) (h : IsBandModel D (z : Set D.Surface) Q G
      ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))])
    {N : D.Surface → ℤ} (hN : (bandQuadruple h).IsMultiPeriodicDomain N)
    (hQ : ∀ q ∈ Q, 0 ≤ N q)
    (hthin : ∀ i t y, (0 < y ∧ y < η * Real.sin (t - φ)) ∨ (η * Real.sin (t - φ) < y ∧ y < 0) →
      G i (t, y) ∉ (⋃ a, ⋃ c, range ((bandQuadruple h).curve a c)) → 0 ≤ N (G i (t, y)))
    {p : D.Surface} (hp : p ∉ ⋃ a, ⋃ c, range ((bandQuadruple h).curve a c)) : N p = 0 := by
  refine (isBandFamilies_bandQuadruple h).eq_zero_of_nonneg_thin (Q := Q)
    (fun q hq i p hp e => h.bands.notMem i p (abs_lt.2 hp.2) (Or.inr (e ▸ hq))) ?_
    (fun i s₀ s₁ => ?_) hN hQ (fun i t y hy => hthin i t y ?_) hp
  · show IsCircleWitness (range D.w) Q D.lower (bandCurve G (![0, (r, 0), _] 0))
    rw [Matrix.cons_val_zero]
    exact h.witness
  · obtain ⟨t, h1, h2, h3⟩ := exists_angle_signs hr hη hφ s₀ s₁
    have e₀ : wave (r, 0) t = r * Real.sin t := by simp [wave]
    exact ⟨t, by simpa [e₀] using h1, by simpa [wave_phase] using h2,
      by simpa [wave_phase, e₀] using h3⟩
  · simpa [wave_phase] using hy

end FloerAnalysis.Isotopy
