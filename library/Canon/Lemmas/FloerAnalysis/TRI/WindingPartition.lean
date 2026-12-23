/-
The winding along the unit circle from continuous arguments on any subdivision of the circle.
-/
import Canon.Lemmas.HeegaardFloer.Winding

/-!
# Winding from the arcs of a subdivision

The boundary of a polygon is cut into its edges.  A continuous argument along each edge gives
the winding of a function around the origin: the increases add up to `2 π` times it.

## Main result

* `FloerAnalysis.sum_angle_increase_eq`: the sum of the increases.
-/

noncomputable section

namespace FloerAnalysis

open Set Complex HeegaardFloer HeegaardFloer.ModelDisk
open scoped Real

/-- The point `exp (i t)` has period `2 π` in `t`. -/
theorem exp_add_two_pi_mul_I (t : ℝ) :
    Complex.exp (((t + 2 * π : ℝ) : ℂ) * I) = Complex.exp ((t : ℂ) * I) := by
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- If the unit circle is cut at `t 0 ≤ t 1 ≤ … ≤ t m = t 0 + 2 π` and `ϑ i` is a continuous
argument of `g` along the `i`-th arc, then the increases of the arguments add up to `2 π` times
the winding of `g`. -/
theorem sum_angle_increase_eq {g : ℂ → ℂ} {n : ℤ} (hg : HasWinding g n)
    (hgc : ContinuousOn g (Metric.sphere 0 1)) {m : ℕ} {t : ℕ → ℝ}
    (hmono : ∀ i < m, t i ≤ t (i + 1)) (hend : t m = t 0 + 2 * π) {ϑ : ℕ → ℝ → ℝ}
    (hϑc : ∀ i < m, ContinuousOn (ϑ i) (Icc (t i) (t (i + 1))))
    (hϑ : ∀ i < m, ∀ s ∈ Icc (t i) (t (i + 1)),
      Complex.exp (ϑ i s * I) = g (Complex.exp (s * I)) / ‖g (Complex.exp (s * I))‖) :
    ∑ i ∈ Finset.range m, (ϑ i (t (i + 1)) - ϑ i (t i)) = 2 * π * n := by
  have hπ := Real.pi_pos
  set f : ℝ → ℂ := fun s => g (Complex.exp (s * I)) / ‖g (Complex.exp (s * I))‖ with hf
  have hfne : ∀ s : ℝ, g (Complex.exp (s * I)) ≠ 0 := fun s =>
    hg.ne_zero (Complex.norm_exp_ofReal_mul_I s)
  have hfcont : Continuous f := by
    have h1 : Continuous fun s : ℝ => g (Complex.exp (s * I)) :=
      hgc.comp_continuous (by fun_prop) fun s => by simp [Complex.norm_exp_ofReal_mul_I]
    exact h1.div (continuous_ofReal.comp h1.norm) fun s => by
      exact_mod_cast norm_ne_zero_iff.2 (hfne s)
  have hfn : ∀ s, ‖f s‖ = 1 := fun s => by
    rw [hf, norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hfne s))]
  have hper : ∀ s, f (s + 2 * π) = f s := fun s => by simp only [hf, exp_add_two_pi_mul_I]
  -- an argument on a long interval
  set A := min (t 0) (-(π / 2)) with hA
  set B := max (t 0) (-(π / 2)) + 2 * π with hB
  obtain ⟨Θ, hΘc, hΘ⟩ := exists_continuousOn_exp_eq (t₀ := A) (t₁ := B) hfcont.continuousOn
    fun s _ => hfn s
  have hAl : A ≤ t 0 := min_le_left _ _
  have hA2 : A ≤ -(π / 2) := min_le_right _ _
  have hBl : t 0 + 2 * π ≤ B := by linarith [le_max_left (t 0) (-(π / 2))]
  have hB2 : -(π / 2) + 2 * π ≤ B := by linarith [le_max_right (t 0) (-(π / 2))]
  -- the increase over a period does not depend on its start
  have hshift : Θ (t 0 + 2 * π) - Θ (t 0) =
      Θ (-(π / 2) + 2 * π) - Θ (-(π / 2)) := by
    set C := max (t 0) (-(π / 2)) with hC
    have hsub : ∀ s ∈ Icc A C, s ∈ Icc A B ∧ s + 2 * π ∈ Icc A B := fun s hs =>
      ⟨⟨hs.1, by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
    have key : ∀ a b, a ≤ b → a ∈ Icc A C → b ∈ Icc A C →
        Θ (b + 2 * π) - Θ (a + 2 * π) = Θ b - Θ a := fun a b hab ha hb =>
      sub_eq_sub_of_exp_eq hab (ϑ := fun s => Θ (s + 2 * π)) (ϑ' := Θ)
        (hΘc.comp (continuousOn_id.add continuousOn_const) fun s hs =>
          (hsub s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩).2)
        (hΘc.mono fun s hs => (hsub s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩).1)
        fun s hs => by
          have hs' : s ∈ Icc A C := ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
          rw [← hΘ _ (hsub s hs').2, ← hΘ _ (hsub s hs').1, hper]
    have hm0 : t 0 ∈ Icc A C := ⟨hAl, le_max_left _ _⟩
    have hm1 : -(π / 2) ∈ Icc A C := ⟨hA2, le_max_right _ _⟩
    rcases le_total (t 0) (-(π / 2)) with h | h
    · linarith [key _ _ h hm0 hm1]
    · linarith [key _ _ h hm1 hm0]
  -- the increase over the standard period is the winding
  obtain ⟨ϑ₁, ϑ₂, hc₁, hc₂, h₁, h₂, he⟩ := hg
  have hI1 : Icc (-(π / 2)) (π / 2) ⊆ Icc A B :=
    Icc_subset_Icc hA2 (by linarith)
  have hI2 : Icc (π / 2) (3 * π / 2) ⊆ Icc A B :=
    Icc_subset_Icc (by linarith) (by linarith)
  have k₁ := sub_eq_sub_of_exp_eq neg_pi_div_two_le_pi_div_two hc₁ (hΘc.mono hI1)
    fun s hs => (h₁ s hs).trans (hΘ s (hI1 hs))
  have k₂ := sub_eq_sub_of_exp_eq pi_div_two_le_three_pi_div_two hc₂ (hΘc.mono hI2)
    fun s hs => (h₂ s hs).trans (hΘ s (hI2 hs))
  have hp : -(π / 2) + 2 * π = 3 * π / 2 := by ring
  rw [hp] at hshift
  -- every arc lies in the long interval
  have hmono' : ∀ j, j ≤ m → ∀ i, i ≤ j → t i ≤ t j := by
    intro j
    induction j with
    | zero => exact fun _ i hi => by rw [Nat.le_zero.1 hi]
    | succ j ih =>
      intro hj i hi
      rcases Nat.le_or_eq_of_le_succ hi with hij | rfl
      · exact (ih (by omega) i hij).trans (hmono j (by omega))
      · exact le_rfl
  have hsum : ∑ i ∈ Finset.range m, (ϑ i (t (i + 1)) - ϑ i (t i)) =
      ∑ i ∈ Finset.range m, (Θ (t (i + 1)) - Θ (t i)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have him := Finset.mem_range.1 hi
    have hI : Icc (t i) (t (i + 1)) ⊆ Icc A B :=
      Icc_subset_Icc (hAl.trans (hmono' i him.le 0 (Nat.zero_le i)))
        ((hmono' m le_rfl (i + 1) him).trans (hend.le.trans hBl))
    exact sub_eq_sub_of_exp_eq (hmono i him) (hϑc i him) (hΘc.mono hI)
      fun s hs => (hϑ i him s hs).trans (hΘ s (hI hs))
  rw [hsum, Finset.sum_range_sub (fun i => Θ (t i)), hend]
  linarith

end FloerAnalysis
