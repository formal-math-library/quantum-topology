/-
Solutions of nearly holomorphic equations on half cylinders.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Halving

/-!
# Solutions on half cylinders

A solution on a half cylinder of an equation that is near `∂ₛ f + i ∂ₜ f + A f = 0`, with a
nondegenerate loop `A` of symmetric maps, decays exponentially if it grows slowly.

## Main results

* `FloerAnalysis.exists_forall_norm_le_exp`: solutions that grow slowly decay exponentially.
-/

open Complex EmbeddedContact.Ends FarFloer.Taubes Set
open scoped ContDiff

noncomputable section

namespace FloerAnalysis

/-- A function that is at most half its bound in the middle of pieces of length `2 L` decays
exponentially if it grows slowly. -/
private theorem exists_forall_le_exp {X : Type*} {L δ R C : ℝ} (hδ : 0 < δ)
    (hδL : Real.exp (δ * L) ≤ 3 / 2) {u p : X → ℝ}
    (hu : ∀ x, R < p x → u x ≤ C * Real.exp (δ * p x))
    (hL : ∀ x, R + L < p x → ∀ a, (∀ y, |p y - p x| < L → u y ≤ a) → u x ≤ a / 2) :
    ∃ C', ∀ x, R < p x → u x ≤ C' * Real.exp (-δ * p x) := by
  set C₀ := |C| * Real.exp (2 * δ * (R + L))
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨C₀, fun z hz => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨ν, hν, hνz⟩ : ∃ ν > 0, ν * Real.exp (δ * p z) = ε :=
    ⟨ε / Real.exp (δ * p z), by positivity, by field_simp⟩
  set g : ℝ → ℝ := fun s => C₀ * Real.exp (-δ * s) + ν * Real.exp (δ * s)
  have hg (s : ℝ) : 0 < g s := by positivity
  have hgL {s t : ℝ} (h : |s - t| < L) : g s ≤ 3 / 2 * g t := by
    have h1 := abs_lt.1 h
    have h2 : Real.exp (-δ * s) ≤ 3 / 2 * Real.exp (-δ * t) := by
      rw [show -δ * s = δ * (t - s) + -δ * t by ring, Real.exp_add]
      gcongr
      exact (Real.exp_le_exp.2 (by gcongr; linarith)).trans hδL
    have h3 : Real.exp (δ * s) ≤ 3 / 2 * Real.exp (δ * t) := by
      rw [show δ * s = δ * (s - t) + δ * t by ring, Real.exp_add]
      gcongr
      exact (Real.exp_le_exp.2 (by gcongr; linarith)).trans hδL
    have h4 := mul_le_mul_of_nonneg_left h2 hC₀
    have h5 := mul_le_mul_of_nonneg_left h3 hν.le
    simp only [g]
    linarith
  have h1 (n : ℕ) : ∀ w, R < p w → u w ≤ max 1 ((3 / 4) ^ n * (|C| / ν)) * g (p w) := by
    induction n with
    | zero =>
      intro w hw
      have h2 : C * Real.exp (δ * p w) ≤ |C| / ν * (ν * Real.exp (δ * p w)) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hν.ne']
        gcongr
        exact le_abs_self C
      refine (hu w hw).trans (h2.trans ?_)
      rw [pow_zero, one_mul]
      gcongr
      · exact le_max_right _ _
      · exact le_add_of_nonneg_left (by positivity)
    | succ n ih =>
      intro w hw
      rcases le_or_gt (p w) (R + L) with h2 | h2
      · have h3 : C * Real.exp (δ * p w) ≤ C₀ * Real.exp (-δ * p w) := by
          rw [mul_assoc, ← Real.exp_add]
          gcongr
          · exact le_abs_self C
          · nlinarith
        refine (hu w hw).trans (h3.trans ?_)
        refine (le_add_of_nonneg_right (by positivity : 0 ≤ ν * Real.exp (δ * p w))).trans ?_
        exact le_mul_of_one_le_left (hg _).le (le_max_left _ _)
      · have h3 := hL w h2 _ fun x hx => (ih x (by linarith [(abs_lt.1 hx).1])).trans
          (mul_le_mul_of_nonneg_left (hgL hx) (by positivity))
        refine h3.trans ?_
        rw [mul_div_assoc, mul_div_right_comm, ← mul_assoc]
        gcongr
        rw [pow_succ, max_mul_of_nonneg _ _ (by norm_num)]
        refine max_le_max (by norm_num) (le_of_eq (by ring))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (3 / 4) ^ n * (|C| / ν) ≤ 1 := by
    have k1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num)).mul_const (|C| / ν)
    rw [zero_mul] at k1
    exact (k1.eventually_le_const one_pos).exists
  have h2 := h1 n z hz
  rw [max_eq_left hn, one_mul] at h2
  exact h2.trans_eq (by rw [← hνz])

/-- **Solutions on a half cylinder** that grow slowly decay exponentially. -/
theorem exists_forall_norm_le_exp {A : ℝ → ℂ →L[ℝ] ℂ} (hA : IsSymmetricLoop A)
    (hn : IsNondegeneratePotential A) :
    ∃ δ > 0, ∃ ε > 0, ∀ (σ : ℤˣ) (R : ℝ) (f : ℂ → ℂ), ContDiffOn ℝ ∞ f {z | R < σ * z.re} →
      (∀ z, f (z + I) = f z) →
      (∀ z, R < σ * z.re → ‖fderiv ℝ f z 1 + I * fderiv ℝ f z I + A z.im (f z)‖ ≤
        ε * (‖f z‖ + ‖fderiv ℝ f z‖)) →
      (∃ C, ∀ z, R < σ * z.re → ‖f z‖ ≤ C * Real.exp (δ * |z.re|)) →
        ∃ C, ∀ z, R < σ * z.re → ‖f z‖ ≤ C * Real.exp (-δ * |z.re|) := by
  obtain ⟨L, η, ε, _, hL, hη, hε, h1⟩ := exists_halving (B := fun _ => A)
    (hA.contDiff.continuous.comp continuous_snd) fun _ _ => ⟨hA, hn⟩
  have hδL : Real.exp (Real.log (3 / 2) / L * L) ≤ 3 / 2 := by
    rw [div_mul_cancel₀ _ hL.ne', Real.exp_log (by norm_num)]
  have hδ : 0 < Real.log (3 / 2) / L := div_pos (Real.log_pos (by norm_num)) hL
  set δ := Real.log (3 / 2) / L
  refine ⟨δ, hδ, min η ε, lt_min hη hε, fun σ R f hf hfp hfe ⟨C, hC⟩ => ?_⟩
  have hσ : |(σ : ℝ)| = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hre {z : ℂ} (hz : R < σ * z.re) : σ * z.re ≤ |z.re| ∧ |z.re| ≤ σ * z.re + 2 * |R| := by
    have h2 : |z.re| = |σ * z.re| := by rw [abs_mul, hσ, one_mul]
    rw [h2]
    refine ⟨le_abs_self _, abs_le.2 ⟨?_, ?_⟩⟩
    · linarith [neg_abs_le R]
    · linarith [abs_nonneg R]
  have hu (z : ℂ) (hz : R < σ * z.re) :
      ‖f z‖ ≤ |C| * Real.exp (2 * δ * |R|) * Real.exp (δ * (σ * z.re)) := by
    refine (hC z hz).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    · exact le_abs_self C
    · nlinarith [(hre hz).2]
  obtain ⟨C', hC'⟩ := exists_forall_le_exp hδ hδL hu fun z hz a ha => by
    have h2 {w : ℂ} (hw : |w.re| < L) : |σ * (w + z.re).re - σ * z.re| < L := by
      rwa [← mul_sub, add_re, ofReal_re, add_sub_cancel_right, abs_mul, hσ, one_mul]
    have h3 {w : ℂ} (hw : |w.re| < L) : R < σ * (w + z.re).re := by
      linarith [(abs_lt.1 (h2 hw)).1]
    have h4 := h1 0 (by simp) (fun w => f (w + z.re)) a 0 le_rfl
      (hf.comp (by fun_prop) fun w => h3) (fun w => by rw [add_right_comm, hfp])
      (fun w hw => ⟨ha _ (h2 hw), ?_⟩) (z - z.re) (by simp)
    · simpa using h4
    · have h5 := hfe _ (h3 hw)
      rw [add_im, ofReal_im, add_zero] at h5
      rw [fderiv_comp_add_right, add_zero]
      refine h5.trans ?_
      rw [mul_add]
      gcongr
      · exact min_le_left _ _
      · exact ha _ (h2 hw)
      · exact min_le_right _ _
  refine ⟨|C'| * Real.exp (2 * δ * |R|), fun z hz => (hC' z hz).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  · exact le_abs_self C'
  · nlinarith [(hre hz).2]

end FloerAnalysis
