import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Holes.Keeping
import Canon.Lemmas.BordismPresentation.GenusZero.PantsReparam
import Canon.Lemmas.BordismPresentation.GenusZero.Motion.Elementary

/-!
# Twists die when the boundary circles are free

A twist in a collar of a hole is undone by letting that hole rotate, and a twist in a collar of
the outer circle by rotating the disc inside it back.

## Main results

* `Canon.HoleLayout.isotopicThrough_turn_one`: turns in collars of the holes.
* `Canon.isotopicThrough_pi_turn_one`: the half turn about `0` after the point reflection.
-/

open Set Metric
open BordismPresentation.GenusZero Surface
open scoped Real

noncomputable section

namespace Canon

variable {ι : Type*} {p : ι → ℂ} {R : ℝ}

/-- A turn of a collar of a hole is isotopic to the identity, the hole rotating. -/
theorem HoleLayout.isotopicThrough_turn_one (hp : HoleLayout p R) (j : ι) (θ : ℝ) :
    Homeomorph.IsotopicThrough (keepingGroup p R) (Planar.turnHomeo (p j) θ (1 / 2) (3 / 5)) 1 := by
  have hmem : ∀ φ : ℝ, Planar.turnHomeo (p j) φ (1 / 2) (3 / 5) ∈ keepingGroup p R := by
    intro φ
    have hn : ∀ w, ‖Planar.turn (p j) φ (1 / 2) (3 / 5) w - p j‖ = ‖w - p j‖ :=
      Planar.norm_turn_sub _ _ _ _
    have hfix : ∀ w, 3 / 5 ≤ |‖w - p j‖ - 0| → Planar.turn (p j) φ (1 / 2) (3 / 5) w = w :=
      fun w hw => Planar.turn_of_ge (by norm_num)
        (by rwa [sub_zero, abs_of_nonneg (norm_nonneg _)] at hw)
    refine ⟨fun w => ?_, fun i w => ?_⟩
    · have h := side_eq hn hfix (c' := 0) (r' := R) (.inr (.inl (by
        rw [sub_zero]; linarith [hp.inside j]))) w
      simp only [sub_zero] at h
      exact ⟨h.2, not_lt.symm.trans ((not_congr h.1).trans not_lt)⟩
    · have h := side_eq hn hfix (c' := p i) (r' := 1 / 2) (by
        rcases eq_or_ne i j with rfl | hne
        · exact .inl rfl
        · exact .inr (.inr (.inl (by linarith [hp.sep j i hne.symm])))) w
      exact ⟨h.2, not_lt.symm.trans ((not_congr h.1).trans not_lt)⟩
  refine (Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun x => Planar.turn (p j) ((x.1 : ℝ) * θ) (1 / 2) (3 / 5) x.2, ?_⟩, fun z => ?_,
      fun z => ?_, fun t => ⟨_, hmem ((t : ℝ) * θ), fun z => rfl⟩⟩).symm
  · have := Planar.continuous_profile (1 / 2) (3 / 5)
    unfold Planar.turn
    fun_prop
  · simp [Planar.turn]
  · show Planar.turn (p j) ((1 : ℝ) * θ) _ _ z = Planar.turn (p j) θ _ _ z
    rw [one_mul]

/-- The half turn inside the disc of radius `7/4`, after the point reflection, is isotopic to
the identity, the outer circle rotating, if the holes lie in the disc of radius `8/5`. -/
theorem isotopicThrough_pi_turn_one (hin : ∀ i, ‖p i‖ + 1 / 2 ≤ 8 / 5) :
    Homeomorph.IsotopicThrough (keepingGroup p R)
      (Planar.turnHomeo 0 π (8 / 5) (7 / 4) * Homeomorph.neg ℂ) 1 := by
  let G : ℝ → ℂ ≃ₜ ℂ := fun s =>
    (Planar.turnHomeo 0 (s * π) (8 / 5) (7 / 4)).trans (Homeomorph.mulLeft₀
      (Complex.exp (((-(s * π) : ℝ) : ℂ) * Complex.I)) (Complex.exp_ne_zero _))
  have hG : ∀ s z, G s z = Complex.exp (((-(s * π) : ℝ) : ℂ) * Complex.I) *
      Planar.turn 0 (s * π) (8 / 5) (7 / 4) z := fun s z => rfl
  have hn : ∀ s z, ‖G s z‖ = ‖z‖ := fun s z => by
    rw [hG, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    simpa using Planar.norm_turn_sub 0 (s * π) (8 / 5) (7 / 4) z
  have hfix : ∀ s i z, ‖z - p i‖ ≤ 1 / 2 → G s z = z := fun s i z hz => by
    have h := norm_le_norm_add_norm_sub' z (p i)
    rw [hG, Planar.turn_of_le (by norm_num) (by rw [sub_zero]; linarith [hin i]), zero_add,
      sub_zero, mul_left_comm, ← Complex.exp_add]
    push_cast
    rw [neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
  have hmem : ∀ s, G s ∈ keepingGroup p R := fun s => by
    refine ⟨fun z => by rw [hn]; exact ⟨Iff.rfl, Iff.rfl⟩, fun i z => ?_⟩
    by_cases h : ‖z - p i‖ ≤ 1 / 2
    · rw [hfix s i z h]; exact ⟨Iff.rfl, Iff.rfl⟩
    · have h' : ¬‖G s z - p i‖ ≤ 1 / 2 := fun h' =>
        h (by rwa [(G s).injective (hfix s i _ h')] at h')
      exact ⟨iff_of_false h' h, iff_of_true (not_le.1 h').le (not_le.1 h).le⟩
  refine (Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun x => Complex.exp (((-((x.1 : ℝ) * π) : ℝ) : ℂ) * Complex.I) *
        Planar.turn 0 ((x.1 : ℝ) * π) (8 / 5) (7 / 4) x.2, ?_⟩,
      fun z => ?_, fun z => ?_, fun t => ⟨G t, hmem t, fun z => rfl⟩⟩).symm
  · have := Planar.continuous_profile (8 / 5) (7 / 4)
    unfold Planar.turn
    fun_prop
  · simp [Planar.turn]
  · show _ = Planar.turn 0 π (8 / 5) (7 / 4) (-z)
    simp [Planar.turn, Complex.exp_neg, Complex.exp_pi_mul_I]

/-- Conjugation by the point reflection keeps the discs of a layout symmetric about `0`. -/
theorem neg_conj_mem_keepingGroup (e : ι → ι) (he : ∀ i, p (e i) = -p i) {f : ℂ ≃ₜ ℂ}
    (hf : f ∈ keepingGroup p R) :
    Homeomorph.neg ℂ * f * Homeomorph.neg ℂ ∈ keepingGroup p R := by
  refine ⟨fun z => ?_, fun i z => ?_⟩
  · simpa using hf.1 (-z)
  · have h := hf.2 (e i) (-z)
    rw [he, sub_neg_eq_add, sub_neg_eq_add, show -z + p i = -(z - p i) by ring, norm_neg,
      show f (-z) + p i = -(-f (-z) - p i) by ring, norm_neg] at h
    exact h

/-- Isotopies are carried along by the point reflection. -/
theorem isotopicThrough_neg_conj (e : ι → ι) (he : ∀ i, p (e i) = -p i) {f g : ℂ ≃ₜ ℂ}
    (h : Homeomorph.IsotopicThrough (keepingGroup p R) f g) :
    Homeomorph.IsotopicThrough (keepingGroup p R) (Homeomorph.neg ℂ * f * Homeomorph.neg ℂ)
      (Homeomorph.neg ℂ * g * Homeomorph.neg ℂ) := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
  refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun x => -F (x.1, -x.2), by fun_prop⟩, fun z => ?_,
    fun z => ?_, fun t => ?_⟩
  · simp [h0]
  · simp [h1]
  · obtain ⟨k, hk, hkF⟩ := hF t
    exact ⟨_, neg_conj_mem_keepingGroup e he hk, fun z => by simp [hkF]⟩

end Canon

end
