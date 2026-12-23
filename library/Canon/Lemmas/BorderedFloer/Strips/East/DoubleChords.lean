/-
The chords on the two sheets of a double sheet and in its limit.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.SheetLog

/-!
# Split and shuffled chords

The exponents and arguments of a double sheet fix the chords of its limit.  With one puncture the
chord is split in two; with two punctures two nested chords become interleaved, whichever of them
is at the first puncture.  Conversely split and interleaved chords give exponents of opposite
signs, as matching needs.

## Main results

* `BorderedFloer.Strips.East.split_of_signs`: one puncture.
* `BorderedFloer.Strips.East.nested_of_signs`: two punctures.
* `BorderedFloer.Strips.East.signs_of_split`, `BorderedFloer.Strips.East.signs_of_interleaved`:
  the converse.
-/

open scoped Real
open Set

noncomputable section

namespace BorderedFloer.Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- A chord turns from the angle of its end to that of its start. -/
theorem pi_mul_exponent (c : Fin (4 * k) × Fin (4 * k)) :
    π * exponent H c = H.angle c.1 - H.angle c.2 := by
  rw [exponent, mul_div_cancel₀ _ Real.pi_pos.ne']

/-- A direction of an end strictly inside a chord is that end. -/
theorem eq_angle_inside {i l j : Fin (4 * k)} {t : ℝ} (h1 : H.angle l < t) (h2 : t < H.angle i)
    (hj : Complex.exp ((t : ℂ) * Complex.I) = Complex.exp ((H.angle j : ℂ) * Complex.I)) :
    t = H.angle j ∧ i < j ∧ j < l := by
  have ht := EastInfinity.eq_angle_of_exp_eq
    ⟨(H.angle_spec.2 l).1.trans h1, (h2.trans (H.angle_spec.2 i).2).le⟩ hj
  exact ⟨ht, H.angle_spec.1.lt_iff_gt.1 (ht ▸ h2), H.angle_spec.1.lt_iff_gt.1 (ht ▸ h1)⟩

/-- **One puncture: the chord is split.**  The pieces have the exponents of the two sheets. -/
theorem split_of_signs {i l j : Fin (4 * k)} {θ γ : ℝ} (h : i < l)
    (hθ : Complex.exp ((H.angle l : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I))
    (hj : Complex.exp (((θ + π * (exponent H (i, l) - γ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((H.angle j : ℂ) * Complex.I))
    (hs : (exponent H (i, l) - γ) * (0 - γ) < 0) :
    i < j ∧ j < l ∧ exponent H (i, j) = γ ∧ exponent H (j, l) = exponent H (i, l) - γ := by
  have hπ := Real.pi_pos
  have he := pi_mul_exponent (H := H) (i, l)
  have e1 := pi_mul_exponent (H := H) (i, j)
  have e2 := pi_mul_exponent (H := H) (j, l)
  simp only at he e1 e2
  have hlt : H.angle l < H.angle i := H.angle_spec.1 h
  obtain ⟨h1, h2⟩ : 0 < γ ∧ 0 < exponent H (i, l) - γ := by
    rcases mul_neg_iff.1 hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨by linarith, ha⟩
    · nlinarith
  have hj' : Complex.exp (((H.angle l + π * (exponent H (i, l) - γ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((H.angle j : ℂ) * Complex.I) := by
    rw [← hj]
    push_cast [add_mul, Complex.exp_add]
    rw [hθ]
  obtain ⟨ht, hij, hjl⟩ := eq_angle_inside (i := i) (l := l) (by nlinarith) (by nlinarith) hj'
  exact ⟨hij, hjl, mul_left_cancel₀ hπ.ne' (by linarith),
    mul_left_cancel₀ hπ.ne' (by linarith)⟩

/-- **Two punctures: nested chords become interleaved.** -/
theorem nested_of_signs {i₁ l₁ i₂ l₂ : Fin (4 * k)} {θ γ : ℝ} (h₁ : i₁ < l₁) (h₂ : i₂ < l₂)
    (hθ : Complex.exp ((H.angle l₁ : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I))
    (hl : Complex.exp ((H.angle l₂ : ℂ) * Complex.I) =
      Complex.exp (((θ + π * (exponent H (i₁, l₁) - γ) : ℝ) : ℂ) * Complex.I))
    (hs : (exponent H (i₁, l₁) - γ) * (exponent H (i₂, l₂) - γ) < 0) :
    ((i₁ < i₂ ∧ l₂ < l₁) ∨ (i₂ < i₁ ∧ l₁ < l₂)) ∧
      exponent H (i₂, l₁) = exponent H (i₁, l₁) + exponent H (i₂, l₂) - γ ∧
      exponent H (i₁, l₂) = γ := by
  have hπ := Real.pi_pos
  have ha := pi_mul_exponent (H := H) (i₁, l₁)
  have hb := pi_mul_exponent (H := H) (i₂, l₂)
  have e1 := pi_mul_exponent (H := H) (i₂, l₁)
  have e2 := pi_mul_exponent (H := H) (i₁, l₂)
  simp only at ha hb e1 e2
  set a := exponent H (i₁, l₁)
  set b := exponent H (i₂, l₂)
  have hlt₁ : H.angle l₁ < H.angle i₁ := H.angle_spec.1 h₁
  have hlt₂ : H.angle l₂ < H.angle i₂ := H.angle_spec.1 h₂
  have ha0 : 0 < a := by nlinarith
  have hb0 : 0 < b := by nlinarith
  have hl' : Complex.exp (((H.angle l₁ + π * (a - γ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((H.angle l₂ : ℂ) * Complex.I) := by
    rw [hl]
    push_cast [add_mul, Complex.exp_add]
    rw [hθ]
  have heq : H.angle l₂ = H.angle l₁ + π * (a - γ) ∧
      ((i₁ < i₂ ∧ l₂ < l₁) ∨ (i₂ < i₁ ∧ l₁ < l₂)) := by
    rcases mul_neg_iff.1 hs with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · obtain ⟨ht, -, hll⟩ := eq_angle_inside (i := i₁) (l := l₁) (by nlinarith) (by nlinarith) hl'
      exact ⟨ht.symm, Or.inl ⟨H.angle_spec.1.lt_iff_gt.1 (by nlinarith), hll⟩⟩
    · have hl'' : Complex.exp (((H.angle l₂ + π * (γ - a) : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((H.angle l₁ : ℂ) * Complex.I) := by
        push_cast [add_mul, Complex.exp_add] at hl' ⊢
        rw [← hl', mul_assoc, ← Complex.exp_add]
        ring_nf
        simp
      obtain ⟨ht, -, hll⟩ := eq_angle_inside (i := i₂) (l := l₂) (by nlinarith) (by nlinarith) hl''
      exact ⟨by linarith, Or.inr ⟨H.angle_spec.1.lt_iff_gt.1 (by nlinarith), hll⟩⟩
  exact ⟨heq.2, mul_left_cancel₀ hπ.ne' (by linarith [heq.1]),
    mul_left_cancel₀ hπ.ne' (by linarith [heq.1])⟩

/-- **A split chord has exponents of opposite signs.** -/
theorem signs_of_split {i j l : Fin (4 * k)} (h₁ : i < j) (h₂ : j < l) :
    exponent H (i, l) - exponent H (i, j) = exponent H (j, l) ∧
      (exponent H (i, l) - exponent H (i, j)) * (0 - exponent H (i, j)) < 0 := by
  have a1 := H.angle_spec.1 h₁
  have a2 := H.angle_spec.1 h₂
  refine ⟨by simp [exponent]; ring, mul_neg_of_pos_of_neg ?_ ?_⟩
  · rw [exponent, exponent, sub_pos]
    exact (div_lt_div_iff_of_pos_right Real.pi_pos).2 (by dsimp only; linarith)
  · rw [zero_sub, neg_lt_zero]
    exact div_pos (sub_pos.2 a1) Real.pi_pos

/-- **Interleaved chords have exponents of opposite signs** against the nested pair. -/
theorem signs_of_interleaved {i i' j j' : Fin (4 * k)} (h₁ : i < i') (h₂ : j < j') :
    exponent H (i, j') + exponent H (i', j) - exponent H (i, j) = exponent H (i', j') ∧
      (exponent H (i, j') - exponent H (i, j)) * (exponent H (i', j) - exponent H (i, j)) < 0 := by
  have a1 := H.angle_spec.1 h₁
  have a2 := H.angle_spec.1 h₂
  refine ⟨by simp [exponent]; ring, mul_neg_of_pos_of_neg ?_ ?_⟩
  · rw [exponent, exponent, sub_pos]
    exact (div_lt_div_iff_of_pos_right Real.pi_pos).2 (by dsimp only; linarith)
  · rw [exponent, exponent, sub_neg]
    exact (div_lt_div_iff_of_pos_right Real.pi_pos).2 (by dsimp only; linarith)

end BorderedFloer.Strips.East
