import Canon.Lemmas.CobordismLow.Sites.BirthLevels

/-!
# Two critical points of a function with positive third derivative

Such a function has at most two critical points; between them it decreases, outside it increases.

## Main results

* `CobordismLow.Sites.eq_or_eq_of_deriv_eq_zero`, `exists_two_critical`: the critical points.
* `CobordismLow.Sites.strictMonoOn_Iic_critical`, `strictMonoOn_Ici_critical`, `value_lt_value`:
  the values.
-/

open Set

namespace CobordismLow.Sites

variable {f : ℝ → ℝ} {c₁ c₂ : ℝ} (hf : ContDiff ℝ 3 f) (h3 : ∀ x, 0 < iteratedDeriv 3 f x)
include hf h3

/-- Strictly between two critical points the slope is negative. -/
theorem deriv_neg_of_mem_Ioo (hc : c₁ < c₂) (h₁ : deriv f c₁ = 0) (h₂ : deriv f c₂ = 0) {x : ℝ}
    (hx : x ∈ Ioo c₁ c₂) : deriv f x < 0 := by
  have h := (strictConvexOn_deriv hf h3).lt_on_openSegment trivial trivial hc.ne
    (by rwa [openSegment_eq_Ioo hc])
  rwa [h₁, h₂, max_self] at h

/-- There are no other critical points. -/
theorem eq_or_eq_of_deriv_eq_zero (hc : c₁ < c₂) (h₁ : deriv f c₁ = 0) (h₂ : deriv f c₂ = 0)
    {x : ℝ} (hx : deriv f x = 0) : x = c₁ ∨ x = c₂ := by
  rcases lt_trichotomy x c₁ with h | h | h
  · exact absurd hx (deriv_pos_of_outside hf h3 hc h₁ h₂ (Or.inl h)).ne'
  · exact Or.inl h
  · rcases lt_trichotomy x c₂ with h' | h' | h'
    · exact absurd hx (deriv_neg_of_mem_Ioo hf h3 hc h₁ h₂ ⟨h, h'⟩).ne
    · exact Or.inr h'
    · exact absurd hx (deriv_pos_of_outside hf h3 hc h₁ h₂ (Or.inr h')).ne'

/-- The value at the first critical point is the greater. -/
theorem value_lt_value (hc : c₁ < c₂) (h₁ : deriv f c₁ = 0) (h₂ : deriv f c₂ = 0) :
    f c₂ < f c₁ :=
  strictAntiOn_of_deriv_neg (convex_Icc c₁ c₂) hf.continuous.continuousOn
    (fun x hx ↦ deriv_neg_of_mem_Ioo hf h3 hc h₁ h₂ (by rwa [interior_Icc] at hx))
    (left_mem_Icc.2 hc.le) (right_mem_Icc.2 hc.le) hc

/-- Left of the critical points the function increases. -/
theorem strictMonoOn_Iic_critical (hc : c₁ < c₂) (h₁ : deriv f c₁ = 0) (h₂ : deriv f c₂ = 0) :
    StrictMonoOn f (Iic c₁) :=
  strictMonoOn_of_deriv_pos (convex_Iic _) hf.continuous.continuousOn fun x hx ↦
    deriv_pos_of_outside hf h3 hc h₁ h₂ (Or.inl (by rwa [interior_Iic] at hx))

/-- Right of the critical points the function increases. -/
theorem strictMonoOn_Ici_critical (hc : c₁ < c₂) (h₁ : deriv f c₁ = 0) (h₂ : deriv f c₂ = 0) :
    StrictMonoOn f (Ici c₂) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) hf.continuous.continuousOn fun x hx ↦
    deriv_pos_of_outside hf h3 hc h₁ h₂ (Or.inr (by rwa [interior_Ici] at hx))

omit h3 in
/-- A slope positive at both ends and somewhere negative between has two zeros between them. -/
theorem exists_two_critical {p q X : ℝ} (hp : 0 < deriv f p) (hq : 0 < deriv f q)
    (hX : X ∈ Icc p q) (hneg : deriv f X < 0) :
    ∃ a b, p < a ∧ a < b ∧ b < q ∧ deriv f a = 0 ∧ deriv f b = 0 := by
  have hc : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  obtain ⟨a, ha, ea⟩ := intermediate_value_Ioo' hX.1 hc.continuousOn ⟨hneg, hp⟩
  obtain ⟨b, hb, eb⟩ := intermediate_value_Ioo hX.2 hc.continuousOn ⟨hneg, hq⟩
  exact ⟨a, b, ha.1, ha.2.trans hb.1, hb.2, ea, eb⟩

end CobordismLow.Sites
