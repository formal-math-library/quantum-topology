/-
The shape of the conormal differential of an ellipse.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.Differential
import Canon.Lemmas.ContactCurves.ConormalDGA.Lengths

/-!
# The differential of the ellipse

* `ContactCurves.ConormalDGA.apply_short_mem`, `ContactCurves.ConormalDGA.apply_long_mem`:
  the differential of a short chord is a scalar, that of a long one is linear in the short chords.
-/

noncomputable section

namespace ContactCurves.ConormalDGA

open KnotContact

variable {J : Phase → Phase →L[ℝ] Phase}
  {d : ReebChord ellipse → FreeAlgebra Coefficient (ReebChord ellipse)}

/-- The differential of a short axis of the ellipse is a scalar. -/
theorem apply_short_mem (h : IsConormalDifferential ellipse J d) {c : ReebChord ellipse}
    (hc : c.degree = 1) :
    d c ∈ Set.range (algebraMap Coefficient (FreeAlgebra Coefficient (ReebChord ellipse))) := by
  refine Submodule.mem_span_singleton.1 (Submodule.span_mono ?_ (apply_mem_span_short_words h c))
    |>.imp fun a ha => by rw [← ha, Algebra.smul_def, mul_one]
  rintro w ⟨l, hl, -, rfl⟩
  rcases l with - | ⟨b, l⟩
  · simp
  · simp only [List.map_cons, List.sum_cons, hc] at hl
    have := one_le_degree b
    omega

/-- The differential of a long axis of the ellipse is linear in the short axes. -/
theorem apply_long_mem (h : IsConormalDifferential ellipse J d) {c : ReebChord ellipse}
    (hc : c.degree = 2) :
    d c ∈ Submodule.span Coefficient
      ((FreeAlgebra.ι Coefficient) '' {b : ReebChord ellipse | b.degree = 1}) := by
  refine Submodule.span_mono ?_ (apply_mem_span_short_words h c)
  rintro w ⟨l, hl, -, rfl⟩
  rcases l with - | ⟨b, - | ⟨b', l⟩⟩
  · simp [hc] at hl
  · exact ⟨b, by simpa [hc] using hl, by simp⟩
  · simp only [List.map_cons, List.sum_cons, hc] at hl
    have := one_le_degree b
    have := one_le_degree b'
    omega

end ContactCurves.ConormalDGA

end
