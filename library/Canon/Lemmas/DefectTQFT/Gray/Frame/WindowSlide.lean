import Canon.Lemmas.DefectTQFT.Gray.Grid.Collapse

/-!
# Sliding a window

A window `[l, u]` inside `[0, w]` slides by any amount that keeps it away from the two ends,
through increasing piecewise affine maps of the line that depend piecewise affinely on the amount
and are the identity outside `[0, w]`: the translation, held between a lower and an upper bound.

## Main definitions and results

* `DefectTQFT.windowSlide`, `DefectTQFT.isPiecewiseAffine_windowSlide`,
  `DefectTQFT.strictMono_windowSlide`.
* `DefectTQFT.windowSlide_eq_add`: on a window it is the translation.
* `DefectTQFT.ramp_windowSlide`: it carries the ramp of a window to that of the slid window.
-/

noncomputable section

namespace DefectTQFT

/-- The translation by `d`, held between two bounds which are the identity outside `[0, w]` and
there have slopes `1 / 8` and `8`. -/
def windowSlide (w d y : ℝ) : ℝ :=
  max (min y (max (y * 8⁻¹) (w - 8 * (w - y))))
    (min (y + d) (max y (min (8 * y) (w - (w - y) * 8⁻¹))))

/-- Sliding is piecewise affine in the amount and the point together. -/
theorem isPiecewiseAffine_windowSlide (w : ℝ) :
    IsPiecewiseAffine fun z : ℝ × ℝ => windowSlide w z.1 z.2 := by
  have hy : IsPiecewiseAffine fun z : ℝ × ℝ => z.2 := IsPiecewiseAffine.snd
  exact (hy.min ((hy.mul_const _).max ((IsPiecewiseAffine.const w).sub
      (((IsPiecewiseAffine.const w).sub hy).const_mul 8)))).max
    ((hy.add IsPiecewiseAffine.fst).min (hy.max ((hy.const_mul 8).min
      ((IsPiecewiseAffine.const w).sub (((IsPiecewiseAffine.const w).sub hy).mul_const _)))))

/-- Sliding is increasing. -/
theorem strictMono_windowSlide (w d : ℝ) : StrictMono (windowSlide w d) := fun x y h => by
  simp only [windowSlide]
  refine max_lt_max ?_ ?_
  · exact min_lt_min h (max_lt_max (by linarith) (by linarith))
  · exact min_lt_min (by linarith) (max_lt_max h (min_lt_min (by linarith) (by linarith)))

/-- Before `0` nothing moves. -/
theorem windowSlide_of_nonpos (w d : ℝ) {y : ℝ} (hy : y ≤ 0) :
    windowSlide w d y = y := by
  simp only [windowSlide]
  have h1 : y ≤ y * 8⁻¹ := by linarith
  have h2 : 8 * y ≤ y := by linarith
  rw [min_eq_left (le_max_of_le_left h1), max_eq_left ((min_le_right _ _).trans
    (max_le le_rfl ((min_le_left _ _).trans h2)))]

/-- After `w` nothing moves. -/
theorem windowSlide_of_ge (w d : ℝ) {y : ℝ} (hy : w ≤ y) :
    windowSlide w d y = y := by
  simp only [windowSlide]
  have h1 : y ≤ w - 8 * (w - y) := by linarith
  have h2 : w - (w - y) * 8⁻¹ ≤ y := by linarith
  rw [min_eq_left (le_max_of_le_right h1), max_eq_left ((min_le_right _ _).trans
    (max_le le_rfl ((min_le_right _ _).trans h2)))]

/-- Sliding by nothing is the identity. -/
theorem windowSlide_zero (w y : ℝ) : windowSlide w 0 y = y := by
  simp only [windowSlide, add_zero]
  rw [min_eq_left (le_max_left y _), max_eq_right (min_le_left _ _)]

/-- On a point that stays between the bounds sliding is the translation. -/
theorem windowSlide_eq_add {w d y : ℝ} (h₁ : y * 8⁻¹ ≤ y + d) (h₂ : w - 8 * (w - y) ≤ y + d)
    (h₃ : y + d ≤ 8 * y) (h₄ : y + d ≤ w - (w - y) * 8⁻¹) : windowSlide w d y = y + d := by
  simp only [windowSlide]
  rw [min_eq_left (a := y + d) (le_max_of_le_right (le_min h₃ h₄)),
    max_eq_right ((min_le_right _ _).trans (max_le h₁ h₂))]

/-- The ramp of a window becomes the ramp of the slid window. -/
theorem ramp_windowSlide {w d l u : ℝ} (hlu : l < u) (h₁ : l * 8⁻¹ ≤ l + d)
    (h₂ : w - 8 * (w - u) ≤ u + d) (h₃ : l + d ≤ 8 * l) (h₄ : u + d ≤ w - (w - u) * 8⁻¹)
    (y : ℝ) : ramp (l + d) (u + d) (windowSlide w d y) = ramp l u y := by
  refine ramp_map hlu (by linarith) (strictMono_windowSlide w d).monotone (fun x hl hu => ?_) y
  rw [windowSlide_eq_add (by linarith) (by linarith) (by linarith) (by linarith)]
  rw [show u + d - (l + d) = u - l by ring, mul_div_cancel₀ _ (sub_pos.2 hlu).ne']
  ring

/-- Slides of a window of width `1 / 2` inside `[0, 2]` between positions in `[0, 1]`. -/
theorem ramp_windowSlide_two {p p' : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1)
    (y : ℝ) : ramp (1 / 4 + p') (3 / 4 + p') (windowSlide 2 (p' - p) y) =
      ramp (1 / 4 + p) (3 / 4 + p) y := by
  obtain ⟨h0, h1⟩ := hp
  obtain ⟨h0', h1'⟩ := hp'
  have := ramp_windowSlide (w := 2) (d := p' - p) (l := 1 / 4 + p) (u := 3 / 4 + p)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) y
  simpa [show (1 : ℝ) / 4 + p + (p' - p) = 1 / 4 + p' by ring,
    show (3 : ℝ) / 4 + p + (p' - p) = 3 / 4 + p' by ring] using this

end DefectTQFT

end
