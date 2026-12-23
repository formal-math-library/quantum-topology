/-
The finger of a stabilisation: the strand that leaves the junction inside the fold.
-/
import Canon.Lemmas.Braid.ConfLoop.Finger

/-!
# The finger of a stabilisation: two further positions of the junction

For the slices `Braid.FingerSlices` of a finger, the window after the junction
(`Braid.FingerSlices.lStabEquiv_of_after`) asks that, shortly after the angle `θB`, the
segment from the axis point to the strand `Y` misses the tether from the strand `X` to the base
point.  This holds in two positions of the strand `Y` that are read off the polygonal picture:

* `Braid.FingerSlices.after_of_inside`: the strand `Y` stays in the triangle spanned by the axis
  point, the strand `X` and the base point, and this triangle is not degenerate;
* `Braid.FingerSlices.exists_after_of_collinear`: the base point lies between the axis point and
  the strand `X`.

The two forms of the finger lemma that follow (`Braid.FingerSlices.lStabEquiv_of_inside`,
`Braid.FingerSlices.lStabEquiv_of_collinear`) are in
`Canon/Lemmas/Braid/ConfLoop/LabelledFinger.lean`.
-/

open Set

namespace Braid

namespace FingerSlices

variable {m : ℕ} {r z : Fin (m + 2) → ℝ → ℝ} {r' z' : Fin (m + 1) → ℝ → ℝ}
  {e : Fin (m + 1) → Fin (m + 2)} {k : Fin (m + 1)} {X Y : Fin (m + 2)}
  {q θA θB θC : ℝ} {ρ ζ : ℝ → ℝ}

/-- **Inside implies after.** If, shortly after the angle of `B`, the point `Y` lies in the
triangle spanned by the axis point, the point `X` and the base point, and this triangle is not
degenerate, the segment from the axis point to `Y` misses the tether from `X` to the base
point. -/
theorem after_of_inside (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ) {δ : ℝ}
    (hdet : ∀ θ, θB < θ → θ ≤ θB + δ → θ ≤ θC →
      r X θ * (ζ θ - q) - (z X θ - q) * ρ θ ≠ 0)
    (hin : ∀ θ, θB < θ → θ ≤ θB + δ → θ ≤ θC → ∃ u v, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 ∧
      r Y θ = u * r X θ + v * ρ θ ∧ z Y θ - q = u * (z X θ - q) + v * (ζ θ - q)) :
    ∀ θ, θB < θ → θ ≤ θB + δ → θ ≤ θC → ∀ c, 0 ≤ c → c ≤ 1 → ∀ c', 0 ≤ c' → c' ≤ 1 →
      c * r Y θ = (1 - c') * r X θ + c' * ρ θ →
      q + c * (z Y θ - q) = (1 - c') * z X θ + c' * ζ θ → False := by
  intro θ hθ hθδ hθC c hc0 hc1 c' hc'0 hc'1 h1 h2
  obtain ⟨u, v, hu, hv, huv, hr, hz⟩ := hin θ hθ hθδ hθC
  have hd := hdet θ hθ hθδ hθC
  -- the two coordinates of the point of the tether in the basis `X - Q`, `base - Q`
  have ha : (c * u - (1 - c')) * (r X θ * (ζ θ - q) - (z X θ - q) * ρ θ) = 0 := by
    linear_combination (ζ θ - q) * h1 - ρ θ * h2 - c * (ζ θ - q) * hr + c * ρ θ * hz
  have hb : (c * v - c') * (r X θ * (ζ θ - q) - (z X θ - q) * ρ θ) = 0 := by
    linear_combination r X θ * h2 - (z X θ - q) * h1 - c * r X θ * hz + c * (z X θ - q) * hr
  have ha' : c * u = 1 - c' := by
    rcases mul_eq_zero.mp ha with h0 | h0
    · linarith
    · exact absurd h0 hd
  have hb' : c * v = c' := by
    rcases mul_eq_zero.mp hb with h0 | h0
    · linarith
    · exact absurd h0 hd
  have hc : c = 1 := by
    by_contra hne
    have hlt : c < 1 := lt_of_le_of_ne hc1 hne
    nlinarith [mul_nonneg hc0 (sub_nonneg.mpr huv)]
  subst hc
  have hθ' := (h.tether_BC θ ⟨hθ.le, hθC⟩ Y h.ne_finger.symm c' hc'0 hc'1 (by linarith)
    (by linarith)).2
  exact hθ.ne' hθ'

/-- **Collinear implies after.** If, shortly after the angle of `B`, the base point lies
between the axis point and the point `X`, and the points `X` and `Y` are at different places at
the angle of `B`, then on a possibly shorter interval after the angle of `B` the segment from
the axis point to `Y` misses the tether from `X` to the base point. -/
theorem exists_after_of_collinear (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ) {δ : ℝ}
    (hδ : 0 < δ) (hXY : r X θB ≠ r Y θB ∨ z X θB ≠ z Y θB)
    (hcol : ∀ θ, θB ≤ θ → θ ≤ θB + δ → θ ≤ θC → ∃ c, 0 ≤ c ∧ c ≤ 1 ∧ ρ θ = c * r X θ ∧
      ζ θ - q = c * (z X θ - q)) :
    ∃ δ', 0 < δ' ∧ δ' ≤ δ ∧ ∀ θ, θB < θ → θ ≤ θB + δ' → θ ≤ θC → ∀ c, 0 ≤ c → c ≤ 1 →
      ∀ c', 0 ≤ c' → c' ≤ 1 → c * r Y θ = (1 - c') * r X θ + c' * ρ θ →
      q + c * (z Y θ - q) = (1 - c') * z X θ + c' * ζ θ → False := by
  have hBmem : θB ∈ Icc 0 (2 * Real.pi) :=
    ⟨(h.pos_A.trans h.lt_AB).le, (h.lt_BC.trans h.lt_C).le⟩
  -- at the angle of `B` the point `Y` is strictly nearer to the axis than `X`
  have hlt : r Y θB < r X θB := by
    obtain ⟨c, hc0, hc1, hr, hz⟩ := hcol θB le_rfl (by linarith) h.lt_BC.le
    have hX := h.radius_pos X θB hBmem
    rw [h.base_B.1] at hr
    rw [h.base_B.2] at hz
    have hc : c < 1 := by
      by_contra hne
      have hc' : c = 1 := le_antisymm hc1 (not_lt.mp hne)
      subst hc'
      rcases hXY with h' | h'
      · exact h' (by linarith)
      · exact h' (by linarith)
    nlinarith
  -- and this stays true shortly after
  have hcont : Continuous fun θ => r X θ - r Y θ :=
    (h.continuous_radius X).sub (h.continuous_radius Y)
  have hopen : IsOpen {θ | 0 < r X θ - r Y θ} := isOpen_lt continuous_const hcont
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen θB (by simpa using hlt)
  refine ⟨min δ (ε / 2), lt_min hδ (by positivity), min_le_left _ _, ?_⟩
  intro θ hθ hθδ hθC c hc0 hc1 c' hc'0 hc'1 h1 h2
  have hθmem : θ ∈ Icc 0 (2 * Real.pi) := ⟨hBmem.1.trans hθ.le, hθC.trans h.lt_C.le⟩
  have hXpos := h.radius_pos X θ hθmem
  have hYpos := h.radius_pos Y θ hθmem
  have hYX : r Y θ < r X θ := by
    have : θ ∈ Metric.ball θB ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      have := min_le_right δ (ε / 2)
      linarith
    have h3 : 0 < r X θ - r Y θ := hball this
    linarith
  obtain ⟨c₂, hc₂0, hc₂1, hr, hz⟩ := hcol θ hθ.le (hθδ.trans (by
    have := min_le_left δ (ε / 2)
    linarith)) hθC
  have hρ := h.base_pos θ ⟨hθ.le, hθC⟩
  -- the point of the tether is `Q + l (X - Q)`
  have hl1 : c * r Y θ = (1 - c' * (1 - c₂)) * r X θ := by rw [h1, hr]; ring
  have hl2 : c * (z Y θ - q) = (1 - c' * (1 - c₂)) * (z X θ - q) := by
    linear_combination h2 + c' * hz
  have hc₂pos : 0 < c₂ := by
    by_contra hne
    have : c₂ = 0 := le_antisymm (not_lt.mp hne) hc₂0
    rw [this, zero_mul] at hr
    linarith
  have hc₂lt : c₂ < 1 := by
    by_contra hne
    have hc₂ : c₂ = 1 := le_antisymm hc₂1 (not_lt.mp hne)
    subst hc₂
    have : c * r Y θ = r X θ := by rw [hl1]; ring
    nlinarith
  have hlpos : 0 < 1 - c' * (1 - c₂) := by nlinarith
  have hcpos : 0 < c := by
    by_contra hne
    have : c = 0 := le_antisymm (not_lt.mp hne) hc0
    rw [this, zero_mul] at hl1
    nlinarith
  -- `Y = Q + s (X - Q)` with `c₂ ≤ s < 1`, so `Y` is on the tether
  set s : ℝ := (1 - c' * (1 - c₂)) / c with hs
  have hsr : r Y θ = s * r X θ := by
    rw [hs, div_mul_eq_mul_div, eq_div_iff hcpos.ne']
    linarith
  have hsz : z Y θ - q = s * (z X θ - q) := by
    rw [hs, div_mul_eq_mul_div, eq_div_iff hcpos.ne']
    linarith
  have hs1 : s < 1 := by
    by_contra hne
    have : 1 ≤ s := not_lt.mp hne
    nlinarith
  have hs2 : c₂ ≤ s := by
    rw [hs, le_div_iff₀ hcpos]
    nlinarith
  have h1c : 0 < 1 - c₂ := by linarith
  have hθ' := (h.tether_BC θ ⟨hθ.le, hθC⟩ Y h.ne_finger.symm ((1 - s) / (1 - c₂))
    (div_nonneg (by linarith) h1c.le) ((div_le_one h1c).mpr (by linarith)) ?_ ?_).2
  · exact hθ.ne' hθ'
  · rw [hsr, hr]
    field_simp
    ring
  · have hζ : ζ θ = q + c₂ * (z X θ - q) := by linarith
    have hzY : z Y θ = q + s * (z X θ - q) := by linarith
    rw [hzY, hζ]
    field_simp
    ring

end FingerSlices

end Braid
