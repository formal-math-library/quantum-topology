/-
The number of turns of the winding curve across a band.
-/
import Canon.Lemmas.Analysis.SmoothReparametrisation

/-!
# The profile of the winding curve

The curve of a surgery with a large coefficient `p = a + b + 1` crosses a band about the meridian
while it turns `p` times around it.  Its angle is `2 π` times the profile here: a smooth function
that is `0` left of `-δ` and `p` right of `δ`, increases strictly between, and stays strictly
between `a` and `a + 1` on the middle interval `[-ε, ε]`, where the two basepoints lie.  So every
level between `0` and `p` is met exactly once, and those below `a` lie left of the middle.

## Main definitions

* `FloerAnalysis.Surgery.windingTurns`: the profile.

## Main results

* `FloerAnalysis.Surgery.IsMiddle.deriv_windingTurns_pos`: its derivative is positive.
* `FloerAnalysis.Surgery.IsMiddle.windingTurns_mem_middle`: its values in the middle.
* `FloerAnalysis.Surgery.IsMiddle.existsUnique_windingTurns_eq`: every level is met once.
-/

open Set Real

noncomputable section

namespace FloerAnalysis.Surgery

/-- The profile of a winding curve with `a` full turns left of the middle interval, one turn
across the whole band and `b` full turns to the right. -/
def windingTurns (δ ε : ℝ) (a b : ℕ) (θ : ℝ) : ℝ :=
  a * smoothStep (-δ) (-ε) θ + smoothStep (-δ) δ θ + b * smoothStep ε δ θ

/-- The middle interval `[-ε, ε]` lies strictly inside the band `[-δ, δ]`. -/
structure IsMiddle (δ ε : ℝ) : Prop where
  pos : 0 < ε
  lt : ε < δ

/-- The profile is smooth. -/
theorem contDiff_windingTurns (δ ε : ℝ) (a b : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (windingTurns δ ε a b) :=
  ((contDiff_const.mul (contDiff_smoothStep _ _)).add (contDiff_smoothStep _ _)).add
    (contDiff_const.mul (contDiff_smoothStep _ _))

namespace IsMiddle

variable {δ ε : ℝ} (h : IsMiddle δ ε) (a b : ℕ)

include h

/-- Left of the band there are no turns. -/
theorem windingTurns_of_le {θ : ℝ} (hθ : θ ≤ -δ) : windingTurns δ ε a b θ = 0 := by
  have := h.pos
  have := h.lt
  rw [windingTurns, smoothStep_of_le (by linarith) hθ, smoothStep_of_le (by linarith) hθ,
    smoothStep_of_le (by linarith) (by linarith)]
  ring

/-- Right of the band all turns are done. -/
theorem windingTurns_of_ge {θ : ℝ} (hθ : δ ≤ θ) : windingTurns δ ε a b θ = a + b + 1 := by
  have := h.pos
  have := h.lt
  rw [windingTurns, smoothStep_of_ge (by linarith) (by linarith),
    smoothStep_of_ge (by linarith) hθ, smoothStep_of_ge (by linarith) hθ]
  ring

/-- Inside the band the profile increases with positive derivative. -/
theorem deriv_windingTurns_pos {θ : ℝ} (hθ : θ ∈ Ioo (-δ) δ) :
    0 < deriv (windingTurns δ ε a b) θ := by
  have := h.pos
  have := h.lt
  have hd : ∀ {lo hi : ℝ}, DifferentiableAt ℝ (smoothStep lo hi) θ := fun {lo hi} =>
    ((contDiff_smoothStep lo hi).differentiable (by simp)) θ
  have hmono : ∀ {lo hi : ℝ}, lo < hi → 0 ≤ deriv (smoothStep lo hi) θ := fun hlt =>
    (monotone_smoothStep hlt).deriv_nonneg
  have e : deriv (windingTurns δ ε a b) θ = a * deriv (smoothStep (-δ) (-ε)) θ +
      deriv (smoothStep (-δ) δ) θ + b * deriv (smoothStep ε δ) θ :=
    (((hd.hasDerivAt.const_mul (a : ℝ)).add hd.hasDerivAt).add
      (hd.hasDerivAt.const_mul (b : ℝ))).deriv
  rw [e]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg a) (hmono (by linarith)))
      (deriv_smoothStep_pos hθ.1 hθ.2)) (mul_nonneg (Nat.cast_nonneg b) (hmono (by linarith)))

/-- On the band the profile increases strictly. -/
theorem strictMonoOn_windingTurns : StrictMonoOn (windingTurns δ ε a b) (Icc (-δ) δ) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (contDiff_windingTurns δ ε a b).continuous.continuousOn fun θ hθ => by
      rw [interior_Icc] at hθ
      exact h.deriv_windingTurns_pos a b hθ

/-- In the middle the profile stays strictly between `a` and `a + 1`. -/
theorem windingTurns_mem_middle {θ : ℝ} (hθ : θ ∈ Icc (-ε) ε) :
    windingTurns δ ε a b θ ∈ Ioo (a : ℝ) (a + 1) := by
  have hpos := h.pos
  have hlt := h.lt
  have h2δ : 0 < δ - -δ := by linarith
  have e : windingTurns δ ε a b θ = a + smoothStep (-δ) δ θ := by
    rw [windingTurns, smoothStep_of_ge (by linarith) hθ.1, smoothStep_of_le hlt hθ.2]
    ring
  have h0 : 0 < smoothStep (-δ) δ θ :=
    smoothTransition.pos_of_pos (div_pos (by linarith [hθ.1]) h2δ)
  have h1 : smoothStep (-δ) δ θ < 1 :=
    smoothTransition.lt_one_of_lt_one ((div_lt_one h2δ).2 (by linarith [hθ.2]))
  rw [e]
  exact ⟨by linarith, by linarith⟩

/-- Every level strictly between `0` and `a + b + 1` is met exactly once in the band. -/
theorem existsUnique_windingTurns_eq {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) (a + b + 1)) :
    ∃! θ, θ ∈ Ioo (-δ) δ ∧ windingTurns δ ε a b θ = v := by
  have hle : (-δ) ≤ δ := by linarith [h.pos, h.lt]
  rw [← h.windingTurns_of_le a b le_rfl, ← h.windingTurns_of_ge a b le_rfl] at hv
  obtain ⟨θ, hθ, hθv⟩ :=
    intermediate_value_Ioo hle (contDiff_windingTurns δ ε a b).continuous.continuousOn hv
  exact ⟨θ, ⟨hθ, hθv⟩, fun x hx => (h.strictMonoOn_windingTurns a b).injOn
    (Ioo_subset_Icc_self hx.1) (Ioo_subset_Icc_self hθ) (hx.2.trans hθv.symm)⟩

/-- A level met in the band lies below `a` exactly when it is met left of the middle, and above
`a + 1` exactly when right of it. -/
theorem windingTurns_left_right {θ : ℝ} (hθ : θ ∈ Icc (-δ) δ) :
    (windingTurns δ ε a b θ ≤ a → θ < -ε) ∧ (a + 1 ≤ windingTurns δ ε a b θ → ε < θ) := by
  have hmid := fun x hx => h.windingTurns_mem_middle a b (θ := x) hx
  have hpos := h.pos
  have hlt := h.lt
  refine ⟨fun hle => ?_, fun hge => ?_⟩ <;> by_contra! hx
  · have h2 := (h.strictMonoOn_windingTurns a b).monotoneOn (a := -ε) ⟨by linarith, by linarith⟩
      hθ hx
    linarith [(hmid (-ε) ⟨le_rfl, by linarith⟩).1]
  · have h2 := (h.strictMonoOn_windingTurns a b).monotoneOn (b := ε) hθ ⟨by linarith, by linarith⟩
      hx
    linarith [(hmid ε ⟨by linarith, le_rfl⟩).2]

end IsMiddle

end FloerAnalysis.Surgery
