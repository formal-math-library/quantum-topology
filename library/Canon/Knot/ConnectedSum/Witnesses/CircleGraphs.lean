/-
Explicit curves and knots in sum position: graphs over the unit circle.
-/
import Canon.Knot.ConnectedSum
import Canon.Lemmas.Knot.CircleGraph

/-!
# Circle graphs in sum position

The curve `t ↦ (cos t, sin t, h (cos t))` coincides with the unit circle of the plane `z = 0`
exactly where the height `h` vanishes.  So a height that vanishes on the right of a plane
`x = -ε` gives a first summand, a height that vanishes on the left of a plane `x = ε` gives a
second summand, and the sum of the two heights gives their sum.  This file records which triples
of such curves are in sum position, with explicit heights: zero, a bump over `x < -1/2`, a bump
over `x > 1/2`, and a bump that reaches the plane `x = 0`.
-/

open scoped Manifold ContDiff

namespace Knot

namespace CircleGraph

/-- A circle graph whose height vanishes on the right of a plane `x = c` with `c < 0` is
right-capped. -/
theorem isRightCapped_lifted {h : ℝ → ℝ} {c : ℝ} (hc : c < 0) (h0 : ∀ x, c < x → h x = 0) :
    IsRightCapped (lifted h) :=
  ⟨c, hc, fun t ht => (lifted_eq_circle_iff h t).2 (h0 _ ht), fun _ ht => ht⟩

/-- A circle graph whose height vanishes on the left of a plane `x = c` with `c > 0` is
left-capped. -/
theorem isLeftCapped_lifted {h : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (h0 : ∀ x, x < c → h x = 0) :
    IsLeftCapped (lifted h) :=
  ⟨c, hc, fun t ht => (lifted_eq_circle_iff h t).2 (h0 _ ht), fun _ ht => ht⟩

/-- The height of a right-capped circle graph vanishes over the right half of the circle and a
little beyond. -/
theorem exists_eq_zero_of_isRightCapped {h : ℝ → ℝ} (hk : IsRightCapped (lifted h)) :
    ∃ c < 0, ∀ t, c < Real.cos t → h (Real.cos t) = 0 := by
  obtain ⟨c, hc, hcap, -⟩ := hk
  exact ⟨c, hc, fun t ht => (lifted_eq_circle_iff h t).1 (hcap t ht)⟩

/-- The height of a left-capped circle graph vanishes over the left half of the circle and a
little beyond. -/
theorem exists_eq_zero_of_isLeftCapped {h : ℝ → ℝ} (hk : IsLeftCapped (lifted h)) :
    ∃ c > 0, ∀ t, Real.cos t < c → h (Real.cos t) = 0 := by
  obtain ⟨c, hc, hcap, -⟩ := hk
  exact ⟨c, hc, fun t ht => (lifted_eq_circle_iff h t).1 (hcap t ht)⟩

/-- Circle graphs whose heights vanish on the right of a plane `x = c₁` with `c₁ < 0` and on the
left of a plane `x = c₂` with `c₂ > 0` are in sum position with the graph of the sum of the two
heights. -/
theorem isSumPosition_lifted {h₁ h₂ : ℝ → ℝ} {c₁ c₂ : ℝ} (hc₁ : c₁ < 0) (hc₂ : 0 < c₂)
    (h₁0 : ∀ x, c₁ < x → h₁ x = 0) (h₂0 : ∀ x, x < c₂ → h₂ x = 0) :
    IsSumPosition (lifted h₁) (lifted h₂) (lifted fun x => h₁ x + h₂ x) := by
  refine ⟨isRightCapped_lifted hc₁ h₁0, isLeftCapped_lifted hc₂ h₂0, fun t ht => ?_,
    fun t ht => ?_⟩
  · rw [lifted_eq_lifted_iff]
    exact ⟨rfl, rfl, by rw [h₁0 _ (lt_of_lt_of_le hc₁ ht), zero_add]⟩
  · rw [lifted_eq_lifted_iff]
    exact ⟨rfl, rfl, by rw [h₂0 _ (lt_of_le_of_lt ht hc₂), add_zero]⟩

/-- The unit circle of the plane `z = 0`. -/
noncomputable def flat : ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun t => !₂[Real.cos t, Real.sin t, 0]

/-- The unit circle with a bump over the part `x < -1/2`. -/
noncomputable def leftBump : ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun t => !₂[Real.cos t, Real.sin t, expNegInvGlue (-Real.cos t - 1 / 2)]

/-- The unit circle with a bump over the part `x > 1/2`. -/
noncomputable def rightBump : ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun t => !₂[Real.cos t, Real.sin t, expNegInvGlue (Real.cos t - 1 / 2)]

/-- The unit circle with a bump over each of the parts `x < -1/2` and `x > 1/2`. -/
noncomputable def twoBumps : ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun t => !₂[Real.cos t, Real.sin t,
    expNegInvGlue (-Real.cos t - 1 / 2) + expNegInvGlue (Real.cos t - 1 / 2)]

/-- The unit circle with a bump over the whole part `x < 0`: its height vanishes exactly for
`x ≥ 0`, so the bump reaches the plane `x = 0`. -/
noncomputable def wideLeftBump : ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun t => !₂[Real.cos t, Real.sin t, expNegInvGlue (-Real.cos t)]

/-- The flat circle is the circle graph of the height zero. -/
theorem flat_eq_lifted : flat = lifted fun _ => 0 := rfl

/-- The circle with a left bump is the circle graph of the left height. -/
theorem leftBump_eq_lifted : leftBump = lifted leftHeight := rfl

/-- The circle with a right bump is the circle graph of the right height. -/
theorem rightBump_eq_lifted : rightBump = lifted rightHeight := rfl

/-- The circle with two bumps is the circle graph of the sum of the two heights. -/
theorem twoBumps_eq_lifted : twoBumps = lifted fun x => leftHeight x + rightHeight x := rfl

/-- The circle with a wide left bump is a circle graph. -/
theorem wideLeftBump_eq_lifted : wideLeftBump = lifted fun x => expNegInvGlue (-x) := rfl

/-- The flat circle is the curve of the standard unknot. -/
theorem flat_eq_unknot : flat = unknot 0 := rfl

/-- The flat circle is in sum position with itself twice. -/
theorem isSumPosition_flat : IsSumPosition flat flat flat := by
  have h := isSumPosition_lifted (h₁ := fun _ => 0) (h₂ := fun _ => 0) (c₁ := -1) (c₂ := 1)
    (by norm_num) one_pos (fun _ _ => rfl) (fun _ _ => rfl)
  simpa [flat_eq_lifted] using h

/-- The circle with a left bump splits into itself and the flat circle. -/
theorem isSumPosition_leftBump : IsSumPosition leftBump flat leftBump := by
  have h := isSumPosition_lifted (h₁ := leftHeight) (h₂ := fun _ => 0) (c₁ := -(1 / 2))
    (c₂ := 1) (by norm_num) one_pos (fun x hx => leftHeight_eq_zero hx.le) (fun _ _ => rfl)
  simpa [flat_eq_lifted, leftBump_eq_lifted] using h

/-- The circle with a right bump splits into the flat circle and itself. -/
theorem isSumPosition_rightBump : IsSumPosition flat rightBump rightBump := by
  have h := isSumPosition_lifted (h₁ := fun _ => 0) (h₂ := rightHeight) (c₁ := -1)
    (c₂ := 1 / 2) (by norm_num) (by norm_num) (fun _ _ => rfl)
    (fun x hx => rightHeight_eq_zero hx.le)
  simpa [flat_eq_lifted, rightBump_eq_lifted] using h

/-- The circle with two bumps splits into the circle with the left bump and the circle with the
right bump. -/
theorem isSumPosition_twoBumps : IsSumPosition leftBump rightBump twoBumps :=
  isSumPosition_lifted (c₁ := -(1 / 2)) (c₂ := 1 / 2) (by norm_num) (by norm_num)
    (fun x hx => leftHeight_eq_zero hx.le) (fun x hx => rightHeight_eq_zero hx.le)

/-- The first summand must run along the right half of the circle: the circle with a right bump
is not right-capped. -/
theorem not_isRightCapped_rightBump : ¬IsRightCapped rightBump := by
  intro hk
  obtain ⟨c, hc, h0⟩ := exists_eq_zero_of_isRightCapped (h := rightHeight) hk
  have h1 := h0 0 (by simp; linarith)
  have hpos : 0 < rightHeight (Real.cos 0) := rightHeight_pos (by simp; norm_num)
  linarith

/-- The second summand must run along the left half of the circle: the circle with a left bump
is not left-capped. -/
theorem not_isLeftCapped_leftBump : ¬IsLeftCapped leftBump := by
  intro hk
  obtain ⟨c, hc, h0⟩ := exists_eq_zero_of_isLeftCapped (h := leftHeight) hk
  have h1 := h0 Real.pi (by simp; linarith)
  have hpos : 0 < leftHeight (Real.cos Real.pi) := leftHeight_pos (by simp; norm_num)
  linarith

/-- The circle with a right bump is not a first summand. -/
theorem not_isSumPosition_rightBump_left (k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ¬IsSumPosition rightBump k₂ k := fun hs => not_isRightCapped_rightBump hs.1

/-- The circle with a left bump is not a second summand. -/
theorem not_isSumPosition_leftBump_right (k₁ k : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ¬IsSumPosition k₁ leftBump k := fun hs => not_isLeftCapped_leftBump hs.2.1

/-- The sum must follow the first summand on the left: the flat circle is not a sum of the
circle with a left bump and the flat circle. -/
theorem not_isSumPosition_leftBump_flat_flat : ¬IsSumPosition leftBump flat flat := by
  rintro ⟨-, -, -, h5⟩
  have h := h5 Real.pi (by simp)
  rw [flat_eq_lifted, leftBump_eq_lifted, lifted_eq_lifted_iff] at h
  have hpos : 0 < leftHeight (Real.cos Real.pi) := leftHeight_pos (by simp; norm_num)
  linarith [h.2.2]

/-- The sum must follow the second summand on the right: the circle with a left bump is not a
sum of itself and the circle with a right bump. -/
theorem not_isSumPosition_leftBump_rightBump_leftBump :
    ¬IsSumPosition leftBump rightBump leftBump := by
  rintro ⟨-, -, h6, -⟩
  have h := h6 0 (by simp)
  rw [leftBump_eq_lifted, rightBump_eq_lifted, lifted_eq_lifted_iff] at h
  have hpos : 0 < rightHeight (Real.cos 0) := rightHeight_pos (by simp; norm_num)
  have hz : leftHeight (Real.cos 0) = 0 := leftHeight_eq_zero (by simp; norm_num)
  linarith [h.2.2]

/-- A capped curve must coincide with the circle a little beyond its half: the circle with a bump
over the whole part `x < 0`, which reaches the plane `x = 0`, is not right-capped. -/
theorem not_isRightCapped_wideLeftBump : ¬IsRightCapped wideLeftBump := by
  intro hk
  obtain ⟨c, hc, h0⟩ := exists_eq_zero_of_isRightCapped (h := fun x => expNegInvGlue (-x)) hk
  obtain ⟨t, ht⟩ : ∃ t, Real.cos t = max c (-1) / 2 := by
    refine ⟨Real.arccos (max c (-1) / 2), Real.cos_arccos ?_ ?_⟩
    · have := le_max_right c (-1)
      linarith
    · have : max c (-1) < 0 := max_lt hc (by norm_num)
      linarith
  have hm : max c (-1) < 0 := max_lt hc (by norm_num)
  have hle := le_max_left c (-1)
  have h := h0 t (by rw [ht]; linarith)
  have hpos : 0 < expNegInvGlue (-Real.cos t) := expNegInvGlue.pos_of_pos (by rw [ht]; linarith)
  linarith

/-- The unit circle pushed to the right near its left end `(-1, 0, 0)`, so far that it comes back
across the plane `x = 0`: the curve `t ↦ (cos t + overPush (cos t), sin t, 0)`. -/
noncomputable def overshoot : ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun t => !₂[Real.cos t + 2 * Real.smoothTransition (-2 * Real.cos t - 1), Real.sin t, 0]

/-- The curve `overshoot` is the unit circle pushed by `overPush`. -/
theorem overshoot_eq_pushed : overshoot = pushed overPush := rfl

/-- The pushed circle runs along the unit circle where `cos t > -1/2`. -/
theorem overshoot_eq_circle {t : ℝ} (ht : -(1 / 2) < Real.cos t) :
    overshoot t = !₂[Real.cos t, Real.sin t, 0] :=
  (pushed_eq_circle_iff overPush t).2 (overPush_eq_zero ht.le)

/-- A capped curve must stay on its side of the plane `x = 0` away from the cap: the pushed
circle, which contains the right half of the circle and a little more but crosses the plane
again, is not right-capped. -/
theorem not_isRightCapped_overshoot : ¬IsRightCapped overshoot := by
  rintro ⟨c, -, -, hside⟩
  have h := hside Real.pi (by simp)
  rw [overshoot_eq_pushed, pushed_zero, Real.cos_pi, overPush_neg_one] at h
  norm_num at h

end CircleGraph


end Knot
