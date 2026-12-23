/-
The winding sum of a flow takes the same value on the two sides of a corner of a drawing.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.Side

/-!
# The winding sum at a corner

Let `A` be a drawing of an oriented code and `z` a flow.  At a crossing, a dart `e` and the next
dart counterclockwise bound a corner.  The side value of the winding sum of `z` next to the branch
of `e`, on the side of the next dart, equals the side value next to the branch of the next dart, on
the side of `e` (`Diagram.RawPD.ComplexDrawing.exists_sideValue_corner`): both are the value of the
winding sum on a connected region in the corner that the curves do not meet
(`Diagram.RawPD.ComplexDrawing.exists_corner_region`).
-/

open Set ComplexCurve Filter

open scoped Topology

namespace Diagram

namespace RawPD

namespace ComplexDrawing

variable {P : RawPD} {o : P.Orientation} {k : ℕ} (A : P.ComplexDrawing o k)

/-- A convex combination of two positive numbers is positive. -/
theorem convexCombo_pos {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : 0 < s * a + t * b := by
  rcases hs.eq_or_lt with rfl | hs'
  · have : t = 1 := by linarith
    rw [this]
    linarith
  · have := mul_pos hs' ha
    have := mul_nonneg ht hb.le
    linarith

/-- The branch of a dart, run through from the crossing in the direction of the dart, has the
direction of the dart as its derivative at the crossing. -/
theorem hasDerivAt_branch (e : P.Dart) :
    HasDerivAt (fun τ : ℝ => A.curve (A.comp e) (A.par e + o.sgn e * τ)) (A.dir e) 0 := by
  have h1 : HasDerivAt (fun τ : ℝ => A.par e + o.sgn e * τ) (o.sgn e) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (o.sgn e)).const_add (A.par e)
  have h2 : HasDerivAt (A.curve (A.comp e)) (A.velocity (A.comp e) (A.par e))
      (A.par e + o.sgn e * 0) := by
    rw [mul_zero, add_zero]
    exact A.hasDerivAt (A.comp e) (A.par e)
  have h3 := h2.scomp 0 h1
  rw [Complex.real_smul] at h3
  exact h3

/-- The points of the curves near the point of a dart `e` lie on the branch of `e` or on the
branch of the next dart counterclockwise, at small parameters. -/
theorem exists_branch_of_dist_lt (e : P.Dart) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ y ∈ A.support, dist y (A.point e) < r →
      (∃ τ : ℝ, |τ| < η ∧ y = A.curve (A.comp e) (A.par e + o.sgn e * τ)) ∨
        ∃ τ : ℝ, |τ| < η ∧
          y = A.curve (A.comp (P.rot e)) (A.par (P.rot e) + o.sgn (P.rot e) * τ) := by
  obtain ⟨r, hr, hnear⟩ := exists_near_param_of_dist_lt Real.two_pi_pos A.continuous_curve
    A.periodic (A.point e) hη
  refine ⟨r, hr, ?_⟩
  rintro _ ⟨j, s, rfl⟩ hd
  obtain ⟨s', hs', hss'⟩ := hnear j s hd
  have key : ∀ d : P.Dart, SameParam j (A.comp d) s' (A.par d) →
      ∃ τ : ℝ, |τ| < η ∧ A.curve j s = A.curve (A.comp d) (A.par d + o.sgn d * τ) := by
    rintro d ⟨hj, m, hm⟩
    refine ⟨o.sgn d * (s - s'), ?_, ?_⟩
    · rw [abs_mul, o.abs_sgn, one_mul]
      exact hss'
    · have h1 : A.par d + o.sgn d * (o.sgn d * (s - s')) = s - m * (2 * Real.pi) := by
        rw [← mul_assoc, o.sgn_mul_self]
        linarith
      rw [h1, ← hj]
      exact ((A.periodic j).sub_int_mul_eq m).symm
  rcases A.sameParam_of_curve_eq e j s' hs' with h | h
  · exact Or.inl (key e h)
  · exact Or.inr (key (P.rot e) h)

/-- **A connected region in a corner.**  Let `e` be a dart.  A connected set off the curves
contains the points next to the branch of `e` near the crossing, in the direction of the next dart
counterclockwise, and those next to the branch of the next dart, in the direction of `e`. -/
theorem exists_corner_region (e : P.Dart) :
    ∃ Z : Set ℂ, IsPreconnected Z ∧ Z ⊆ A.supportᶜ ∧ ∃ η > 0, ∀ τ ε : ℝ,
      0 < ε → ε < τ → τ < η →
        A.curve (A.comp e) (A.par e + o.sgn e * τ) + ε * A.dir (P.rot e) ∈ Z ∧
        A.curve (A.comp (P.rot e)) (A.par (P.rot e) + o.sgn (P.rot e) * τ) + ε * A.dir e ∈ Z := by
  set x := A.point e with hx
  set u₀ := A.dir e with hu₀
  set u₁ := A.dir (P.rot e) with hu₁
  set Δ := cross u₀ u₁ with hΔdef
  have hΔ : 0 < Δ := A.cross_dir_pos e
  set β₀ : ℝ → ℂ := fun τ => A.curve (A.comp e) (A.par e + o.sgn e * τ) with hβ₀
  set β₁ : ℝ → ℂ := fun τ => A.curve (A.comp (P.rot e)) (A.par (P.rot e) + o.sgn (P.rot e) * τ)
    with hβ₁
  have hβ₀0 : β₀ 0 = x := by simp only [hβ₀, mul_zero, add_zero, hx, point]
  have hβ₁0 : β₁ 0 = x := by
    simp only [hβ₁, mul_zero, add_zero, hx]
    exact A.point_rot e
  have hβ₀d : HasDerivAt β₀ u₀ 0 := A.hasDerivAt_branch e
  have hβ₁d : HasDerivAt β₁ u₁ 0 := A.hasDerivAt_branch (P.rot e)
  have hβ₀c : Continuous β₀ :=
    (A.continuous_curve _).comp (continuous_const.add (continuous_const.mul continuous_id))
  have hβ₁c : Continuous β₁ :=
    (A.continuous_curve _).comp (continuous_const.add (continuous_const.mul continuous_id))
  -- coordinates with respect to the two directions
  set a : ℂ → ℝ := fun y => cross (y - x) u₁ / Δ with ha
  set b : ℂ → ℝ := fun y => cross u₀ (y - x) / Δ with hb
  have ha_add₁ : ∀ (y : ℂ) (ε : ℝ), a (y + ε * u₁) = a y := by
    intro y ε
    simp only [ha]
    rw [add_sub_right_comm, cross_add_left, cross_real_mul_left, cross_self, mul_zero, add_zero]
  have hb_add₁ : ∀ (y : ℂ) (ε : ℝ), b (y + ε * u₁) = b y + ε := by
    intro y ε
    simp only [hb]
    rw [add_sub_right_comm, cross_add_right, cross_real_mul_right, add_div,
      mul_div_assoc, div_self hΔ.ne', mul_one]
  have ha_add₀ : ∀ (y : ℂ) (ε : ℝ), a (y + ε * u₀) = a y + ε := by
    intro y ε
    simp only [ha]
    rw [add_sub_right_comm, cross_add_left, cross_real_mul_left, add_div,
      mul_div_assoc, div_self hΔ.ne', mul_one]
  have hb_add₀ : ∀ (y : ℂ) (ε : ℝ), b (y + ε * u₀) = b y := by
    intro y ε
    simp only [hb]
    rw [add_sub_right_comm, cross_add_right, cross_real_mul_right, cross_self, mul_zero, add_zero]
  -- the branches stay in thin cones about their tangents
  set N := ‖u₀‖ + ‖u₁‖ + 1 with hN
  have hNpos : 0 < N := by positivity
  set ω := Δ / (16 * N) with hω
  have hωpos : 0 < ω := by positivity
  have hω₀ : ω * ‖u₀‖ ≤ Δ / 16 := by
    have h1 : ‖u₀‖ ≤ N := by
      have := norm_nonneg u₁
      linarith
    have h2 : ω * ‖u₀‖ ≤ ω * N := mul_le_mul_of_nonneg_left h1 hωpos.le
    have h3 : ω * N = Δ / 16 := by
      rw [hω]
      field_simp
    linarith
  have hω₁ : ω * ‖u₁‖ ≤ Δ / 16 := by
    have h1 : ‖u₁‖ ≤ N := by
      have := norm_nonneg u₀
      linarith
    have h2 : ω * ‖u₁‖ ≤ ω * N := mul_le_mul_of_nonneg_left h1 hωpos.le
    have h3 : ω * N = Δ / 16 := by
      rw [hω]
      field_simp
    linarith
  obtain ⟨η₂, hη₂, hcone₀⟩ := exists_norm_sub_le hβ₀d hωpos
  obtain ⟨η₂', hη₂', hcone₁⟩ := exists_norm_sub_le hβ₁d hωpos
  -- a bound for a quotient of a determinant by `Δ`
  have hquot : ∀ (E u : ℂ) (τ : ℝ), ‖E‖ ≤ ω * |τ| → ω * ‖u‖ ≤ Δ / 16 →
      |cross E u / Δ| ≤ |τ| / 16 ∧ |cross u E / Δ| ≤ |τ| / 16 := by
    intro E u τ hE hu
    have h1 : |cross E u| ≤ Δ * (|τ| / 16) := by
      calc |cross E u| ≤ ‖E‖ * ‖u‖ := abs_cross_le E u
        _ ≤ ω * |τ| * ‖u‖ := mul_le_mul_of_nonneg_right hE (norm_nonneg u)
        _ = ω * ‖u‖ * |τ| := by ring
        _ ≤ Δ / 16 * |τ| := mul_le_mul_of_nonneg_right hu (abs_nonneg τ)
        _ = Δ * (|τ| / 16) := by ring
    have h2 : |cross E u / Δ| ≤ |τ| / 16 := by
      rw [abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ]
      linarith
    refine ⟨h2, ?_⟩
    rw [cross_swap, neg_div, abs_neg]
    exact h2
  have hcoord₀ : ∀ τ : ℝ, |τ| < η₂ → |a (β₀ τ) - τ| ≤ |τ| / 16 ∧ |b (β₀ τ)| ≤ |τ| / 16 := by
    intro τ hτ
    have hE := hcone₀ τ hτ
    rw [zero_add, hβ₀0] at hE
    set E := β₀ τ - x - τ * u₀ with hEdef
    have hsplit : β₀ τ - x = τ * u₀ + E := by rw [hEdef]; ring
    have h1 : a (β₀ τ) - τ = cross E u₁ / Δ := by
      simp only [ha]
      rw [hsplit, cross_add_left, cross_real_mul_left]
      field_simp
      ring
    have h2 : b (β₀ τ) = cross u₀ E / Δ := by
      simp only [hb]
      rw [hsplit, cross_add_right, cross_real_mul_right, cross_self, mul_zero, zero_add]
    rw [h1, h2]
    exact ⟨(hquot E u₁ τ hE hω₁).1, (hquot E u₀ τ hE hω₀).2⟩
  have hcoord₁ : ∀ τ : ℝ, |τ| < η₂' → |a (β₁ τ)| ≤ |τ| / 16 ∧ |b (β₁ τ) - τ| ≤ |τ| / 16 := by
    intro τ hτ
    have hE := hcone₁ τ hτ
    rw [zero_add, hβ₁0] at hE
    set E := β₁ τ - x - τ * u₁ with hEdef
    have hsplit : β₁ τ - x = τ * u₁ + E := by rw [hEdef]; ring
    have h1 : a (β₁ τ) = cross E u₁ / Δ := by
      simp only [ha]
      rw [hsplit, cross_add_left, cross_real_mul_left, cross_self, mul_zero, zero_add]
    have h2 : b (β₁ τ) - τ = cross u₀ E / Δ := by
      simp only [hb]
      rw [hsplit, cross_add_right, cross_real_mul_right]
      field_simp
      ring
    rw [h1, h2]
    exact ⟨(hquot E u₁ τ hE hω₁).1, (hquot E u₀ τ hE hω₀).2⟩
  -- offsets of a branch in the direction of the other one miss the branch
  have hcr₀ : cross (A.velocity (A.comp e) (A.par e)) u₁ ≠ 0 := by
    intro h0
    have : Δ = o.sgn e * cross (A.velocity (A.comp e) (A.par e)) u₁ := by
      rw [hΔdef, hu₀, dir, cross_real_mul_left]
    rw [h0, mul_zero] at this
    exact hΔ.ne' this
  have hcr₁ : cross (A.velocity (A.comp (P.rot e)) (A.par (P.rot e))) u₀ ≠ 0 := by
    intro h0
    have : Δ = -(o.sgn (P.rot e) * cross (A.velocity (A.comp (P.rot e)) (A.par (P.rot e))) u₀) := by
      rw [hΔdef, hu₁, dir, cross_real_mul_right, cross_swap, mul_neg]
    rw [h0, mul_zero, neg_zero] at this
    exact hΔ.ne' this
  obtain ⟨η₃, hη₃, hoff₀⟩ := exists_offset_ne (A.hasDerivAt (A.comp e))
    (A.continuous_velocity (A.comp e)) hcr₀
  obtain ⟨η₃', hη₃', hoff₁⟩ := exists_offset_ne (A.hasDerivAt (A.comp (P.rot e)))
    (A.continuous_velocity (A.comp (P.rot e))) hcr₁
  set η₄ := min (min η₂ η₂') (min η₃ η₃') with hη₄
  have hη₄pos : 0 < η₄ := lt_min (lt_min hη₂ hη₂') (lt_min hη₃ hη₃')
  have hη₄2 : η₄ ≤ η₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hη₄2' : η₄ ≤ η₂' := (min_le_left _ _).trans (min_le_right _ _)
  have hη₄3 : η₄ ≤ η₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hη₄3' : η₄ ≤ η₃' := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r₁, hr₁, hnear⟩ := A.exists_branch_of_dist_lt e hη₄pos
  -- the size of the regions
  set η := min η₄ (r₁ / (N + ω)) with hη
  have hηpos : 0 < η := lt_min hη₄pos (div_pos hr₁ (by positivity))
  have hηle : η ≤ η₄ := min_le_left _ _
  have hηr : η * (N + ω) ≤ r₁ := by
    have := min_le_right η₄ (r₁ / (N + ω))
    rw [← hη, le_div_iff₀ (by positivity)] at this
    exact this
  have hnorm₀ : ∀ τ : ℝ, |τ| < η₂ → ‖β₀ τ - x‖ ≤ |τ| * (‖u₀‖ + ω) := by
    intro τ hτ
    have hE := hcone₀ τ hτ
    rw [zero_add, hβ₀0] at hE
    have h1 : β₀ τ - x = (β₀ τ - x - τ * u₀) + τ * u₀ := by ring
    rw [h1]
    calc ‖(β₀ τ - x - τ * u₀) + τ * u₀‖ ≤ ‖β₀ τ - x - τ * u₀‖ + ‖(τ : ℂ) * u₀‖ := norm_add_le _ _
      _ ≤ ω * |τ| + |τ| * ‖u₀‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        linarith
      _ = |τ| * (‖u₀‖ + ω) := by ring
  have hnorm₁ : ∀ τ : ℝ, |τ| < η₂' → ‖β₁ τ - x‖ ≤ |τ| * (‖u₁‖ + ω) := by
    intro τ hτ
    have hE := hcone₁ τ hτ
    rw [zero_add, hβ₁0] at hE
    have h1 : β₁ τ - x = (β₁ τ - x - τ * u₁) + τ * u₁ := by ring
    rw [h1]
    calc ‖(β₁ τ - x - τ * u₁) + τ * u₁‖ ≤ ‖β₁ τ - x - τ * u₁‖ + ‖(τ : ℂ) * u₁‖ := norm_add_le _ _
      _ ≤ ω * |τ| + |τ| * ‖u₁‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        linarith
      _ = |τ| * (‖u₁‖ + ω) := by ring
  -- the points next to the first branch, on the side of the second direction
  have hdist₀ : ∀ τ ε : ℝ, 0 < ε → ε < τ → τ < η → dist (β₀ τ + ε * u₁) x < r₁ := by
    intro τ ε hε hετ hτ
    have hτ0 : 0 < τ := hε.trans hετ
    have hτ2 : |τ| < η₂ := by rw [abs_of_pos hτ0]; linarith
    rw [dist_eq_norm]
    have h1 : β₀ τ + ε * u₁ - x = (β₀ τ - x) + ε * u₁ := by ring
    rw [h1]
    have h2 : ‖(ε : ℂ) * u₁‖ ≤ τ * ‖u₁‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      exact mul_le_mul_of_nonneg_right hετ.le (norm_nonneg _)
    have h3 := hnorm₀ τ hτ2
    rw [abs_of_pos hτ0] at h3
    have h4 : τ * (N + ω) < η * (N + ω) := mul_lt_mul_of_pos_right hτ (by positivity)
    have h5 := norm_nonneg u₀
    have h6 := norm_add_le (β₀ τ - x) (ε * u₁)
    nlinarith
  have hdist₁ : ∀ τ ε : ℝ, 0 < ε → ε < τ → τ < η → dist (β₁ τ + ε * u₀) x < r₁ := by
    intro τ ε hε hετ hτ
    have hτ0 : 0 < τ := hε.trans hετ
    have hτ2 : |τ| < η₂' := by rw [abs_of_pos hτ0]; linarith
    rw [dist_eq_norm]
    have h1 : β₁ τ + ε * u₀ - x = (β₁ τ - x) + ε * u₀ := by ring
    rw [h1]
    have h2 : ‖(ε : ℂ) * u₀‖ ≤ τ * ‖u₀‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      exact mul_le_mul_of_nonneg_right hετ.le (norm_nonneg _)
    have h3 := hnorm₁ τ hτ2
    rw [abs_of_pos hτ0] at h3
    have h4 : τ * (N + ω) < η * (N + ω) := mul_lt_mul_of_pos_right hτ (by positivity)
    have h5 := norm_nonneg u₁
    have h6 := norm_add_le (β₁ τ - x) (ε * u₀)
    nlinarith
  have hU₀ : ∀ τ ε : ℝ, 0 < ε → ε < τ → τ < η → β₀ τ + ε * u₁ ∉ A.support := by
    intro τ ε hε hετ hτ hmem
    have hτ0 : 0 < τ := hε.trans hετ
    have hτabs : |τ| = τ := abs_of_pos hτ0
    rcases hnear _ hmem (hdist₀ τ ε hε hετ hτ) with ⟨τ', hτ', heq⟩ | ⟨τ', hτ', heq⟩
    · -- the point is not on the first branch
      refine (hoff₀ (A.par e + o.sgn e * τ) (A.par e + o.sgn e * τ') ?_ ?_ u₁ ?_).2 ε hε.ne' heq
      · rw [add_sub_cancel_left, abs_mul, o.abs_sgn, one_mul, hτabs]
        linarith
      · rw [add_sub_cancel_left, abs_mul, o.abs_sgn, one_mul]
        linarith
      · rw [sub_self, norm_zero]
        exact hη₃
    · -- the point is not on the second branch
      have h0 := hcoord₀ τ (by rw [hτabs]; linarith)
      have h1 := hcoord₁ τ' (by linarith)
      have hay : a (β₁ τ') = a (β₀ τ) := by
        change a (A.curve (A.comp (P.rot e)) (A.par (P.rot e) + o.sgn (P.rot e) * τ')) = _
        rw [← heq, ha_add₁]
      have hby : b (β₁ τ') = b (β₀ τ) + ε := by
        change b (A.curve (A.comp (P.rot e)) (A.par (P.rot e) + o.sgn (P.rot e) * τ')) = _
        rw [← heq, hb_add₁]
      rw [hay, hby] at h1
      rw [hτabs] at h0
      obtain ⟨h01, h02⟩ := h0
      obtain ⟨h11, h12⟩ := h1
      rw [abs_le] at h01 h02 h11 h12
      rcases abs_cases τ' with ⟨hτ'1, -⟩ | ⟨hτ'1, -⟩ <;> rw [hτ'1] at h11 h12 <;> linarith
  have hU₁ : ∀ τ ε : ℝ, 0 < ε → ε < τ → τ < η → β₁ τ + ε * u₀ ∉ A.support := by
    intro τ ε hε hετ hτ hmem
    have hτ0 : 0 < τ := hε.trans hετ
    have hτabs : |τ| = τ := abs_of_pos hτ0
    rcases hnear _ hmem (hdist₁ τ ε hε hετ hτ) with ⟨τ', hτ', heq⟩ | ⟨τ', hτ', heq⟩
    · -- the point is not on the first branch
      have h0 := hcoord₁ τ (by rw [hτabs]; linarith)
      have h1 := hcoord₀ τ' (by linarith)
      have hay : a (β₀ τ') = a (β₁ τ) + ε := by
        change a (A.curve (A.comp e) (A.par e + o.sgn e * τ')) = _
        rw [← heq, ha_add₀]
      have hby : b (β₀ τ') = b (β₁ τ) := by
        change b (A.curve (A.comp e) (A.par e + o.sgn e * τ')) = _
        rw [← heq, hb_add₀]
      rw [hay, hby] at h1
      rw [hτabs] at h0
      obtain ⟨h01, h02⟩ := h0
      obtain ⟨h11, h12⟩ := h1
      rw [abs_le] at h01 h02 h11 h12
      rcases abs_cases τ' with ⟨hτ'1, -⟩ | ⟨hτ'1, -⟩ <;> rw [hτ'1] at h11 h12 <;> linarith
    · -- the point is not on the second branch
      refine (hoff₁ (A.par (P.rot e) + o.sgn (P.rot e) * τ)
        (A.par (P.rot e) + o.sgn (P.rot e) * τ') ?_ ?_ u₀ ?_).2 ε hε.ne' heq
      · rw [add_sub_cancel_left, abs_mul, o.abs_sgn, one_mul, hτabs]
        linarith
      · rw [add_sub_cancel_left, abs_mul, o.abs_sgn, one_mul]
        linarith
      · rw [sub_self, norm_zero]
        exact hη₃'
  -- the three regions
  set Dom : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < η} with hDom
  have hDomconv : Convex ℝ Dom := by
    rintro ⟨p1, p2⟩ ⟨hp1, hp2, hp3⟩ ⟨q1, q2⟩ ⟨hq1, hq2, hq3⟩ s t hs ht hst
    have h1 := convexCombo_pos hp1 hq1 hs ht hst
    have h2 := convexCombo_pos (sub_pos.2 hp2) (sub_pos.2 hq2) hs ht hst
    have h3 := convexCombo_pos (sub_pos.2 hp3) (sub_pos.2 hq3) hs ht hst
    have h4 : s * η + t * η = η := by rw [← add_mul, hst, one_mul]
    refine ⟨?_, ?_, ?_⟩
    · change 0 < s * p2 + t * q2
      exact h1
    · change s * p2 + t * q2 < s * p1 + t * q1
      linarith
    · change s * p1 + t * q1 < η
      linarith
  set U₀ : Set ℂ := (fun p : ℝ × ℝ => β₀ p.1 + p.2 * u₁) '' Dom with hU₀def
  set U₁ : Set ℂ := (fun p : ℝ × ℝ => β₁ p.1 + p.2 * u₀) '' Dom with hU₁def
  set Q : Set ℂ := {y | dist y x < r₁ ∧ a y < 8 * b y ∧ b y < 8 * a y} with hQdef
  have hU₀pre : IsPreconnected U₀ := by
    refine hDomconv.isPreconnected.image _ (Continuous.continuousOn ?_)
    exact (hβ₀c.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hU₁pre : IsPreconnected U₁ := by
    refine hDomconv.isPreconnected.image _ (Continuous.continuousOn ?_)
    exact (hβ₁c.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have haff : ∀ (u : ℂ) (y₁ y₂ : ℂ) (s t : ℝ), s + t = 1 →
      cross (s • y₁ + t • y₂ - x) u = s * cross (y₁ - x) u + t * cross (y₂ - x) u ∧
      cross u (s • y₁ + t • y₂ - x) = s * cross u (y₁ - x) + t * cross u (y₂ - x) := by
    intro u y₁ y₂ s t hst
    have h1 : s • y₁ + t • y₂ - x = (s : ℂ) * (y₁ - x) + (t : ℂ) * (y₂ - x) := by
      have h2 : ((s : ℂ) + (t : ℂ)) = 1 := by exact_mod_cast hst
      rw [Complex.real_smul, Complex.real_smul]
      linear_combination x * h2
    rw [h1, cross_add_left, cross_add_right, cross_real_mul_left, cross_real_mul_left,
      cross_real_mul_right, cross_real_mul_right]
    exact ⟨rfl, rfl⟩
  have hQconv : Convex ℝ Q := by
    rintro y₁ ⟨h1, h2, h3⟩ y₂ ⟨h1', h2', h3'⟩ s t hs ht hst
    have hball : s • y₁ + t • y₂ ∈ Metric.ball x r₁ := (convex_ball x r₁) h1 h1' hs ht hst
    have haeq : a (s • y₁ + t • y₂) = s * a y₁ + t * a y₂ := by
      simp only [ha]
      rw [(haff u₁ y₁ y₂ s t hst).1]
      field_simp
    have hbeq : b (s • y₁ + t • y₂) = s * b y₁ + t * b y₂ := by
      simp only [hb]
      rw [(haff u₀ y₁ y₂ s t hst).2]
      field_simp
    have h4 := convexCombo_pos (sub_pos.2 h2) (sub_pos.2 h2') hs ht hst
    have h5 := convexCombo_pos (sub_pos.2 h3) (sub_pos.2 h3') hs ht hst
    refine ⟨hball, ?_, ?_⟩
    · rw [haeq, hbeq]
      linarith
    · rw [haeq, hbeq]
      linarith
  have hQsub : Q ⊆ A.supportᶜ := by
    rintro y ⟨h1, h2, h3⟩ hmem
    rcases hnear y hmem h1 with ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩
    · obtain ⟨h01, h02⟩ := hcoord₀ τ (by linarith)
      change a (β₀ τ) < 8 * b (β₀ τ) at h2
      change b (β₀ τ) < 8 * a (β₀ τ) at h3
      rw [abs_le] at h01 h02
      rcases abs_cases τ with ⟨hτ1, -⟩ | ⟨hτ1, -⟩ <;> rw [hτ1] at h01 h02 <;> linarith
    · obtain ⟨h01, h02⟩ := hcoord₁ τ (by linarith)
      change a (β₁ τ) < 8 * b (β₁ τ) at h2
      change b (β₁ τ) < 8 * a (β₁ τ) at h3
      rw [abs_le] at h01 h02
      rcases abs_cases τ with ⟨hτ1, -⟩ | ⟨hτ1, -⟩ <;> rw [hτ1] at h01 h02 <;> linarith
  have hU₀sub : U₀ ⊆ A.supportᶜ := by
    rintro _ ⟨⟨τ, ε⟩, ⟨h1, h2, h3⟩, rfl⟩
    exact hU₀ τ ε h1 h2 h3
  have hU₁sub : U₁ ⊆ A.supportᶜ := by
    rintro _ ⟨⟨τ, ε⟩, ⟨h1, h2, h3⟩, rfl⟩
    exact hU₁ τ ε h1 h2 h3
  -- the regions next to the branches meet the region inside the corner
  have hη2 : |η / 2| < η₄ := by
    rw [abs_of_pos (by positivity)]
    linarith
  have hmem₀ : β₀ (η / 2) + (η / 4 : ℝ) * u₁ ∈ U₀ ∩ Q := by
    refine ⟨⟨(η / 2, η / 4), ⟨by positivity, by linarith, by linarith⟩, rfl⟩, ?_, ?_, ?_⟩
    · exact hdist₀ (η / 2) (η / 4) (by positivity) (by linarith) (by linarith)
    · obtain ⟨h01, h02⟩ := hcoord₀ (η / 2) (by linarith)
      rw [abs_of_pos (by positivity : (0 : ℝ) < η / 2), abs_le] at h01 h02
      rw [ha_add₁, hb_add₁]
      linarith
    · obtain ⟨h01, h02⟩ := hcoord₀ (η / 2) (by linarith)
      rw [abs_of_pos (by positivity : (0 : ℝ) < η / 2), abs_le] at h01 h02
      rw [ha_add₁, hb_add₁]
      linarith
  have hmem₁ : β₁ (η / 2) + (η / 4 : ℝ) * u₀ ∈ Q ∩ U₁ := by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨(η / 2, η / 4), ⟨by positivity, by linarith, by linarith⟩, rfl⟩⟩
    · exact hdist₁ (η / 2) (η / 4) (by positivity) (by linarith) (by linarith)
    · obtain ⟨h01, h02⟩ := hcoord₁ (η / 2) (by linarith)
      rw [abs_of_pos (by positivity : (0 : ℝ) < η / 2), abs_le] at h01 h02
      rw [ha_add₀, hb_add₀]
      linarith
    · obtain ⟨h01, h02⟩ := hcoord₁ (η / 2) (by linarith)
      rw [abs_of_pos (by positivity : (0 : ℝ) < η / 2), abs_le] at h01 h02
      rw [ha_add₀, hb_add₀]
      linarith
  have hZpre : IsPreconnected (U₀ ∪ Q ∪ U₁) :=
    (hU₀pre.union' ⟨_, hmem₀⟩ hQconv.isPreconnected).union'
      ⟨_, Or.inr hmem₁.1, hmem₁.2⟩ hU₁pre
  have hZsub : U₀ ∪ Q ∪ U₁ ⊆ A.supportᶜ := union_subset (union_subset hU₀sub hQsub) hU₁sub
  exact ⟨U₀ ∪ Q ∪ U₁, hZpre, hZsub, η, hηpos, fun τ ε hε hετ hτ =>
    ⟨Or.inl (Or.inl ⟨(τ, ε), ⟨hε, hετ, hτ⟩, rfl⟩), Or.inr ⟨(τ, ε), ⟨hε, hετ, hτ⟩, rfl⟩⟩⟩

/-- **The winding sum has one value in a corner.**  Let `e` be a dart.  The side value of the
winding sum of a flow at the points of the branch of `e` near the crossing, in the direction of
the next dart counterclockwise, and the side value at the points of the branch of the next dart
near the crossing, in the direction of `e`, exist and are equal. -/
theorem exists_sideValue_corner (z : P.Dart → ℤ) (hz : ∀ d, z (P.edge d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) (e : P.Dart) :
    ∃ v, ∃ η > 0,
      (∀ τ ∈ Ioo (0 : ℝ) η, A.HasSideValue z (A.curve (A.comp e) (A.par e + o.sgn e * τ))
        (A.dir (P.rot e)) v) ∧
      ∀ τ ∈ Ioo (0 : ℝ) η, A.HasSideValue z
        (A.curve (A.comp (P.rot e)) (A.par (P.rot e) + o.sgn (P.rot e) * τ)) (A.dir e) v := by
  obtain ⟨Z, hZ, hsub, η, hη, h⟩ := A.exists_corner_region e
  obtain ⟨q, hbase⟩ : ∃ q, q ∈ Z :=
    ⟨_, (h (η / 2) (η / 4) (by linarith) (by linarith) (by linarith)).1⟩
  refine ⟨A.windingSum z q, η, hη, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hτ.1] with ε hε
    have hmem := (h τ ε hε.1 hε.2 hτ.2).1
    exact ⟨hsub hmem, A.windingSum_eq_of_isPreconnected z hz hc hZ hsub hmem hbase⟩
  · filter_upwards [Ioo_mem_nhdsGT hτ.1] with ε hε
    have hmem := (h τ ε hε.1 hε.2 hτ.2).2
    exact ⟨hsub hmem, A.windingSum_eq_of_isPreconnected z hz hc hZ hsub hmem hbase⟩

end ComplexDrawing

end RawPD

end Diagram
