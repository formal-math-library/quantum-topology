import Canon.Bridge.Proofs.HigherBord.Comparison.FramedMember

/-!
# Straightening frames along the wall

A frame whose last vector points to the positive side at the wall becomes one whose other vectors
are tangent to the wall by taking multiples of the last vector away from them.  The multiples are
the slopes there, damped away from the wall by a number `u ≥ 0`, so that they vanish when `u`
does; where `u` vanishes on the wall the slopes have to vanish already.

## Main definitions

* `CobordismProgram.Wall.straighten`: the straightened frame.

## Main results

* `CobordismProgram.Wall.straighten_fst_zero`: at the wall it is tangent to the wall.
* `CobordismProgram.Wall.continuousOn_straighten`
-/

open Set Filter
open scoped Topology

noncomputable section

namespace CobordismProgram.Wall

variable {n : ℕ}

/-- The multiple of the last vector to take away from the `a`-th. -/
def slope (u x : ℝ) (w : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) (a : Fin (n + 1)) : ℝ :=
  (w a).1 0 * max ((w (Fin.last n)).1 0) 0 / (max ((w (Fin.last n)).1 0) 0 ^ 2 + x ^ 2) *
    (u / (u + |x|))

/-- A frame with multiples of the slopes of the last vector taken away from the others. -/
def straighten (t u x : ℝ) (w : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) :
    Fin (n + 1) → Canon.Bordism.Ambient (n + 1) :=
  fun a ↦ if a = Fin.last n then w a else w a - (t * slope u x w a) • w (Fin.last n)

variable {t u x : ℝ} {w : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}

/-- The last vector is unchanged. -/
theorem straighten_last : straighten t u x w (Fin.last n) = w (Fin.last n) :=
  if_pos rfl

/-- Nothing changes at the time zero. -/
theorem straighten_zero_time : straighten 0 u x w = w := by
  ext1 a
  simp [straighten]

/-- Nothing changes where the damping is complete. -/
theorem straighten_zero_damp : straighten t 0 x w = w := by
  ext1 a
  simp [straighten, slope]

/-- At the wall the straightened frame is tangent to the wall, but for the last vector. -/
theorem straighten_fst_zero (hw : 0 < (w (Fin.last n)).1 0) (hu : 0 < u) {a : Fin (n + 1)}
    (ha : a ≠ Fin.last n) : (straighten 1 u 0 w a).1 0 = 0 := by
  simp only [straighten, if_neg ha, slope, max_eq_left hw.le, abs_zero, add_zero, one_mul]
  simp [hu.ne']
  field_simp
  ring

/-- A straightened frame spans the same space. -/
theorem span_straighten :
    Submodule.span ℝ (range (straighten t u x w)) = Submodule.span ℝ (range w) := by
  refine le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun a ↦ ?_))
    (Submodule.span_le.2 (range_subset_iff.2 fun a ↦ ?_))
  · have hw : ∀ b, w b ∈ Submodule.span ℝ (range w) := fun b ↦
      Submodule.subset_span (mem_range_self b)
    unfold straighten
    split_ifs
    exacts [hw a, sub_mem (hw a) (Submodule.smul_mem _ _ (hw _))]
  · have hv : ∀ b, straighten t u x w b ∈ Submodule.span ℝ (range (straighten t u x w)) :=
      fun b ↦ Submodule.subset_span (mem_range_self b)
    rcases eq_or_ne a (Fin.last n) with rfl | ha
    · exact straighten_last (w := w) ▸ hv _
    · have h := add_mem (hv a) (Submodule.smul_mem _ (t * slope u x w a) (hv (Fin.last n)))
      rw [straighten_last, straighten, if_neg ha, sub_add_cancel] at h
      exact h

/-- A straightened frame is independent. -/
theorem linearIndependent_straighten (h : LinearIndependent ℝ w) :
    LinearIndependent ℝ (straighten t u x w) := by
  rw [linearIndependent_iff_card_eq_finrank_span] at h ⊢
  unfold Set.finrank at h ⊢
  rwa [span_straighten]

variable {X : Type} [TopologicalSpace X] {S : Set X}

/-- **Straightening is continuous** where the last vector points to the positive side at the wall
and the slopes vanish with the damping there. -/
theorem continuousOn_straighten {t u x : X → ℝ}
    {w : X → Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} (ht : ContinuousOn t S)
    (hu : ContinuousOn u S) (hx : ContinuousOn x S) (hw : ContinuousOn w S)
    (hu0 : ∀ p ∈ S, 0 ≤ u p) (hpos : ∀ p ∈ S, x p = 0 → 0 < (w p (Fin.last n)).1 0)
    (hzero : ∀ p ∈ S, x p = 0 → u p = 0 → ∀ a, a ≠ Fin.last n → (w p a).1 0 = 0) :
    ContinuousOn (fun p ↦ straighten (t p) (u p) (x p) (w p)) S := by
  have hwa : ∀ a, ContinuousOn (fun p ↦ w p a) S := fun a ↦
    (continuous_apply a).comp_continuousOn hw
  refine continuousOn_pi.2 fun a ↦ ?_
  by_cases ha : a = Fin.last n
  · simp only [straighten, if_pos ha]
    exact hwa a
  simp only [straighten, if_neg ha]
  refine (hwa a).sub ((ht.mul ?_).smul (hwa _))
  let den : X → ℝ := fun p ↦ max ((w p (Fin.last n)).1 0) 0 ^ 2 + x p ^ 2
  have hd : ∀ b, ContinuousOn (fun p ↦ (w p b).1 0) S := fun b ↦
    ((continuous_apply 0).comp continuous_fst).comp_continuousOn (hwa b)
  have hm : ContinuousOn (fun p ↦ max ((w p (Fin.last n)).1 0) 0) S :=
    fun q hq ↦ (hd _ q hq).max continuousWithinAt_const
  have hA : ContinuousOn (fun p ↦ (w p a).1 0 * max ((w p (Fin.last n)).1 0) 0 / den p) S :=
    ((hd a).mul hm).div ((hm.pow 2).add (hx.pow 2)) fun p hp ↦ by
      rcases eq_or_ne (x p) 0 with h | h
      · have := hpos p hp h
        simp [den, h, max_eq_left this.le, this.ne']
      · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero h)).ne'
  intro p hp
  show ContinuousWithinAt
    (fun q ↦ (w q a).1 0 * max ((w q (Fin.last n)).1 0) 0 / den q * (u q / (u q + |x q|))) S p
  rcases (add_nonneg (hu0 p hp) (abs_nonneg (x p))).eq_or_lt' with h0 | h0
  · obtain ⟨hup, hxp⟩ := (add_eq_zero_iff_of_nonneg (hu0 p hp) (abs_nonneg _)).1 h0
    have hd0 : (w p a).1 0 = 0 := hzero p hp (abs_eq_zero.1 hxp) hup a ha
    have hA0 : Tendsto (fun q ↦ (w q a).1 0 * max ((w q (Fin.last n)).1 0) 0 / den q)
        (𝓝[S] p) (𝓝 0) := by
      simpa [hd0] using (hA p hp).tendsto
    have hval : (w p a).1 0 * max ((w p (Fin.last n)).1 0) 0 / den p * (u p / (u p + |x p|)) = 0 :=
      by simp [hd0]
    rw [ContinuousWithinAt, hval]
    refine hA0.zero_mul_isBoundedUnder_le
      (isBoundedUnder_of_eventually_le (a := 1) ?_)
    filter_upwards [self_mem_nhdsWithin] with q hq
    simp only [Function.comp_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (hu0 q hq) (add_nonneg (hu0 q hq) (abs_nonneg _)))]
    exact div_le_one_of_le₀ (le_add_of_nonneg_right (abs_nonneg _))
      (add_nonneg (hu0 q hq) (abs_nonneg _))
  · exact (hA p hp).mul ((hu p hp).div ((hu p hp).add (hx p hp).abs) h0.ne')

end CobordismProgram.Wall
