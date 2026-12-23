/-
A periodic function with non-degenerate critical points is strictly monotone on each arc between
two neighbouring critical points, and the directions alternate.
-/
import Canon.Lemmas.Analysis.NondegenerateCritical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Canon.Lemmas.Analysis.PeriodicArcs

/-!
# Monotonicity on the arcs between the critical points of a periodic function

Let `h` be a twice continuously differentiable function on the line whose critical points are
the translates by multiples of `2π` of the points `s 0 < s 1 < ⋯ < s c = s 0 + 2π`.  The closed
interval from `s e` to `s (e + 1)` is the arc number `e`.

* `PeriodicArcs.deriv_pos_or_deriv_neg`: the derivative has one sign inside an arc.
* `PeriodicArcs.strictMonoOn_or_strictAntiOn`: on each closed arc `h` is strictly monotone.
* `PeriodicArcs.lt_iff_not_lt_rotate`: if `h` is periodic and its critical points are
  non-degenerate, the directions alternate: `h` increases along an arc exactly if it does not
  increase along the next arc in the cyclic order.
-/

open scoped ContDiff Topology
open Set Filter

namespace PeriodicArcs

variable {h : ℝ → ℝ} {c : ℕ} {s : Fin (c + 1) → ℝ}

/-- Inside an arc the derivative is everywhere positive or everywhere negative. -/
theorem deriv_pos_or_deriv_neg (hh : ContDiff ℝ 2 h) (hs : StrictMono s)
    (hlast : s (Fin.last c) = s 0 + 2 * Real.pi)
    (hcrit : ∀ x, deriv h x = 0 ↔ ∃ (e : Fin c) (k : ℤ), x = s e.castSucc + k * (2 * Real.pi))
    (e : Fin c) :
    (∀ x ∈ Ioo (s e.castSucc) (s e.succ), 0 < deriv h x) ∨
      ∀ x ∈ Ioo (s e.castSucc) (s e.succ), deriv h x < 0 := by
  have hab : s e.castSucc < s e.succ := hs Fin.castSucc_lt_succ
  have hne : ∀ x ∈ Ioo (s e.castSucc) (s e.succ), deriv h x ≠ 0 := fun x hx =>
    deriv_ne_zero_of_mem_Ioo hs hlast hcrit e hx
  have hc : Continuous (deriv h) := NondegenerateCritical.continuous_deriv hh
  have hm : (s e.castSucc + s e.succ) / 2 ∈ Ioo (s e.castSucc) (s e.succ) :=
    ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne (hne _ hm) with h0 | h0
  · exact Or.inr (NondegenerateCritical.neg_of_forall_ne_zero hc hne hm h0)
  · refine Or.inl fun x hx => ?_
    have hneg := NondegenerateCritical.neg_of_forall_ne_zero (g := fun x => -deriv h x) hc.neg
      (fun y hy => neg_ne_zero.2 (hne y hy)) hm (neg_neg_of_pos h0) x hx
    exact neg_neg_iff_pos.1 hneg

/-- If the derivative is positive inside an arc, the function is strictly increasing on the
closed arc. -/
theorem strictMonoOn_of_forall_deriv_pos (hh : ContDiff ℝ 2 h) {a b : ℝ}
    (hpos : ∀ x ∈ Ioo a b, 0 < deriv h x) : StrictMonoOn h (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) hh.continuous.continuousOn
    (by rwa [interior_Icc])

/-- If the derivative is negative inside an arc, the function is strictly decreasing on the
closed arc. -/
theorem strictAntiOn_of_forall_deriv_neg (hh : ContDiff ℝ 2 h) {a b : ℝ}
    (hneg : ∀ x ∈ Ioo a b, deriv h x < 0) : StrictAntiOn h (Icc a b) :=
  strictAntiOn_of_deriv_neg (convex_Icc a b) hh.continuous.continuousOn
    (by rwa [interior_Icc])

/-- On each closed arc the function is strictly monotone. -/
theorem strictMonoOn_or_strictAntiOn (hh : ContDiff ℝ 2 h) (hs : StrictMono s)
    (hlast : s (Fin.last c) = s 0 + 2 * Real.pi)
    (hcrit : ∀ x, deriv h x = 0 ↔ ∃ (e : Fin c) (k : ℤ), x = s e.castSucc + k * (2 * Real.pi))
    (e : Fin c) :
    StrictMonoOn h (Icc (s e.castSucc) (s e.succ)) ∨
      StrictAntiOn h (Icc (s e.castSucc) (s e.succ)) :=
  (deriv_pos_or_deriv_neg hh hs hlast hcrit e).imp (strictMonoOn_of_forall_deriv_pos hh)
    (strictAntiOn_of_forall_deriv_neg hh)

/-- The function increases along an arc exactly if its derivative is positive inside the arc. -/
theorem lt_iff_forall_deriv_pos (hh : ContDiff ℝ 2 h) (hs : StrictMono s)
    (hlast : s (Fin.last c) = s 0 + 2 * Real.pi)
    (hcrit : ∀ x, deriv h x = 0 ↔ ∃ (e : Fin c) (k : ℤ), x = s e.castSucc + k * (2 * Real.pi))
    (e : Fin c) :
    h (s e.castSucc) < h (s e.succ) ↔ ∀ x ∈ Ioo (s e.castSucc) (s e.succ), 0 < deriv h x := by
  have hab : s e.castSucc < s e.succ := hs Fin.castSucc_lt_succ
  have ha : s e.castSucc ∈ Icc (s e.castSucc) (s e.succ) := left_mem_Icc.2 hab.le
  have hb : s e.succ ∈ Icc (s e.castSucc) (s e.succ) := right_mem_Icc.2 hab.le
  refine ⟨fun hlt => ?_, fun hpos => strictMonoOn_of_forall_deriv_pos hh hpos ha hb hab⟩
  rcases deriv_pos_or_deriv_neg hh hs hlast hcrit e with hpos | hneg
  · exact hpos
  · exact absurd hlt (lt_asymm (strictAntiOn_of_forall_deriv_neg hh hneg ha hb hab))

/-- The function does not increase along an arc exactly if its derivative is negative inside the
arc. -/
theorem not_lt_iff_forall_deriv_neg (hh : ContDiff ℝ 2 h) (hs : StrictMono s)
    (hlast : s (Fin.last c) = s 0 + 2 * Real.pi)
    (hcrit : ∀ x, deriv h x = 0 ↔ ∃ (e : Fin c) (k : ℤ), x = s e.castSucc + k * (2 * Real.pi))
    (e : Fin c) :
    ¬ h (s e.castSucc) < h (s e.succ) ↔
      ∀ x ∈ Ioo (s e.castSucc) (s e.succ), deriv h x < 0 := by
  have hab : s e.castSucc < s e.succ := hs Fin.castSucc_lt_succ
  have hm : (s e.castSucc + s e.succ) / 2 ∈ Ioo (s e.castSucc) (s e.succ) :=
    ⟨by linarith, by linarith⟩
  rw [lt_iff_forall_deriv_pos hh hs hlast hcrit e]
  refine ⟨fun hnot => ?_, fun hneg hpos => lt_asymm (hneg _ hm) (hpos _ hm)⟩
  rcases deriv_pos_or_deriv_neg hh hs hlast hcrit e with hpos | hneg
  · exact absurd hpos hnot
  · exact hneg

/-- Near the common end of an arc and of the next arc in the cyclic order, every point other than
that end lies inside the arc, or inside the next arc after a translation by a multiple of the
period. -/
theorem eventually_mem_Ioo_or (hs : StrictMono s) {e : Fin c} {k : ℤ}
    (hk : s e.succ = s (finRotate c e).castSucc + k * (2 * Real.pi)) :
    ∀ᶠ x in 𝓝 (s e.succ), x ∈ Ioo (s e.castSucc) (s e.succ) ∨ x = s e.succ ∨
      x - k * (2 * Real.pi) ∈ Ioo (s (finRotate c e).castSucc) (s (finRotate c e).succ) := by
  have hab : s e.castSucc < s e.succ := hs Fin.castSucc_lt_succ
  have hab' : s (finRotate c e).castSucc < s (finRotate c e).succ := hs Fin.castSucc_lt_succ
  have hmem : Ioo (s e.castSucc) (s (finRotate c e).succ + k * (2 * Real.pi)) ∈ 𝓝 (s e.succ) :=
    Ioo_mem_nhds hab (by linarith)
  filter_upwards [hmem] with x hx
  rcases lt_trichotomy x (s e.succ) with hlt | heq | hgt
  · exact Or.inl ⟨hx.1, hlt⟩
  · exact Or.inr (Or.inl heq)
  · exact Or.inr (Or.inr ⟨by linarith, by linarith [hx.2]⟩)

/-- The derivative is not positive inside an arc and inside the next arc in the cyclic order:
their common end would be a degenerate critical point. -/
theorem not_forall_deriv_pos_rotate (hper : Function.Periodic h (2 * Real.pi))
    (hs : StrictMono s) (hlast : s (Fin.last c) = s 0 + 2 * Real.pi)
    (hcrit : ∀ x, deriv h x = 0 ↔ ∃ (e : Fin c) (k : ℤ), x = s e.castSucc + k * (2 * Real.pi))
    (hM : ∀ x, deriv h x = 0 → deriv (deriv h) x ≠ 0) (e : Fin c)
    (hpos : ∀ x ∈ Ioo (s e.castSucc) (s e.succ), 0 < deriv h x)
    (hpos' : ∀ x ∈ Ioo (s (finRotate c e).castSucc) (s (finRotate c e).succ), 0 < deriv h x) :
    False := by
  obtain ⟨k, hk⟩ := exists_rotate_eq hlast e
  have h0 : deriv h (s e.succ) = 0 := (hcrit _).2 ⟨finRotate c e, k, hk⟩
  have hp : Function.Periodic (deriv h) (2 * Real.pi) := NondegenerateCritical.periodic_deriv hper
  have hmin : IsLocalMin (deriv h) (s e.succ) := by
    filter_upwards [eventually_mem_Ioo_or hs hk] with x hx
    rw [h0]
    rcases hx with hx | rfl | hx
    · exact (hpos x hx).le
    · exact h0.ge
    · exact (hp.sub_int_mul_eq k ▸ hpos' _ hx).le
  exact hM _ h0 hmin.deriv_eq_zero

/-- The derivative is not negative inside an arc and inside the next arc in the cyclic order:
their common end would be a degenerate critical point. -/
theorem not_forall_deriv_neg_rotate (hper : Function.Periodic h (2 * Real.pi))
    (hs : StrictMono s) (hlast : s (Fin.last c) = s 0 + 2 * Real.pi)
    (hcrit : ∀ x, deriv h x = 0 ↔ ∃ (e : Fin c) (k : ℤ), x = s e.castSucc + k * (2 * Real.pi))
    (hM : ∀ x, deriv h x = 0 → deriv (deriv h) x ≠ 0) (e : Fin c)
    (hneg : ∀ x ∈ Ioo (s e.castSucc) (s e.succ), deriv h x < 0)
    (hneg' : ∀ x ∈ Ioo (s (finRotate c e).castSucc) (s (finRotate c e).succ), deriv h x < 0) :
    False := by
  obtain ⟨k, hk⟩ := exists_rotate_eq hlast e
  have h0 : deriv h (s e.succ) = 0 := (hcrit _).2 ⟨finRotate c e, k, hk⟩
  have hp : Function.Periodic (deriv h) (2 * Real.pi) := NondegenerateCritical.periodic_deriv hper
  have hmax : IsLocalMax (deriv h) (s e.succ) := by
    filter_upwards [eventually_mem_Ioo_or hs hk] with x hx
    rw [h0]
    rcases hx with hx | rfl | hx
    · exact (hneg x hx).le
    · exact h0.le
    · exact (hp.sub_int_mul_eq k ▸ hneg' _ hx).le
  exact hM _ h0 hmax.deriv_eq_zero

/-- Directions alternate: the function increases along an arc exactly if it does not increase
along the next arc in the cyclic order. -/
theorem lt_iff_not_lt_rotate (hh : ContDiff ℝ 2 h) (hper : Function.Periodic h (2 * Real.pi))
    (hs : StrictMono s) (hlast : s (Fin.last c) = s 0 + 2 * Real.pi)
    (hcrit : ∀ x, deriv h x = 0 ↔ ∃ (e : Fin c) (k : ℤ), x = s e.castSucc + k * (2 * Real.pi))
    (hM : ∀ x, deriv h x = 0 → deriv (deriv h) x ≠ 0) (e : Fin c) :
    h (s e.castSucc) < h (s e.succ) ↔
      ¬ h (s (finRotate c e).castSucc) < h (s (finRotate c e).succ) := by
  rw [not_lt_iff_forall_deriv_neg hh hs hlast hcrit (finRotate c e)]
  constructor
  · intro hlt
    have hpos := (lt_iff_forall_deriv_pos hh hs hlast hcrit e).1 hlt
    rcases deriv_pos_or_deriv_neg hh hs hlast hcrit (finRotate c e) with hpos' | hneg'
    · exact (not_forall_deriv_pos_rotate hper hs hlast hcrit hM e hpos hpos').elim
    · exact hneg'
  · intro hneg'
    by_contra hnot
    exact not_forall_deriv_neg_rotate hper hs hlast hcrit hM e
      ((not_lt_iff_forall_deriv_neg hh hs hlast hcrit e).1 hnot) hneg'


/-- The start of an arc comes before its end. -/
theorem castSucc_lt_succ (hs : StrictMono s) (e : Fin c) : s e.castSucc < s e.succ :=
  hs Fin.castSucc_lt_succ

/-- The function takes different values at the two ends of an arc. -/
theorem ne_ends (hh : ContDiff ℝ 2 h) (hs : StrictMono s)
    (hlast : s (Fin.last c) = s 0 + 2 * Real.pi)
    (hcrit : ∀ x, deriv h x = 0 ↔ ∃ (e : Fin c) (k : ℤ), x = s e.castSucc + k * (2 * Real.pi))
    (e : Fin c) : h (s e.castSucc) ≠ h (s e.succ) := by
  have hlt := castSucc_lt_succ hs e
  rcases strictMonoOn_or_strictAntiOn hh hs hlast hcrit e with hm | hm
  · exact (hm (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt).ne
  · exact (hm (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt).ne'

/-- If the function is smaller at the start of an arc than at its end, it increases along the
arc. -/
theorem strictMonoOn_of_lt (hh : ContDiff ℝ 2 h) (hs : StrictMono s)
    (hlast : s (Fin.last c) = s 0 + 2 * Real.pi)
    (hcrit : ∀ x, deriv h x = 0 ↔ ∃ (e : Fin c) (k : ℤ), x = s e.castSucc + k * (2 * Real.pi))
    {e : Fin c} (he : h (s e.castSucc) < h (s e.succ)) :
    StrictMonoOn h (Icc (s e.castSucc) (s e.succ)) := by
  have hlt := castSucc_lt_succ hs e
  rcases strictMonoOn_or_strictAntiOn hh hs hlast hcrit e with hm | hm
  · exact hm
  · exact absurd (hm (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt) (not_lt.2 he.le)

/-- If the function is not smaller at the start of an arc than at its end, it decreases along
the arc. -/
theorem strictAntiOn_of_not_lt (hh : ContDiff ℝ 2 h) (hs : StrictMono s)
    (hlast : s (Fin.last c) = s 0 + 2 * Real.pi)
    (hcrit : ∀ x, deriv h x = 0 ↔ ∃ (e : Fin c) (k : ℤ), x = s e.castSucc + k * (2 * Real.pi))
    {e : Fin c} (he : ¬ h (s e.castSucc) < h (s e.succ)) :
    StrictAntiOn h (Icc (s e.castSucc) (s e.succ)) := by
  have hlt := castSucc_lt_succ hs e
  rcases strictMonoOn_or_strictAntiOn hh hs hlast hcrit e with hm | hm
  · exact absurd (hm (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt) he
  · exact hm

end PeriodicArcs
