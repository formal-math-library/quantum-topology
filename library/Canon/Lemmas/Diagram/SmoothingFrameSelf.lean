/-
A frame for the oriented smoothing of a crossing of a component of a plane diagram with itself.
-/
import Canon.Lemmas.Diagram.SmoothingFrame
import Canon.Lemmas.Diagram.CornerChart

/-!
# The smoothing frame at a self-crossing

At a crossing of a component of a plane diagram with itself the two cuts divide the circle of
that component into two arcs.  The oriented smoothing closes each arc up through a corner curve,
so the component splits into two closed curves, one through each junction.  This file constructs
the corresponding `Diagram.PlaneDiagram.SmoothingFrame`, whose new curves are indexed by the two
junctions themselves.

## Main results

* `Diagram.PlaneCurve.exists_closed_corner`: an arc that leaves a double point along one branch
  and comes back along the other closes up to a smooth periodic curve through a corner.
* `Diagram.PlaneDiagram.exists_smoothingFrame_self`: the frame at a self-crossing.
-/

open scoped ContDiff

namespace Diagram

namespace PlaneCurve

/-- **Closing an arc through a corner.**  Let `g` and `h` be smooth plane curves with
`g 0 = h 0` such that `h`, followed for the parameter length `l`, runs into `g`:
`h (t + l) = g t`.  If `2 ε < l`, there is a smooth curve of period `l` that is the corner curve
from `g` to `h` of half width `ε` on the whole window `[-(l - ε), l - ε]`. -/
theorem exists_closed_corner {g h : ℝ → EuclideanSpace ℝ (Fin 2)} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (h0 : g 0 = h 0) {ε l : ℝ} (hε : 0 < ε) (hl : 2 * ε < l)
    (hgh : ∀ t, h (t + l) = g t) :
    ∃ C : ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ C ∧ Function.Periodic C l ∧
      ∀ t, -(l - ε) ≤ t → t ≤ l - ε → C t = corner ε g h t := by
  have hF : ContDiff ℝ ∞ fun t : ℝ => corner ε g h (t - l / 2) :=
    (contDiff_corner ε hg hh).comp (contDiff_id.sub contDiff_const)
  have hrep : ∀ t : ℝ, |t| ≤ l / 2 - ε →
      corner ε g h (t + l - l / 2) = corner ε g h (t - l / 2) := by
    intro t ht
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    rw [corner_of_ge hε (by linarith), corner_of_le hε h0 (by linarith), ← hgh (t - l / 2)]
    congr 1
    ring
  obtain ⟨C₀, hC₀, hper, heq⟩ := Function.exists_contDiff_periodic_eqOn hF
    (T := l) (η := l / 2 - ε) (by linarith) (by linarith) hrep
  refine ⟨fun t => C₀ (t + l / 2), hC₀.comp (contDiff_id.add contDiff_const), fun t => ?_,
    fun t ht1 ht2 => ?_⟩
  · show C₀ (t + l + l / 2) = C₀ (t + l / 2)
    rw [show t + l + l / 2 = t + l / 2 + l by ring]
    exact hper _
  · show C₀ (t + l / 2) = corner ε g h t
    rw [heq (t + l / 2) ⟨by linarith, by linarith⟩, add_sub_cancel_right]

end PlaneCurve

namespace PlaneDiagram

variable {n : ℕ}

/-- **The smoothing frame at a self-crossing.**  Let `a` and `b` be parameters of two different
points of the `i`-th circle that the plane diagram `D` sends to the same point of the plane.
Then `D` has a smoothing frame whose cuts are these two points of the circle and whose new
curves are indexed by the two junctions: every junction is followed by itself, so that each of
the two arcs between the cuts closes up to a curve of its own.  The corners can be as narrow as
desired. -/
theorem exists_smoothingFrame_self (D : PlaneDiagram n) {i : Fin n} {a b : ℝ}
    (hp : D i a = D i b) (hne : ¬ SameParam i i a b) {B : ℝ} (hB : 0 < B) :
    ∃ F : D.SmoothingFrame Bool, SameParam (F.cut false).1 i (F.cut false).2 a ∧
      SameParam (F.cut true).1 i (F.cut true).2 b ∧ F.ε ≤ B := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- an integer multiple of `2π` strictly between `-2π` and `2π` is zero
  have hmul : ∀ (k : ℤ) (x : ℝ), -(2 * Real.pi) < x → x < 2 * Real.pi →
      x = k * (2 * Real.pi) → x = 0 := by
    intro k x h1 h2 hx
    have h3 : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by linarith
    have h4 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith
    have h5 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right h3 hpi.le
    have h6 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h4 hpi.le
    have h7 : -1 < k := by exact_mod_cast h5
    have h8 : k < 1 := by exact_mod_cast h6
    have h9 : k = 0 := by omega
    rw [hx, h9, Int.cast_zero, zero_mul]
  -- move `b` into the period that starts at `a`: the second cut is at `a + ℓ` with `0 < ℓ < 2π`
  obtain ⟨ℓ, hℓ0, hℓ1, hb⟩ : ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ < 2 * Real.pi ∧ SameParam i i (a + ℓ) b := by
    refine ⟨b - a - ⌊(b - a) / (2 * Real.pi)⌋ * (2 * Real.pi), ?_,
      Int.sub_floor_div_mul_lt (b - a) hpi, rfl, -⌊(b - a) / (2 * Real.pi)⌋, ?_⟩
    · refine lt_of_le_of_ne (Int.sub_floor_div_mul_nonneg (b - a) hpi) fun h => hne ⟨rfl, ?_⟩
      refine ⟨-⌊(b - a) / (2 * Real.pi)⌋, ?_⟩
      push_cast
      linarith
    · push_cast
      ring
  -- the cuts `c` and the lengths `len` of the two arcs
  obtain ⟨c, hc0, hc1⟩ : ∃ c : Bool → ℝ, c false = a ∧ c true = a + ℓ :=
    ⟨fun x => cond x (a + ℓ) a, rfl, rfl⟩
  obtain ⟨len, hl0, hl1⟩ : ∃ len : Bool → ℝ, len false = 2 * Real.pi - ℓ ∧ len true = ℓ :=
    ⟨fun x => cond x ℓ (2 * Real.pi - ℓ), rfl, rfl⟩
  have hlen : ∀ x, 0 < len x := by
    rintro (_ | _)
    · rw [hl0]
      linarith
    · rw [hl1]
      exact hℓ0
  -- the chart at the crossing
  have hp' : D (i, c false).1 (i, c false).2 = D (i, c true).1 (i, c true).2 := by
    show D i (c false) = D i (c true)
    rw [hc0, hc1, hp]
    exact (D.apply_eq_of_sameParam hb).symm
  have hne' : ¬ SameParam (i, c false).1 (i, c true).1 (i, c false).2 (i, c true).2 := by
    rintro ⟨-, k, hk⟩
    have hk' : c false - c true = k * (2 * Real.pi) := hk
    rw [hc0, hc1] at hk'
    have := hmul k (a - (a + ℓ)) (by linarith) (by linarith) hk'
    linarith
  obtain ⟨ε₀, -, hchart, hind, hsep⟩ := D.exists_chart_sep hp' hne'
  obtain ⟨ε, hε, hεB, h3ε, hsep⟩ := hsep (min B (min ℓ (2 * Real.pi - ℓ) / 3))
    (lt_min hB (div_pos (lt_min hℓ0 (by linarith)) (by norm_num)))
  obtain ⟨hεle, hεB⟩ := le_min_iff.1 hεB
  have h2ε : ∀ x, 2 * ε < len x := by
    have h1 := min_le_left ℓ (2 * Real.pi - ℓ)
    have h2 := min_le_right ℓ (2 * Real.pi - ℓ)
    rintro (_ | _)
    · rw [hl0]
      linarith
    · rw [hl1]
      linarith
  -- the arc that leaves a junction comes back to the same junction
  have hstep : ∀ x, ∃ k : ℤ, c (!x) + len x - c x = k * (2 * Real.pi) := by
    rintro (_ | _)
    · refine ⟨1, ?_⟩
      rw [Bool.not_false, hc1, hl0, hc0]
      push_cast
      ring
    · refine ⟨0, ?_⟩
      rw [Bool.not_true, hc0, hl1, hc1]
      push_cast
      ring
  -- the two closed curves
  have hC : ∀ x : Bool, ∃ C : ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ C ∧
      Function.Periodic C (len x) ∧ ∀ t, -(len x - ε) ≤ t → t ≤ len x - ε →
        C t = PlaneCurve.corner ε (D.branch (i, c x)) (D.branch (i, c (!x))) t := by
    intro x
    refine PlaneCurve.exists_closed_corner (D.contDiff_branch _) (D.contDiff_branch _) ?_ hε
      (h2ε x) fun t => ?_
    · rw [branch_zero, branch_zero]
      cases x
      · exact hp'
      · exact hp'.symm
    · obtain ⟨k, hk⟩ := hstep x
      refine D.apply_eq_of_sameParam ⟨rfl, k, ?_⟩
      show c (!x) + (t + len x) - (c x + t) = k * (2 * Real.pi)
      linarith
  choose C hC1 hC2 hC3 using hC
  refine ⟨{ cut := fun x => (i, c x), ε := ε, ε₀ := ε₀, len := len, nx := id, comp := id,
            curve := fun x θ => C x (θ * len x / (2 * Real.pi)), base := fun _ => 0,
            speed := fun x => 2 * Real.pi / len x, cut_eq := hp', cut_ne := hne', eps_pos := hε,
            three_eps_le := h3ε, isChart := hchart, indep := hind, sep := hsep,
            two_eps_lt_len := h2ε, nx_nx := fun _ => rfl, arc_end := fun x => ⟨rfl, hstep x⟩,
            arc_ne_cut := ?_, arc_inj := ?_, arc_cover := ?_,
            contDiff_curve := fun x => (hC1 x).comp ((contDiff_id.mul contDiff_const).div_const _),
            periodic_curve := ?_, speed_pos := fun x => div_pos hpi (hlen x), curve_eq := ?_,
            cover := ?_, comp_nx := fun _ => rfl, speed_nx := fun _ => rfl, base_nx := ?_,
            comp_eq_iff := fun x x' => ⟨fun h => Or.inl h.symm, fun h => (h.elim id id).symm⟩ },
    ?_, ?_, hεle⟩
  · -- an arc meets no cut
    rintro x x' t ht0 ht1 ⟨-, k, hk⟩
    have hk' : c (!x) + t - c x' = k * (2 * Real.pi) := hk
    have h0 : c (!x) + t - c x' = 0 := by
      refine hmul k _ ?_ ?_ hk' <;> cases x <;> cases x' <;>
        simp only [Bool.not_false, Bool.not_true, hc0, hc1, hl0, hl1] at ht1 ⊢ <;> linarith
    cases x <;> cases x' <;>
      simp only [Bool.not_false, Bool.not_true, hc0, hc1, hl0, hl1] at ht1 h0 <;> linarith
  · -- the arcs are embedded and disjoint
    rintro x x' t t' ht0 ht1 ht0' ht1' ⟨-, k, hk⟩
    have hk' : c (!x) + t - (c (!x') + t') = k * (2 * Real.pi) := hk
    have h0 : c (!x) + t - (c (!x') + t') = 0 := by
      refine hmul k _ ?_ ?_ hk' <;> cases x <;> cases x' <;>
        simp only [Bool.not_false, Bool.not_true, hc0, hc1, hl0, hl1] at ht1 ht1' ⊢ <;> linarith
    cases x <;> cases x' <;>
      simp only [Bool.not_false, Bool.not_true, hc0, hc1, hl0, hl1] at ht1 ht1' h0
    · exact ⟨rfl, by linarith⟩
    · linarith
    · linarith
    · exact ⟨rfl, by linarith⟩
  · -- the cuts and the arcs cover the circle
    intro k s hk
    have hki : k = i := hk.elim id id
    have hr0 := Int.sub_floor_div_mul_nonneg (s - a) hpi
    have hr1 := Int.sub_floor_div_mul_lt (s - a) hpi
    generalize ⌊(s - a) / (2 * Real.pi)⌋ = q at hr0 hr1
    rcases hr0.eq_or_lt with h | h
    · refine Or.inl ⟨false, hki, q, ?_⟩
      show s - c false = q * (2 * Real.pi)
      rw [hc0]
      linarith
    rcases lt_trichotomy (s - a - q * (2 * Real.pi)) ℓ with h' | h' | h'
    · refine Or.inr ⟨true, s - a - q * (2 * Real.pi), h, by rw [hl1]; exact h', hki, q, ?_⟩
      show s - (c (!true) + (s - a - q * (2 * Real.pi))) = q * (2 * Real.pi)
      rw [Bool.not_true, hc0]
      ring
    · refine Or.inl ⟨true, hki, q, ?_⟩
      show s - c true = q * (2 * Real.pi)
      rw [hc1]
      linarith
    · refine Or.inr ⟨false, s - a - q * (2 * Real.pi) - ℓ, by linarith, ?_, hki, q, ?_⟩
      · rw [hl0]
        linarith
      · show s - (c (!false) + (s - a - q * (2 * Real.pi) - ℓ)) = q * (2 * Real.pi)
        rw [Bool.not_false, hc1]
        ring
  · -- the new curves have period `2π`
    intro x θ
    show C x ((θ + 2 * Real.pi) * len x / (2 * Real.pi)) = C x (θ * len x / (2 * Real.pi))
    have h1 : (θ + 2 * Real.pi) * len x / (2 * Real.pi) = θ * len x / (2 * Real.pi) + len x := by
      field_simp
    rw [h1]
    exact hC2 x _
  · -- near a junction the new curve is the corner curve
    intro x t h1 h2
    show C x ((0 + 2 * Real.pi / len x * t) * len x / (2 * Real.pi)) = _
    have h3 : (0 + 2 * Real.pi / len x * t) * len x / (2 * Real.pi) = t := by
      have := (hlen x).ne'
      field_simp
      ring
    rw [h3]
    exact hC3 x t h1 h2
  · -- the window of a junction covers its curve
    intro x θ
    have h0 := Int.sub_floor_div_mul_nonneg (θ * len x / (2 * Real.pi) + ε) (hlen x)
    have h1 := Int.sub_floor_div_mul_lt (θ * len x / (2 * Real.pi) + ε) (hlen x)
    generalize ⌊(θ * len x / (2 * Real.pi) + ε) / len x⌋ = m at h0 h1
    refine ⟨x, rfl, m, θ * len x / (2 * Real.pi) - m * len x, by linarith, by linarith, ?_⟩
    show θ = 0 + 2 * Real.pi / len x * (θ * len x / (2 * Real.pi) - m * len x) +
      m * (2 * Real.pi)
    have := (hlen x).ne'
    field_simp
    ring
  · -- one turn around the new curve
    intro x
    refine ⟨-1, ?_⟩
    show (0 : ℝ) = 0 + 2 * Real.pi / len x * len x + ((-1 : ℤ) : ℝ) * (2 * Real.pi)
    rw [div_mul_cancel₀ _ (hlen x).ne']
    push_cast
    ring
  · show SameParam i i (c false) a
    rw [hc0]
    exact SameParam.refl i a
  · show SameParam i i (c true) b
    rw [hc1]
    exact hb

end PlaneDiagram

end Diagram
