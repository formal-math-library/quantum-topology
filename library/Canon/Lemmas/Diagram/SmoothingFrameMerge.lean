/-
The smoothing frame of a crossing of two different components of a plane diagram.
-/
import Canon.Lemmas.Diagram.SmoothingFrame
import Canon.Lemmas.Diagram.CornerChart

/-!
# Smoothing a crossing of two components

At a crossing of two different components of a plane diagram the oriented smoothing merges the
two components into one closed curve: it follows the first component up to the crossing, turns
into the second by a corner curve, runs once around the second component, turns back into the
first by the other corner curve and runs around the first component back to the crossing.

## Main results

* `Diagram.PlaneCurve.exists_closed_merge`: the merged closed curve of period `4π` for two
  closed curves of period `2π` through a common point.
* `Diagram.PlaneDiagram.exists_smoothingFrame_merge`: the smoothing frame of a crossing of two
  different components, with a single new curve.
-/

open scoped ContDiff

namespace Diagram

/-- A real number that is an integer multiple of `P` and has absolute value less than `P` is
zero. -/
theorem eq_zero_of_abs_lt_of_eq_int_mul {P x : ℝ} (hx : |x| < P) {k : ℤ} (hk : x = k * P) :
    x = 0 := by
  rcases eq_or_ne k 0 with h0 | h0
  · rw [hk, h0, Int.cast_zero, zero_mul]
  · exfalso
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h0
    have h2 : |x| = |(k : ℝ)| * |P| := by rw [hk, abs_mul]
    nlinarith [abs_nonneg P, le_abs_self P]

namespace PlaneCurve

/-- **The closed curve through two corners.**  Let `u` and `v` be smooth plane curves of period
`2π` with `u 0 = v 0`, and let `0 < ε < π`.  There is a smooth curve `C` of period `4π` that
turns from `u` into `v` by the corner curve at the parameter `0`, follows `v` once around, and
turns from `v` into `u` by the corner curve at the parameter `2π`. -/
theorem exists_closed_merge {u v : ℝ → EuclideanSpace ℝ (Fin 2)} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (h0 : u 0 = v 0) (hpu : Function.Periodic u (2 * Real.pi))
    (hpv : Function.Periodic v (2 * Real.pi)) {ε : ℝ} (hε : 0 < ε) (hεπ : ε < Real.pi) :
    ∃ C : ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ C ∧ Function.Periodic C (4 * Real.pi) ∧
      (∀ t, -(2 * Real.pi - ε) ≤ t → t ≤ 2 * Real.pi - ε → C t = corner ε u v t) ∧
      ∀ t, -(2 * Real.pi - ε) ≤ t → t ≤ 2 * Real.pi - ε → C (2 * Real.pi + t) = corner ε v u t := by
  -- the two corners on one parameter line
  let W : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    corner ε u v t + corner ε v u (t - 2 * Real.pi) - v t
  have hW1 : ∀ t, t ≤ 2 * Real.pi - ε → W t = corner ε u v t := by
    intro t ht
    have h1 : corner ε v u (t - 2 * Real.pi) = v t := by
      rw [corner_of_le hε h0.symm (by linarith)]
      exact hpv.sub_eq t
    show corner ε u v t + corner ε v u (t - 2 * Real.pi) - v t = corner ε u v t
    rw [h1, add_sub_cancel_right]
  have hW2 : ∀ t, ε ≤ t → W t = corner ε v u (t - 2 * Real.pi) := by
    intro t ht
    show corner ε u v t + corner ε v u (t - 2 * Real.pi) - v t = corner ε v u (t - 2 * Real.pi)
    rw [corner_of_ge hε ht, add_sub_cancel_left]
  have hWs : ContDiff ℝ ∞ W :=
    ((contDiff_corner ε hu hv).add
      ((contDiff_corner ε hv hu).comp (contDiff_id.sub contDiff_const))).sub hv
  have hF : ContDiff ℝ ∞ fun t : ℝ => W (t - Real.pi) :=
    hWs.comp (contDiff_id.sub contDiff_const)
  have hglue : ∀ t : ℝ, |t| ≤ Real.pi - ε →
      W (t + 4 * Real.pi - Real.pi) = W (t - Real.pi) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := abs_le.1 ht
    rw [hW2 _ (by linarith), hW1 _ (by linarith), corner_of_ge hε (by linarith),
      corner_of_le hε h0 (by linarith)]
    have h2 : t + 4 * Real.pi - Real.pi - 2 * Real.pi = t - Real.pi + 2 * Real.pi := by ring
    rw [h2]
    exact hpu _
  obtain ⟨C₀, hC₀, hper, hC₀F⟩ := Function.exists_contDiff_periodic_eqOn hF
    (T := 4 * Real.pi) (η := Real.pi - ε) (by linarith) (by linarith [Real.pi_pos]) hglue
  have hCW : ∀ t, -(2 * Real.pi - ε) ≤ t → t ≤ 4 * Real.pi - ε → C₀ (t + Real.pi) = W t := by
    intro t ht1 ht2
    have := hC₀F (t + Real.pi) ⟨by linarith, by linarith⟩
    rw [this, add_sub_cancel_right]
  refine ⟨fun t => C₀ (t + Real.pi), hC₀.comp (contDiff_id.add contDiff_const), ?_, ?_, ?_⟩
  · intro t
    show C₀ (t + 4 * Real.pi + Real.pi) = C₀ (t + Real.pi)
    have h2 : t + 4 * Real.pi + Real.pi = t + Real.pi + 4 * Real.pi := by ring
    rw [h2]
    exact hper _
  · intro t ht1 ht2
    show C₀ (t + Real.pi) = corner ε u v t
    rw [hCW t ht1 (by linarith [Real.pi_pos]), hW1 t ht2]
  · intro t ht1 ht2
    show C₀ (2 * Real.pi + t + Real.pi) = corner ε v u t
    rw [hCW _ (by linarith [Real.pi_pos]) (by linarith), hW2 _ (by linarith)]
    congr 1
    ring

end PlaneCurve

namespace PlaneDiagram

variable {n : ℕ}

/-- **A frame for the smoothing of a crossing of two components.**  Let `(i, a)` and `(j, b)` be
the two parameter points of a crossing of two different components of the plane diagram `D`.
There is a smoothing frame with these two cuts and a single new closed curve: the smoothing
merges the two components. -/
theorem exists_smoothingFrame_merge (D : PlaneDiagram n) {i j : Fin n} (hij : i ≠ j) {a b : ℝ}
    (hp : D i a = D j b) {B : ℝ} (hB₀ : 0 < B) :
    ∃ F : D.SmoothingFrame Unit, F.cut false = (i, a) ∧ F.cut true = (j, b) ∧ F.ε ≤ B := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hne : ¬ SameParam i j a b := fun h => hij h.1
  obtain ⟨ε₀, hε₀, hchart, hind, hB⟩ := D.exists_chart_sep (x₀ := (i, a)) (x₁ := (j, b)) hp hne
  obtain ⟨ε, hε, hεB, h3ε, hsep⟩ := hB (min B (Real.pi / 2)) (lt_min hB₀ (by positivity))
  obtain ⟨hεle, hεB⟩ := le_min_iff.1 hεB
  have h0 : D.branch (i, a) 0 = D.branch (j, b) 0 := by
    rw [branch_zero, branch_zero]
    exact hp
  obtain ⟨C, hC, hCper, hC0, hC1⟩ := PlaneCurve.exists_closed_merge (D.contDiff_branch (i, a))
    (D.contDiff_branch (j, b)) h0 (D.periodic_branch _) (D.periodic_branch _) hε (by linarith)
  let cut : Bool → Fin n × ℝ := fun c => cond c (j, b) (i, a)
  -- reduction of a real number modulo a positive period
  have hred : ∀ P : ℝ, 0 < P → ∀ x : ℝ, ∃ m : ℤ, 0 ≤ x - m * P ∧ x - m * P < P := by
    intro P hP x
    obtain ⟨m, hm, -⟩ := existsUnique_sub_zsmul_mem_Ico hP x 0
    rw [zsmul_eq_mul, zero_add] at hm
    exact ⟨m, hm.1, hm.2⟩
  -- the two cuts lie on different components
  have hcut : ∀ c c', (cut c).1 = (cut c').1 → c = c' := by
    intro c c' h
    cases c <;> cases c'
    · rfl
    · exact absurd h hij
    · exact absurd h.symm hij
    · rfl
  refine ⟨{
    cut := cut
    ε := ε
    ε₀ := ε₀
    len := fun _ => 2 * Real.pi
    nx := not
    comp := fun _ => ()
    curve := fun _ θ => C (2 * θ)
    base := fun c => cond c Real.pi 0
    speed := fun _ => 1 / 2
    cut_eq := hp
    cut_ne := hne
    eps_pos := hε
    three_eps_le := h3ε
    isChart := hchart
    indep := hind
    sep := hsep
    two_eps_lt_len := fun _ => by linarith
    nx_nx := Bool.not_not
    arc_end := ?_
    arc_ne_cut := ?_
    arc_inj := ?_
    arc_cover := ?_
    contDiff_curve := fun _ => hC.comp (contDiff_const.mul contDiff_id)
    periodic_curve := ?_
    speed_pos := fun _ => by norm_num
    curve_eq := ?_
    cover := ?_
    comp_nx := fun _ => rfl
    speed_nx := fun _ => rfl
    base_nx := ?_
    comp_eq_iff := ?_ }, rfl, rfl, hεle⟩
  · -- arc_end
    intro c
    exact ⟨rfl, 1, by push_cast; ring⟩
  · -- arc_ne_cut
    rintro c c' t ht0 ht1 ⟨h1, k, hk⟩
    have hc : (!c) = c' := hcut _ _ h1
    subst hc
    have ht : t = k * (2 * Real.pi) := by linarith
    have := eq_zero_of_abs_lt_of_eq_int_mul (by rw [abs_of_pos ht0]; exact ht1) ht
    linarith
  · -- arc_inj
    rintro c c' t t' ht0 ht1 ht0' ht1' ⟨h1, k, hk⟩
    have hc : c = c' := by
      have := hcut _ _ h1
      cases c <;> cases c' <;> simp_all
    subst hc
    refine ⟨rfl, ?_⟩
    have ht : t - t' = k * (2 * Real.pi) := by linarith
    have := eq_zero_of_abs_lt_of_eq_int_mul (by rw [abs_lt]; constructor <;> linarith) ht
    linarith
  · -- arc_cover
    rintro k s (rfl | rfl)
    · obtain ⟨m, hm0, hm1⟩ := hred (2 * Real.pi) (by positivity) (s - a)
      rcases hm0.eq_or_lt with h | h
      · exact Or.inl ⟨false, rfl, m, by
          show s - a = m * (2 * Real.pi)
          linarith⟩
      · exact Or.inr ⟨true, s - a - m * (2 * Real.pi), h, hm1, rfl, m, by
          show s - (a + (s - a - m * (2 * Real.pi))) = m * (2 * Real.pi)
          ring⟩
    · obtain ⟨m, hm0, hm1⟩ := hred (2 * Real.pi) (by positivity) (s - b)
      rcases hm0.eq_or_lt with h | h
      · exact Or.inl ⟨true, rfl, m, by
          show s - b = m * (2 * Real.pi)
          linarith⟩
      · exact Or.inr ⟨false, s - b - m * (2 * Real.pi), h, hm1, rfl, m, by
          show s - (b + (s - b - m * (2 * Real.pi))) = m * (2 * Real.pi)
          ring⟩
  · -- periodic_curve
    intro _ θ
    show C (2 * (θ + 2 * Real.pi)) = C (2 * θ)
    have h2 : 2 * (θ + 2 * Real.pi) = 2 * θ + 4 * Real.pi := by ring
    rw [h2]
    exact hCper _
  · -- curve_eq
    intro c t ht1 ht2
    cases c
    · show C (2 * (0 + 1 / 2 * t)) = _
      have h2 : 2 * (0 + 1 / 2 * t) = t := by ring
      rw [h2]
      exact hC0 t ht1 ht2
    · show C (2 * (Real.pi + 1 / 2 * t)) = _
      have h2 : 2 * (Real.pi + 1 / 2 * t) = 2 * Real.pi + t := by ring
      rw [h2]
      exact hC1 t ht1 ht2
  · -- cover
    intro _ θ
    obtain ⟨m, hm0, hm1⟩ := hred (4 * Real.pi) (by positivity) (2 * θ + ε)
    by_cases hr : 2 * θ - m * (4 * Real.pi) < 2 * Real.pi - ε
    · refine ⟨false, rfl, m, 2 * θ - m * (4 * Real.pi), by linarith, hr, ?_⟩
      show θ = 0 + 1 / 2 * (2 * θ - m * (4 * Real.pi)) + m * (2 * Real.pi)
      ring
    · refine ⟨true, rfl, m, 2 * θ - m * (4 * Real.pi) - 2 * Real.pi, by linarith, by linarith, ?_⟩
      show θ = Real.pi + 1 / 2 * (2 * θ - m * (4 * Real.pi) - 2 * Real.pi) + m * (2 * Real.pi)
      ring
  · -- base_nx
    intro c
    cases c
    · exact ⟨0, by
        show Real.pi = 0 + 1 / 2 * (2 * Real.pi) + ((0 : ℤ) : ℝ) * (2 * Real.pi)
        push_cast
        ring⟩
    · exact ⟨-1, by
        show (0 : ℝ) = Real.pi + 1 / 2 * (2 * Real.pi) + ((-1 : ℤ) : ℝ) * (2 * Real.pi)
        push_cast
        ring⟩
  · -- comp_eq_iff
    intro c c'
    exact ⟨fun _ => by cases c <;> cases c' <;> simp, fun _ => rfl⟩

end PlaneDiagram

end Diagram
