import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Transport along a family of projections

Over a compact convex set of parameters a continuous family of projections is conjugate to a
constant one by a continuous family of units: along segments from a base point, cut in steps so
short that the projections at their ends are close, the sum of the products of the projections and
of their complements at the two ends is a unit carrying one to the other.

## Main results

* `CobordismGeneral.exists_transport_projection`: the units.
-/

open Set Metric

noncomputable section

namespace CobordismGeneral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Type*} [NormedRing A]
  [HasSummableGeomSeries A]

/-- **Transport of projections.** A continuous family of idempotents over a compact convex set is
conjugate to a constant one by a continuous family of units. -/
theorem exists_transport_projection {s : Set E} (hs : Convex ℝ s) (hc : IsCompact s) (x₀ : s)
    {Q : s → A} (hQ : Continuous Q) (hQ' : ∀ x, Q x * Q x = Q x) :
    ∃ U : s → A, Continuous U ∧ ∀ x, IsUnit (U x) ∧ Q x * U x = U x * Q x₀ := by
  have : CompactSpace s := isCompact_iff_compactSpace.1 hc
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((hQ.add hQ).sub continuous_const (g := fun _ ↦ (1 : A))).continuousOn
  obtain ⟨R, hR⟩ := (isCompact_univ.image (f := fun x : s ↦ (x : E) - x₀)
    (by fun_prop)).isBounded.exists_norm_le
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hQ) (1 / (|C| + 1)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (|R| / δ)
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  -- the points of the segment from the base point
  let γ : ℕ → s → s := fun t x ↦ ⟨x₀ + (min ((t : ℝ) / (N + 1)) 1) • ((x : E) - x₀),
    hs.add_smul_sub_mem x₀.2 x.2 ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩⟩
  have hγ : ∀ t, Continuous (γ t) := fun t ↦ by fun_prop
  have hstep : ∀ t x, dist (γ (t + 1) x) (γ t x) < δ := fun t x ↦ by
    rw [Subtype.dist_eq, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have h₁ : |min (((t + 1 : ℕ) : ℝ) / (N + 1)) 1 - min ((t : ℝ) / (N + 1)) 1| ≤ 1 / (N + 1) := by
      refine (abs_min_sub_min_le_max _ _ _ _).trans (le_of_eq ?_)
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← sub_div, abs_of_nonneg] <;> push_cast
      · ring
      · exact div_nonneg (by linarith) hN0.le
    refine lt_of_le_of_lt (mul_le_mul h₁ ((hR _ ⟨x, trivial, rfl⟩).trans (le_abs_self R))
      (norm_nonneg _) (by positivity)) ?_
    rw [div_lt_iff₀ hδ] at hN
    rw [one_div_mul_eq_div, div_lt_iff₀ hN0]
    nlinarith
  -- the unit carrying one projection to the next
  let T : A → A → A := fun a b ↦ 1 - (a + a - 1) * (a - b)
  have hT : ∀ a b : A, a * a = a → b * b = b → a * T a b = T a b * b := fun a b ha hb ↦ by
    have e : T a b = a * b + (1 - a) * (1 - b) := by
      simp only [T, mul_sub, sub_mul, add_mul, mul_one, one_mul, ha]
      abel
    rw [e, mul_add, add_mul, ← mul_assoc, ha, mul_assoc (a := a) (b := b), hb, ← mul_assoc a,
      mul_assoc (1 - a)]
    simp [mul_sub, sub_mul, ha, hb]
  have hu : ∀ t x, IsUnit (T (Q (γ (t + 1) x)) (Q (γ t x))) := fun t x ↦ by
    refine isUnit_one_sub_of_norm_lt_one ((norm_mul_le _ _).trans_lt ?_)
    have h₁ := hclose (hstep t x)
    rw [dist_eq_norm] at h₁
    have h₂ : ‖Q (γ (t + 1) x) + Q (γ (t + 1) x) - 1‖ ≤ |C| + 1 :=
      (hC _ trivial).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    rcases (norm_nonneg (Q (γ (t + 1) x) + Q (γ (t + 1) x) - 1)).eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact one_pos
    · refine (mul_lt_mul_of_pos_left h₁ h).trans_le ?_
      rw [mul_one_div]
      exact (div_le_one (by positivity)).2 h₂
  -- along the segment
  suffices h : ∀ t : ℕ, ∃ U : s → A, Continuous U ∧
      ∀ x, IsUnit (U x) ∧ Q (γ t x) * U x = U x * Q x₀ by
    obtain ⟨U, hU, hU'⟩ := h (N + 1)
    refine ⟨U, hU, fun x ↦ ⟨(hU' x).1, ?_⟩⟩
    have hx : γ (N + 1) x = x := Subtype.ext (by
      simp [γ, div_self hN0.ne'])
    simpa [hx] using (hU' x).2
  intro t
  induction t with
  | zero => exact ⟨fun _ ↦ 1, continuous_const, fun x ↦ ⟨isUnit_one, by
      simp [show γ 0 x = x₀ from Subtype.ext (by simp [γ])]⟩⟩
  | succ t ih =>
    obtain ⟨U, hU, hU'⟩ := ih
    refine ⟨fun x ↦ T (Q (γ (t + 1) x)) (Q (γ t x)) * U x, ?_,
      fun x ↦ ⟨(hu t x).mul (hU' x).1, ?_⟩⟩
    · have h₁ := hQ.comp (hγ (t + 1))
      have h₂ := hQ.comp (hγ t)
      exact ((continuous_const.sub (((h₁.add h₁).sub continuous_const).mul (h₁.sub h₂))).mul hU)
    · rw [← mul_assoc, hT _ _ (hQ' _) (hQ' _), mul_assoc, (hU' x).2, ← mul_assoc]

end CobordismGeneral
