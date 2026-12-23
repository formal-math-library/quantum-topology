import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Zeros of quadratic equations near an approximate solution

The monopole equations near an approximate solution read `a + L x + B (x, x) = 0` with `L`
invertible.  There is exactly one small zero when `a` is small, with constants which depend only
on the bounds on `L⁻¹` and `B`, so not on the length of a neck.
-/

namespace LongNeck

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Newton's step for a quadratic equation**: if `‖L⁻¹‖ ≤ c`, `‖B‖ ≤ b`, `4 c b r ≤ 1` and
`2 c ‖a‖ ≤ r`, the equation `a + L x + B (x, x) = 0` has exactly one solution of norm at most
`r`, and it has norm at most `2 c ‖a‖`. -/
theorem existsUnique_zero_of_quadratic [CompleteSpace E] (a : F) (L : E ≃L[ℝ] F)
    (B : E →L[ℝ] E →L[ℝ] F) {c b r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hL : ∀ w, ‖L.symm w‖ ≤ c * ‖w‖) (hB : ∀ x y, ‖B x y‖ ≤ b * ‖x‖ * ‖y‖) (hb : 0 ≤ b)
    (hsmall : 4 * (c * b * r) ≤ 1) (ha : 2 * (c * ‖a‖) ≤ r) :
    ∃ x, ‖x‖ ≤ 2 * (c * ‖a‖) ∧ a + L x + B x x = 0 ∧
      ∀ y, ‖y‖ ≤ r → a + L y + B y y = 0 → y = x := by
  set T : E → E := fun x => -L.symm (a + B x x) with hT
  have hdiff : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖T x - T y‖ ≤ 1 / 2 * ‖x - y‖ := by
    intro x y hx hy
    have hid : T x - T y = -L.symm (B (x - y) x + B y (x - y)) := by
      simp only [hT, map_sub, sub_apply, map_add]
      abel
    rw [hid, norm_neg]
    calc ‖L.symm (B (x - y) x + B y (x - y))‖
        ≤ c * (b * ‖x - y‖ * ‖x‖ + b * ‖y‖ * ‖x - y‖) :=
          (hL _).trans (mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans (add_le_add (hB _ _) (hB _ _))) hc)
      _ ≤ c * (b * ‖x - y‖ * r + b * r * ‖x - y‖) := by gcongr
      _ = 2 * (c * b * r) * ‖x - y‖ := by ring
      _ ≤ 1 / 2 * ‖x - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hiff : ∀ x, a + L x + B x x = 0 ↔ T x = x := fun x => by
    rw [hT]
    constructor
    · intro h
      have h1 : a + B x x = -L x := by
        rw [eq_neg_iff_add_eq_zero, ← h]
        abel
      simp [h1]
    · intro h
      have h1 : L x = -(a + B x x) := by
        conv_lhs => rw [← h]
        simp
      rw [h1]
      abel
  have hT0 : ‖T 0‖ ≤ c * ‖a‖ := by
    simpa [hT] using hL a
  set ρ : ℝ := 2 * (c * ‖a‖) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hmaps : Set.MapsTo T (Metric.closedBall 0 ρ) (Metric.closedBall 0 ρ) := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    calc ‖T x‖ ≤ ‖T 0‖ + ‖T x - T 0‖ := norm_le_insert' _ _
      _ ≤ c * ‖a‖ + 1 / 2 * ‖x - 0‖ :=
          add_le_add hT0 (hdiff x 0 (hx.trans ha) (by simpa using hr))
      _ ≤ ρ := by rw [sub_zero]; linarith
  have hcontr : ContractingWith (1 / 2 : NNReal) (hmaps.restrict T _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have hmem : ∀ z : Metric.closedBall (0 : E) ρ, ‖(z : E)‖ ≤ r := fun z =>
      (mem_closedBall_zero_iff.1 z.2).trans ha
    simpa using hdiff x y (hmem x) (hmem y)
  obtain ⟨x, hx, hfix, -⟩ := hcontr.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps
    (Metric.mem_closedBall_self hρ0) (edist_ne_top _ _)
  refine ⟨x, mem_closedBall_zero_iff.1 hx, (hiff x).2 hfix, fun y hy hy0 => ?_⟩
  have h := hdiff y x hy ((mem_closedBall_zero_iff.1 hx).trans ha)
  rw [(hiff y).1 hy0, hfix.eq] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (y - x)]))

end LongNeck
