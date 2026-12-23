/-
The closed ball less flat discs retracts onto the hollow ball.
-/
import Canon.Bridge.Proofs.Kirby.DottedStraighten.Opening
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The closed ball less flat discs retracts onto the hollow ball

## Main results

* `Kirby.exists_retraction_hollowBall`
-/

open Set Metric Topology Function
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Kirby

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The closed ball less the flat discs over the centres retracts onto the hollow ball. -/
theorem exists_retraction_hollowBall {S : Set ℂ} {ε : ℝ} (hc : IsDotConfiguration S ε) :
    ∃ r : E4 → E4, ContinuousOn r {p | ‖p‖ ≤ 1 ∧ ∀ a ∈ S, secondCoord p ≠ a} ∧
      (∀ p, ‖p‖ ≤ 1 → (∀ a ∈ S, secondCoord p ≠ a) → r p ∈ hollowBall S ε) ∧
      ∀ p ∈ hollowBall S ε, r p = p := by
  set Φ : ℂ → ℂ := Straightening.radialShift hc.1.toFinset fun q => max 0 (ε - q) with hΦ
  have hmem : ∀ {a}, a ∈ hc.1.toFinset ↔ a ∈ S := hc.1.mem_toFinset
  have hsep : ∀ a ∈ hc.1.toFinset, ∀ b ∈ hc.1.toFinset, a ≠ b → 2 * ε < ‖a - b‖ :=
    fun a ha b hb => hc.2.2.2 a (hmem.1 ha) b (hmem.1 hb)
  have hδ : ∀ q, ε ≤ q → max 0 (ε - q) = 0 := fun q hq => max_eq_left (by linarith)
  have hfar : ∀ w, (∀ a ∈ S, ε ≤ ‖w - a‖) → Φ w = w := fun w hw =>
    Straightening.radialShift_of_le hδ fun a ha => hw a (hmem.1 ha)
  have hnear : ∀ w, (∀ a ∈ S, w ≠ a) → ∀ a ∈ S, ‖w - a‖ < ε → ‖Φ w - a‖ = ε := by
    intro w hw a ha hwa
    rw [hΦ, Straightening.norm_radialShift_sub hsep hδ (hmem.2 ha) hwa (hw a ha) (by positivity),
      max_eq_right (by linarith)]
    ring
  have hout : ∀ w, (∀ a ∈ S, w ≠ a) → ∀ a ∈ S, ε ≤ ‖Φ w - a‖ := by
    intro w hw a ha
    by_cases hall : ∀ b ∈ S, ε ≤ ‖w - b‖
    · rw [hfar w hall]
      exact hall a ha
    · push Not at hall
      obtain ⟨b, hb, hwb⟩ := hall
      rcases eq_or_ne a b with rfl | hab
      · exact (hnear w hw a ha hwb).ge
      · have h1 := hnear w hw b hb hwb
        have := hc.2.2.2 a ha b hb hab
        have := norm_sub_le_norm_sub_add_norm_sub a (Φ w) b
        linarith [norm_sub_rev a (Φ w)]
  have hlt : ∀ w, (∀ a ∈ S, w ≠ a) → ‖w‖ < 1 → ‖Φ w‖ < 1 := by
    intro w hw h1
    by_cases hall : ∀ b ∈ S, ε ≤ ‖w - b‖
    · rwa [hfar w hall]
    · push Not at hall
      obtain ⟨b, hb, hwb⟩ := hall
      linarith [norm_le_insert' (Φ w) b, hnear w hw b hb hwb, hc.2.2.1 b hb]
  obtain ⟨c, hc1, -, hca⟩ := Straightening.exists_support_bound (S := hc.1.toFinset) (ρ := ε)
    fun a ha => hc.2.2.1 a (hmem.1 ha)
  have hbig : ∀ w, c < ‖w‖ → Φ w = w := fun w hw => hfar w fun a ha => by
    linarith [norm_le_insert' w a, hca a (hmem.2 ha)]
  have hs : IsOpen {w : ℂ | ∀ a ∈ S, w ≠ a} := by
    convert hc.1.isClosed.isOpen_compl using 1
    ext w
    exact ⟨fun h hw => h w hw rfl, fun h a ha e => h (e ▸ ha)⟩
  have hcont : ContinuousOn Φ {w | ∀ a ∈ S, w ≠ a} :=
    (Straightening.continuousOn_radialShift (continuous_const.max (continuous_const.sub
      continuous_id))).mono fun w hw a ha => hw a (hmem.1 ha)
  refine ⟨Straightening.fibreMap Φ, (Straightening.continuousOn_fibreMap hc1 hs hcont
    fun w _ h => hbig w h).mono fun p hp => hp.2, fun p hp hw => ⟨?_, fun a ha => ?_⟩,
    fun p hp => Straightening.fibreMap_of_eq (hfar _ hp.2)⟩
  · rcases lt_or_ge ‖secondCoord p‖ 1 with h | h
    · have h1 : 0 < 1 - ‖secondCoord p‖ ^ 2 := by nlinarith [norm_nonneg (secondCoord p)]
      have h2 : 0 ≤ 1 - ‖Φ (secondCoord p)‖ ^ 2 := by
        nlinarith [hlt _ hw h, norm_nonneg (Φ (secondCoord p))]
      nlinarith [Straightening.norm_fibreMap_sub_one h (hlt _ hw h), norm_nonneg p,
        norm_nonneg (Straightening.fibreMap Φ p), mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg h2 h1.le) (show ‖p‖ ^ 2 - 1 ≤ 0 by nlinarith [norm_nonneg p])]
    · rwa [Straightening.fibreMap_of_eq (hbig _ (hc1.trans_le h))]
  · rw [Straightening.secondCoord_fibreMap]
    exact hout _ hw a ha

end Kirby

end
