/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.ClosedBraid.CircleAngle
import Canon.Lemmas.Topology.AnnulusCore

/-!
# Winding once around a point

## Main result

* `Diagram.windsOnceAround_iff_homotopic_id`: the curve is seen from the point in a direction that,
  as a map of the circle to itself, is homotopic to the identity.
-/

namespace Diagram

/-- `Diagram.WindsOnceAround` says that a closed curve avoids the point `O` and that its direction
from `O`, a map of the circle to itself, is homotopic to the identity. -/
theorem windsOnceAround_iff_homotopic_id {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {O : EuclideanSpace ℝ (Fin 2)} (hγ : Continuous γ) (hper : Function.Periodic γ (2 * Real.pi)) :
    WindsOnceAround γ O ↔ ∃ c : C(Circle, Circle), c.Homotopic (.id _) ∧ ∀ t, ∃ r : ℝ, 0 < r ∧
      Complex.orthonormalBasisOneI.repr.symm (γ t - O) = r * (c (Circle.exp t) : ℂ) := by
  constructor
  · rintro ⟨-, -, ρ, θ, hθ, hθp, hpolar⟩
    obtain ⟨c, hc, hcz, hdeg⟩ := exists_complex_loop (d := 1) hγ hper hθ hpolar
      (fun t => by rw [hθp t]; simp)
    refine ⟨_, Circle.homotopic_of_degree_eq (hdeg.trans Circle.degree_id.symm), fun t =>
      ⟨‖c (Circle.exp t)‖, norm_pos_iff.2 (hc _), ?_⟩⟩
    rw [Surface.Disc.coe_directionFrom, sub_zero, ← hcz]
    exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hc _)))).symm
  · rintro ⟨c, hc, h⟩
    choose r hr h using h
    obtain ⟨F, hF⟩ := Circle.exists_lift c
    refine ⟨hγ, hper, r, F, F.continuous, fun t => ?_, fun t => ⟨hr t, ?_⟩⟩
    · rw [Circle.lift_add_two_pi F.continuous hF, Circle.degree_eq_of_homotopic hc,
        Circle.degree_id, Int.cast_one, one_mul]
    · apply sub_left_injective (b := O)
      apply Complex.orthonormalBasisOneI.repr.symm.injective
      rw [repr_symm_polarPoint_sub, h, hF]

end Diagram
