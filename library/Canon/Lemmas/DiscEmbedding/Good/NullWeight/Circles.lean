/-
Circles read by their angle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Circles read by their angle

A map of the segment `[-1/2, 1/2]` with equal values at the ends is a map of the circle, and a map
of the circle is determined by its values at the angles in `(-1/2, 1/2]`.
-/

open Set

namespace DiscEmbedding

variable {X : Type*}

/-- Every point of the circle has an angle in `(-1/2, 1/2]`. -/
theorem exists_angle (z : Circle) :
    ∃ y ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2), Circle.exp (2 * Real.pi * y) = z := by
  have hpi := Real.pi_pos
  refine ⟨Complex.arg (z : ℂ) / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith [Complex.neg_pi_lt_arg (z : ℂ)]
  · rw [div_le_iff₀ (by positivity)]
    linarith [Complex.arg_le_pi (z : ℂ)]
  · rw [mul_div_cancel₀ _ (by positivity)]
    exact Circle.exp_arg z

variable [TopologicalSpace X]

/-- Two maps of the circle with the same values at all angles in `(-1/2, 1/2]` are equal. -/
theorem circleMap_ext {γ γ' : C(Circle, X)}
    (h : ∀ y ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2),
      γ (Circle.exp (2 * Real.pi * y)) = γ' (Circle.exp (2 * Real.pi * y))) : γ = γ' :=
  ContinuousMap.ext fun z => by
    obtain ⟨y, hy, rfl⟩ := exists_angle z
    exact h y hy

/-- **A map of the segment with equal values at the ends is a map of the circle.** -/
theorem exists_circle_map_of_eq {f : ℝ → X} (hf : ContinuousOn f (Icc (-(1 / 2 : ℝ)) (1 / 2)))
    (h : f (-(1 / 2)) = f (1 / 2)) : ∃ γ : C(Circle, X),
      ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), γ (Circle.exp (2 * Real.pi * y)) = f y := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let F : AddCircle (1 : ℝ) → X := AddCircle.liftIco 1 (-(1 / 2)) f
  have hF : Continuous F := AddCircle.liftIco_continuous
    (by rw [h]; norm_num) (by norm_num at hf ⊢; exact hf)
  refine ⟨⟨F ∘ (AddCircle.homeomorphCircle (one_ne_zero' ℝ)).symm,
    hF.comp (Homeomorph.continuous _)⟩, fun y hy => ?_⟩
  have he : (AddCircle.homeomorphCircle (one_ne_zero' ℝ)).symm (Circle.exp (2 * Real.pi * y)) =
      (y : AddCircle (1 : ℝ)) := by
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      div_one]
  change F _ = _
  rw [he]
  rcases hy.2.eq_or_lt with rfl | hlt
  · rw [show ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((-(1 / 2) : ℝ) : AddCircle (1 : ℝ)) from
      ((AddCircle.coe_add_period (1 : ℝ) (-(1 / 2))).symm.trans (by norm_num)).symm, ← h]
    exact AddCircle.liftIco_coe_apply ⟨le_rfl, by norm_num⟩
  · exact AddCircle.liftIco_coe_apply ⟨hy.1, by linarith⟩

end DiscEmbedding
