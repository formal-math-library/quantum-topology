import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Path

/-!
# Two loops in an annulus without a point

In the image of the open annulus `Circle × ℝ` under an injective map, less the image of the point
`(1, 1)`, the core runs once around the annulus, and a small circle that touches the core at
`(1, 0)` runs once around the point.

## Main definitions

* `DefectTQFT.AGS.bandCoreLoop`: the core.
* `DefectTQFT.AGS.bandRimLoop`: the loop around the point.
-/

open Function Set
open scoped unitInterval

noncomputable section

namespace DefectTQFT.AGS

variable {M : Type*} [TopologicalSpace M] {Ψ : Circle × ℝ → M} (hΨ : Continuous Ψ)
  (hinj : Injective Ψ)

/-- The base point of the two loops. -/
def bandBase : ↥({Ψ (1, 1)}ᶜ : Set M) :=
  ⟨Ψ (1, 0), fun h => zero_ne_one (congrArg Prod.snd (hinj h))⟩

/-- The core of the annulus, away from the point. -/
def bandCoreLoop : Path (bandBase hinj) (bandBase hinj) where
  toFun t := ⟨Ψ (Circle.exp (2 * Real.pi * t), 0),
    fun h => zero_ne_one (congrArg Prod.snd (hinj h))⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [bandBase])
  target' := Subtype.ext (by simp [bandBase, Circle.exp_two_pi])

theorem bandRimLoop_ne (t : ℝ) :
    (Circle.exp (Real.sin t), 1 - Real.cos t) ≠ ((1, 1) : Circle × ℝ) := by
  intro h
  obtain ⟨he, hc⟩ := Prod.mk.injEq .. ▸ h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (he.trans Circle.exp_zero.symm)
  rw [zero_add] at hm
  rw [sub_eq_self] at hc
  have hs : Real.sin t ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq t]
  have h1 : (m : ℝ) ^ 2 * (2 * Real.pi) ^ 2 = 1 := by rw [← mul_pow, ← hm, hs]
  have h2 : (1 : ℝ) < (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp at h1
  · have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast (sq_pos_of_ne_zero hm0 : 0 < m ^ 2)
    nlinarith

/-- The small circle around the point, touching the core. -/
def bandRimLoop : Path (bandBase hinj) (bandBase hinj) where
  toFun t := ⟨Ψ (Circle.exp (Real.sin (2 * Real.pi * t)), 1 - Real.cos (2 * Real.pi * t)),
    fun h => bandRimLoop_ne _ (hinj h)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [bandBase])
  target' := Subtype.ext (by simp [bandBase])

/-- The core, in the annulus. -/
theorem coe_bandCoreLoop (t : I) :
    (bandCoreLoop hΨ hinj t : M) = Ψ (Circle.exp (2 * Real.pi * t), 0) :=
  rfl

/-- The circle, in the annulus. -/
theorem coe_bandRimLoop (t : I) :
    (bandRimLoop hΨ hinj t : M) =
      Ψ (Circle.exp (Real.sin (2 * Real.pi * t)), 1 - Real.cos (2 * Real.pi * t)) :=
  rfl

end DefectTQFT.AGS
