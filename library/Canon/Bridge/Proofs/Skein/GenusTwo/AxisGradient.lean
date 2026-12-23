/-
The gradient on the plane of the axis.
-/
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcBand

/-!
# The gradient on the plane of the axis

The reflection in the plane of the axis keeps the profile of the standard surface, so on this plane
the gradient is in the plane.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- The reflection in the plane of the axis. -/
def reflect : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ Space -
    (2 : ℝ) • (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

theorem reflect_apply (x : Space) : reflect x = !₂[x 0, -x 1, x 2] := by
  ext i; fin_cases i <;> simp [reflect, two_mul]

/-- The reflection keeps the rounded profile. -/
theorem rounded_reflect (g : ℕ) (q : Space) :
    rounded g (reflect q) = rounded g q := by
  simp only [rounded, profile, reflect_apply]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  cases l <;> simp [factor]

/-- The gradient commutes with the reflection. -/
theorem gradient_reflect (q : Space) :
    StandardCollar.gradient g (reflect q) = reflect (StandardCollar.gradient g q) := by
  have hd := fderiv_comp q ((contDiff_rounded g).differentiable (by simp) (reflect q))
    reflect.differentiableAt
  rw [show rounded g ∘ reflect = rounded g from funext (rounded_reflect g), reflect.fderiv] at hd
  have key : ∀ l : Fin 3, fderiv ℝ (rounded g) q (reflect (EuclideanSpace.single l 1)) =
      fderiv ℝ (rounded g) (reflect q) (EuclideanSpace.single l 1) := fun l => by
    rw [hd, ContinuousLinearMap.comp_apply]
    congr 1
    rw [reflect_apply, reflect_apply]
    ext i; fin_cases i <;> simp
  have hs : ∀ l : Fin 3, reflect (EuclideanSpace.single l 1) =
      (if l = 1 then -1 else 1 : ℝ) • EuclideanSpace.single l 1 := fun l => by
    rw [reflect_apply]
    ext i; fin_cases l <;> fin_cases i <;> simp
  ext l
  have := key l
  rw [hs, map_smul, smul_eq_mul] at this
  rw [reflect_apply (StandardCollar.gradient g q)]
  fin_cases l <;> simp [StandardCollar.gradient] at this ⊢ <;> linarith

/-- On the plane of the axis the gradient is in the plane. -/
theorem gradient_one_of_axis {q : Space} (hq : q 1 = 0) :
    StandardCollar.gradient g q 1 = 0 := by
  have h := congrArg (· 1) (gradient_reflect (g := g) q)
  rw [show reflect q = q by rw [reflect_apply]; ext i; fin_cases i <;> simp [hq],
    reflect_apply] at h
  simp at h
  linarith

end Canon.StandardSurface

end
