import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Real lifts of circle-valued maps

A circle-valued map which is null-homotopic relative to a set has a continuous real lift which
vanishes on it; the change of a real lift of a path in the circle measures the obstruction.

## Main declarations

* `CobordismLow.liftChange`: the change of a real lift of a path in the circle.
* `CobordismLow.exists_circleLift_of_homotopy`: a relatively null-homotopic map lifts.
-/

open Set Function Topology unitInterval

noncomputable section

namespace CobordismLow

/-- The difference between the ends of any real lift of a path in the circle; it is `2π` times
the winding number when the path is closed. -/
def liftChange (c : C(I, Circle)) : ℝ :=
  Circle.isCoveringMap_exp.liftPath c (Complex.arg (c 0)) (Circle.exp_arg (c 0)).symm 1 -
    Complex.arg (c 0)

/-- The change of any continuous lift of a path is the same. -/
theorem liftChange_eq {c : C(I, Circle)} {Γ : I → ℝ} (hΓ : Continuous Γ)
    (h : ∀ t, Circle.exp (Γ t) = c t) : liftChange c = Γ 1 - Γ 0 := by
  have hd : Circle.exp (Complex.arg (c 0) - Γ 0) = 1 := by
    rw [Circle.exp_sub, Circle.exp_arg, h 0, div_self']
  have heq : (fun t ↦ Γ t + (Complex.arg (c 0) - Γ 0)) =
      Circle.isCoveringMap_exp.liftPath c (Complex.arg (c 0)) (Circle.exp_arg (c 0)).symm :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff _).mpr
      ⟨hΓ.add continuous_const,
        funext fun t ↦ by simp only [comp_apply, Circle.exp_add, h t, hd, mul_one],
        by simp⟩
  rw [liftChange, ← congr_fun heq 1]
  ring

/-- A constant path in the circle has no lift change. -/
@[simp]
theorem liftChange_const (z : Circle) : liftChange (.const I z) = 0 := by
  rw [liftChange_eq (Γ := fun _ ↦ Complex.arg z) continuous_const fun _ ↦
      Circle.exp_arg z, sub_self]

variable {X : Type*} [TopologicalSpace X] (θ : C(X, Circle))

/-- A circle-valued map joined to the constant `1` by a homotopy that is `1` on `A` has a
continuous real lift vanishing on `A`. -/
theorem exists_circleLift_of_homotopy {A : Set X} (H : C(I × X, Circle))
    (h0 : ∀ a, H (0, a) = 1) (h1 : ∀ a, H (1, a) = θ a) (hA : ∀ t, ∀ a ∈ A, H (t, a) = 1) :
    ∃ φ : C(X, ℝ), (∀ a, Circle.exp (φ a) = θ a) ∧ ∀ a ∈ A, φ a = 0 := by
  have hz : ∀ a, H (0, a) = Circle.exp ((ContinuousMap.const X (0 : ℝ)) a) := by simp [h0]
  let Q := Circle.isCoveringMap_exp.liftHomotopy H (ContinuousMap.const X (0 : ℝ)) hz
  have hQ : ∀ p, Circle.exp (Q p) = H p :=
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H _ hz)
  have hQ0 : ∀ a, Q (0, a) = 0 := fun a ↦
    Circle.isCoveringMap_exp.liftHomotopy_zero H _ hz a
  refine ⟨⟨fun a ↦ Q (1, a), by fun_prop⟩, fun a ↦ (hQ _).trans (h1 a), fun a ha ↦ ?_⟩
  have := liftChange_eq (c := .const I 1) (Γ := fun t ↦ Q (t, a)) (by fun_prop) fun t ↦ by
    rw [hQ, hA t a ha]
    rfl
  simpa [hQ0] using this.symm.trans (liftChange_const 1)

end CobordismLow
