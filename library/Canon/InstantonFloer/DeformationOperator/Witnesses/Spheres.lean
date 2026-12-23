/-
An exact 1-form on the two spheres and its covariant derivative at one point.
-/
import Canon.InstantonFloer.DeformationOperator.Witnesses.Estimates
import Canon.Lemmas.InstantonFloer.SobolevRough

/-!
# An exact 1-form on the two spheres

On the product of the two spheres an exact orbifold 1-form along the axis of the half turn is given
near one point by `(x₀ - 2) dx₀`, so its covariant derivative there is `dx₀ ⊗ dx₀`.

## Main results

* `InstantonFloer.covDeriv_squareForm`: the covariant derivative.
-/

open Matrix Filter
open scoped ContDiff Topology

noncomputable section

namespace InstantonFloer

open ConeBundleSanity SobolevRough

/-- The exact 1-form on the two spheres with the profile `(t - 2)² / 2`. -/
def squareForm : spheres.forms 1 :=
  ⟨field fun t => (t - 2) ^ 2 / 2, field_mem_forms (by fun_prop)⟩

/-- Near the point `(2, 0, 1, 0)` of the first chart the form is `(x₀ - 2) dx₀` along the axis. -/
theorem squareForm_eventuallyEq :
    squareForm.1 ((false, false) : Bool × Bool) =ᶠ[𝓝 ![2, 0, 1, 0]]
      fun x idx => if idx 0 = 0 then (x 0 - 2) • axisVec else 0 := by
  filter_upwards [(potential_eventuallyEq fun t => (t - 2) ^ 2 / 2).eventuallyEq_nhds] with x hx
  funext idx
  have hd : HasFDerivAt (fun y : Coord => (y 0 - 2) ^ 2 / 2)
      ((x 0 - 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x := by
    have h := (((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 0 x).sub_const 2).pow 2
      ).mul_const (1 / 2 : ℝ)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => by simp; ring)
    ext s
    simp
    ring
  change partialDeriv (idx 0) _ x • axisVec = _
  rw [partialDeriv, hx.fderiv_eq, hd.fderiv]
  by_cases h : idx 0 = 0 <;> simp [h, eq_comm]

/-- The covariant derivative of the form at that point. -/
theorem covDeriv_squareForm (μ ν : Fin 4) : covDeriv gram (fun _ _ => 0)
    (squareForm.1 ((false, false) : Bool × Bool)) ![2, 0, 1, 0] ![μ, ν] =
      if μ = 0 ∧ ν = 0 then axisVec else 0 := by
  have hd : partialDeriv μ (fun x : Coord => if ν = 0 then (x 0 - 2) • axisVec else 0)
      ![2, 0, 1, 0] = if μ = 0 ∧ ν = 0 then axisVec else 0 := by
    by_cases hν : ν = 0
    · have h := (((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 0
        ![2, 0, 1, 0]).sub_const 2).smul_const axisVec)
      simp only [hν, if_true, partialDeriv, h.fderiv]
      by_cases hμ : μ = 0 <;> simp [hμ, eq_comm]
    · simp [hν, partialDeriv]
  rw [covDeriv_congr squareForm_eventuallyEq]
  simp [covDeriv, Fin.tail, hd]

/-- The first coefficient of the metric at that point. -/
theorem gram_zero_zero : gram ![2, 0, 1, 0] 0 0 = 4 / 25 := by
  norm_num [gram, factor, complexA, Complex.normSq_apply]

end InstantonFloer
