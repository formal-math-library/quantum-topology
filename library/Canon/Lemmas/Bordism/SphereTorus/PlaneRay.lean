/-
The rays of the plane are the directions.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Canon.Lemmas.Bordism.PlanePolar

/-!
# The rays of the plane

Every ray of the plane `ℝ²` is the ray `BordismB.MarkedSurface.planeRay θ` of a direction `θ`,
and two directions give the same ray exactly when they differ by a multiple of `2 π`.  The
reflection in the first axis sends the ray of direction `θ` to the ray of direction `-θ`.
-/

noncomputable section

namespace BordismB.SphereTorus

open BordismB.MarkedSurface

/-- The two coordinates of the point of the plane with polar coordinates `(r, θ)`. -/
theorem rayPolar_apply (r θ : ℝ) :
    polar r θ 0 = r * Real.cos θ ∧ polar r θ 1 = r * Real.sin θ := by
  simp [polar]

/-- A point of the plane is its norm times the unit vector of its argument. -/
theorem eq_norm_smul_polar_arg (v : EuclideanSpace ℝ (Fin 2)) :
    v = ‖(⟨v 0, v 1⟩ : ℂ)‖ • polar 1 (Complex.arg ⟨v 0, v 1⟩) := by
  ext i
  fin_cases i
  · simp [polar]
  · simp [polar]

/-- Two directions with the same unit vector have the same ray. -/
theorem planeRay_eq_of_polar_eq {θ θ' : ℝ} (h : polar 1 θ = polar 1 θ') :
    planeRay θ = planeRay θ' :=
  (ray_eq_iff _ _).2 (h ▸ SameRay.refl _)

end BordismB.SphereTorus

namespace BordismB.MarkedSurface

open BordismB.SphereTorus

/-- The point of the plane with polar coordinates `(r, θ)` is `r` times the point with polar
coordinates `(1, θ)`. -/
theorem polar_eq_smul (r θ : ℝ) : polar r θ = r • polar 1 θ := by
  ext i
  fin_cases i <;> simp [polar]

/-- Every ray of the plane is the ray of a direction. -/
theorem exists_planeRay_eq (u : Module.RaySpace (EuclideanSpace ℝ (Fin 2))) :
    ∃ θ : ℝ, planeRay θ = u := by
  induction u using Module.Ray.ind with
  | h v hv =>
    have hz : (⟨v 0, v 1⟩ : ℂ) ≠ 0 := fun h => hv (by
      ext i
      fin_cases i
      · simpa using congrArg Complex.re h
      · simpa using congrArg Complex.im h)
    refine ⟨Complex.arg ⟨v 0, v 1⟩, (ray_eq_iff _ _).2 ?_⟩
    have h := SameRay.sameRay_pos_smul_right (R := ℝ) (S := ℝ)
      (polar 1 (Complex.arg ⟨v 0, v 1⟩)) (norm_pos_iff.2 hz)
    rwa [← eq_norm_smul_polar_arg v] at h

/-- Two directions give the same ray of the plane exactly when they differ by a multiple of
`2 π`. -/
theorem planeRay_eq_iff (θ θ' : ℝ) :
    planeRay θ = planeRay θ' ↔ ∃ n : ℤ, θ' - θ = n * (2 * Real.pi) := by
  constructor
  · intro h
    obtain ⟨r₁, r₂, hr₁, hr₂, h⟩ :=
      ((ray_eq_iff _ _).1 h).exists_pos (polar_one_ne_zero θ) (polar_one_ne_zero θ')
    have h0 : r₁ * Real.cos θ = r₂ * Real.cos θ' := by
      simpa [polar] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 : r₁ * Real.sin θ = r₂ * Real.sin θ' := by
      simpa [polar] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    have hsq : r₁ ^ 2 = r₂ ^ 2 := by
      have e₁ := Real.sin_sq_add_cos_sq θ
      have e₂ := Real.sin_sq_add_cos_sq θ'
      calc r₁ ^ 2 = (r₁ * Real.sin θ) ^ 2 + (r₁ * Real.cos θ) ^ 2 := by
            rw [mul_pow, mul_pow, ← mul_add, e₁, mul_one]
        _ = (r₂ * Real.sin θ') ^ 2 + (r₂ * Real.cos θ') ^ 2 := by rw [h0, h1]
        _ = r₂ ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, e₂, mul_one]
    have hr : r₁ = r₂ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
      · exact h
      · linarith
    subst hr
    have hc : Real.cos θ' = Real.cos θ := (mul_left_cancel₀ hr₁.ne' h0).symm
    have hs : Real.sin θ' = Real.sin θ := (mul_left_cancel₀ hr₁.ne' h1).symm
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    exact ⟨k, by rw [hk]; ring⟩
  · rintro ⟨n, hn⟩
    have h' : θ' = θ + n * (2 * Real.pi) := by linarith
    have hp : polar 1 θ' = polar 1 θ := by
      rw [h', polar, polar, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact (planeRay_eq_of_polar_eq hp).symm

/-- A linear automorphism of the plane which is the reflection `(a, b) ↦ (a, -b)` sends the ray
of direction `θ` to the ray of direction `-θ`. -/
theorem rayMap_planeRay_of_reflection
    (R : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hR : ∀ v, R v = !₂[v 0, -v 1]) (θ : ℝ) :
    Module.Ray.map R (planeRay θ) = planeRay (-θ) := by
  have hp : R (polar 1 θ) = polar 1 (-θ) := by
    rw [hR, (rayPolar_apply 1 θ).1, (rayPolar_apply 1 θ).2, polar, Real.cos_neg, Real.sin_neg,
      mul_neg]
  rw [planeRay, Module.Ray.map_apply]
  exact (ray_eq_iff _ _).2 (hp ▸ SameRay.refl _)

end BordismB.MarkedSurface
