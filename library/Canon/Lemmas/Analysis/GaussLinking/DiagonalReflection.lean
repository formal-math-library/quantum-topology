/-
The Gauss linking integral under the reflection that exchanges the first and third coordinates,
and under a shift of the parameters of both curves.
-/
import Canon.Lemmas.Analysis.GaussLinking.Symmetry
import Canon.Lemmas.Analysis.GaussLinking.JumpFormula

/-!
# The reflection in the plane `x = z`

* `GaussLinking.diagonalReflection`: the reflection `(x, y, z) ↦ (z, y, x)` of `ℝ × ℝ × ℝ`.
* `GaussLinking.gaussLinking_diagonalReflection`: reflecting both curves changes the sign of the
  Gauss linking integral.
* `GaussLinking.gaussLinking_comp_add`: shifting the parameters of two periodic curves does not
  change their Gauss linking integral.
-/

namespace GaussLinking

/-- The reflection `(x, y, z) ↦ (z, y, x)` of `ℝ × ℝ × ℝ` in the plane `x = z`. -/
def diagonalReflection : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))))
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))))
    (fun _ => rfl) (fun _ => rfl)

/-- The diagonal reflection sends `(x, y, z)` to `(z, y, x)`. -/
theorem diagonalReflection_apply (p : ℝ × ℝ × ℝ) :
    diagonalReflection p = (p.2.2, p.2.1, p.1) := rfl

/-- Reflecting the two velocity vectors and the difference vector in the plane `x = z` changes the
sign of the Gauss integrand. -/
theorem gaussIntegrand_diagonalReflection (a b d : ℝ × ℝ × ℝ) :
    gaussIntegrand (diagonalReflection a) (diagonalReflection b) (diagonalReflection d) =
      -gaussIntegrand a b d := by
  have e₁ : det3 (diagonalReflection a) (diagonalReflection b) (diagonalReflection d) =
      -det3 a b d := by
    simp only [det3, diagonalReflection_apply]
    ring
  have e₂ : dot3 (diagonalReflection d) (diagonalReflection d) = dot3 d d := by
    simp only [dot3, diagonalReflection_apply]
    ring
  simp only [gaussIntegrand, e₁, e₂, neg_div]

/-- The velocity of a curve reflected in the plane `x = z` is the reflection of the velocity. -/
theorem deriv_diagonalReflection (c : ℝ → ℝ × ℝ × ℝ) (s : ℝ) :
    deriv (fun s => diagonalReflection (c s)) s = diagonalReflection (deriv c s) := by
  rw [← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv]
  have := ContinuousLinearEquiv.comp_fderiv (f := c) (x := s) diagonalReflection
  rw [show (fun s => diagonalReflection (c s)) = diagonalReflection ∘ c from rfl, this]
  rfl

/-- The Gauss linking integral changes sign when both curves are reflected in the plane
`x = z`. -/
theorem gaussLinking_diagonalReflection (T : ℝ) (c₁ c₂ : ℝ → ℝ × ℝ × ℝ) :
    gaussLinking T (fun s => diagonalReflection (c₁ s)) (fun t => diagonalReflection (c₂ t)) =
      -gaussLinking T c₁ c₂ := by
  unfold gaussLinking
  simp only [deriv_diagonalReflection, ← map_sub, gaussIntegrand_diagonalReflection,
    intervalIntegral.integral_neg]

/-- Shifting the parameters of two periodic curves does not change their Gauss linking
integral. -/
theorem gaussLinking_comp_add {T : ℝ} {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} (hp₁ : Function.Periodic c₁ T)
    (hp₂ : Function.Periodic c₂ T) (a b : ℝ) :
    gaussLinking T (fun s => c₁ (s + a)) (fun t => c₂ (t + b)) = gaussLinking T c₁ c₂ := by
  rw [gaussLinking_comp_add_left _ hp₁ a, gaussLinking_comp_add_right _ hp₂ b]

end GaussLinking
