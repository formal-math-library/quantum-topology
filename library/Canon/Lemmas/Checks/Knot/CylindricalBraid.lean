import Canon.Knot.Transverse.BraidAxis
import Canon.Lemmas.Braid.AngularForm

/-!
# Closed braids in cylindrical coordinates

In cylindrical coordinates `(r, θ, z)` a link is a closed braid about the vertical axis when `θ`
increases along it.  `isClosedBraidAboutAxis_iff_exists_angle` shows that this is
`Knot.Link.IsClosedBraidAboutAxis`: every component has smooth coordinates `r > 0` and `θ` with
`θ' > 0`.
-/

open Real
open scoped Manifold ContDiff

namespace Checks.CylindricalBraid

variable {m : ℕ}

/-- A link is a closed braid about the vertical axis if and only if each of its components has
smooth cylindrical coordinates `r` and `θ`, with `r` positive and the derivative of `θ` positive
everywhere. -/
theorem isClosedBraidAboutAxis_iff_exists_angle
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    L.IsClosedBraidAboutAxis ↔ ∀ i, ∃ r θ : ℝ → ℝ, ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ θ ∧
      ∀ t, 0 < r t ∧ L i t 0 = r t * cos (θ t) ∧ L i t 1 = r t * sin (θ t) ∧
        0 < deriv θ t := by
  have hcoord (i : Fin m) (j : Fin 3) : ContDiff ℝ ∞ fun t => L i t j :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp (L.contDiff i)
  have hderiv (i : Fin m) (j : Fin 3) (t : ℝ) : deriv (fun t => L i t j) t = deriv (L i) t j :=
    (deriv_euclidean_apply ((L.contDiff i).differentiable (by simp) t) j).symm
  -- in cylindrical coordinates the form `x dy - y dx` is `r² dθ`
  have key {i : Fin m} {r θ : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hθ : ContDiff ℝ ∞ θ)
      (h0 : ∀ t, L i t 0 = r t * cos (θ t)) (h1 : ∀ t, L i t 1 = r t * sin (θ t)) (t : ℝ) :
      L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0 = r t ^ 2 * deriv θ t := by
    have hr' := (hr.differentiable (by simp) t).hasDerivAt
    have hθ' := (hθ.differentiable (by simp) t).hasDerivAt
    rw [← hderiv, ← hderiv, funext h0, funext h1, (hr'.fun_mul hθ'.cos).deriv,
      (hr'.fun_mul hθ'.sin).deriv, h0, h1]
    linear_combination r t ^ 2 * deriv θ t * sin_sq_add_cos_sq (θ t)
  refine ⟨fun h i => ?_, fun h i t => ?_⟩
  · have hN (t : ℝ) : 0 < L i t 0 ^ 2 + L i t 1 ^ 2 :=
      Knot.Link.AngularForm.sq_add_sq_pos (x := fun t => L i t 0) (y := fun t => L i t 1)
        (fun t => by simpa only [hderiv] using h i t) t
    have hper (j : Fin 3) : Function.Periodic (fun t => L i t j) (2 * π) := fun t => by
      simp only [L.periodic i t]
    obtain ⟨θ, k, hθ, -, hxy⟩ := Knot.Link.AngularForm.exists_polar_angle (hcoord i 0)
      (hcoord i 1) (hper 0) (hper 1) hN
    have hr : ContDiff ℝ ∞ fun t => √(L i t 0 ^ 2 + L i t 1 ^ 2) :=
      (((hcoord i 0).pow 2).add ((hcoord i 1).pow 2)).sqrt fun t => (hN t).ne'
    refine ⟨_, θ, hr, hθ, fun t => ⟨sqrt_pos.2 (hN t), (hxy t).1, (hxy t).2, ?_⟩⟩
    have := key hr hθ (fun t => (hxy t).1) (fun t => (hxy t).2) t
    exact pos_of_mul_pos_right (this ▸ h i t) (sq_nonneg _)
  · obtain ⟨r, θ, hr, hθ, hxy⟩ := h i
    rw [key hr hθ (fun t => (hxy t).2.1) (fun t => (hxy t).2.2.1) t]
    exact mul_pos (pow_pos (hxy t).1 2) (hxy t).2.2.2

end Checks.CylindricalBraid
