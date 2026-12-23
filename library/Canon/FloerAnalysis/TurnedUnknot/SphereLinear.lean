/-
The diffeomorphism of the unit sphere that a linear automorphism of its space induces.
-/
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Lemmas.Manifold.Orientation.SphereRetraction

/-!
# Linear automorphisms on the unit sphere

A linear automorphism `A` of `ℝⁿ⁺¹` permutes the rays from the origin, so it acts on the unit
sphere by `x ↦ A x / ‖A x‖`.

## Main definitions

* `Manifold.sphereLinear A`: this diffeomorphism.

## Main results

* `Manifold.preserves_sphereLinear_of_det_neg`: it reverses the orientation when the determinant is
  negative.
-/

open scoped Manifold ContDiff
open Metric Module
open Schoenflies (sphereRetraction coe_sphereRetraction sphereRetraction_coe)

noncomputable section

namespace Manifold

variable {n : ℕ}

/-- A linear automorphism carries the points of the sphere to vectors other than zero. -/
theorem linear_coe_sphere_ne_zero
    (A : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : A x ≠ 0 := fun h =>
  ne_zero_of_mem_unit_sphere x (A.map_eq_zero_iff.1 h)

/-- The action of a linear automorphism on the rays through the points of the sphere is smooth. -/
theorem contMDiff_sphereRetraction_linear
    (A : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      sphereRetraction n (A x) := fun x =>
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  (contMDiffAt_sphereRetraction (linear_coe_sphere_ne_zero A x)).comp x
    ((A.contDiff.contMDiff.comp (contMDiff_coe_sphere (n := n))) x)

/-- The diffeomorphism `x ↦ A x / ‖A x‖` of the unit sphere. -/
def sphereLinear (A : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  have key : ∀ (A : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      sphereRetraction n (A.symm (sphereRetraction n (A x))) = x := fun A x => by
    have h := linear_coe_sphere_ne_zero A x
    have h' : A.symm (‖A x‖⁻¹ • A x) = ‖A x‖⁻¹ • (x : EuclideanSpace ℝ (Fin (n + 1))) := by
      rw [map_smul, A.symm_apply_apply]
    have hn : ‖A x‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 h)
    refine Subtype.ext ?_
    rw [coe_sphereRetraction h, h',
      coe_sphereRetraction (smul_ne_zero hn (ne_zero_of_mem_unit_sphere x)), norm_smul, norm_inv,
      norm_norm, norm_eq_of_mem_sphere, mul_one, smul_smul, inv_mul_cancel₀ hn, one_smul]
  { toFun := fun x => sphereRetraction n (A x)
    invFun := fun x => sphereRetraction n (A.symm x)
    left_inv := key A
    right_inv := key A.symm
    contMDiff_toFun := contMDiff_sphereRetraction_linear A
    contMDiff_invFun := contMDiff_sphereRetraction_linear A.symm }

/-- The diffeomorphism, on a point. -/
theorem coe_sphereLinear
    (A : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (sphereLinear A x : EuclideanSpace ℝ (Fin (n + 1))) = ‖A x‖⁻¹ • A x :=
  coe_sphereRetraction (linear_coe_sphere_ne_zero A x)

/-- A linear automorphism multiplies the determinant of a frame by its own determinant. -/
theorem det_cons_linear
    (A : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin (n + 1))) {v w : Fin n → EuclideanSpace ℝ (Fin (n + 1))}
    (h : ∀ j, w j = A (v j)) :
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (Fin.cons (A x) w) =
      LinearMap.det (A.toLinearEquiv :
        EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) *
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (Fin.cons x v) := by
  rw [← Basis.det_comp]
  exact congrArg _ (funext fun i => Fin.cases rfl h i)

/-- **A linear automorphism of negative determinant reverses the orientation of the sphere.** -/
theorem preserves_sphereLinear_of_det_neg [NeZero n]
    {A : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hA : LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) < 0) :
    (sphereOrientation n).Preserves (-sphereOrientation n) (sphereLinear A) := fun x => by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  refine (Orientation.preservesAt_or_neg (sphereOrientation n) (sphereOrientation n)
    ((sphereLinear A).mfderivToContinuousLinearEquiv (by simp) x).bijective).resolve_left
      fun h => ?_
  have hcard : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) =
      finrank ℝ (TangentSpace (𝓡 n) x) := by
    rw [Fintype.card_fin]
    rfl
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) := by
    rw [finrank_euclideanSpace_fin]
    exact ⟨0⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  let b := ((sphereOrientation n).toFun x).someBasis hcard
  have hb : b.orientation = (sphereOrientation n).toFun x :=
    ((sphereOrientation n).toFun x).someBasis_orientation hcard
  have hι : MDifferentiableAt (𝓡 n) (𝓡 (n + 1))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _) x :=
    (contMDiff_coe_sphere x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hf := (A.hasFDerivAt (x := (x : EuclideanSpace ℝ (Fin (n + 1))))).hasMFDerivAt.comp x
    hι.hasMFDerivAt
  have h1 := (Orientation.preservesAt_sphereRetraction_iff finrank_euclideanSpace_fin
    hf.mdifferentiableAt (linear_coe_sphere_ne_zero A x) b hb).1 h
  have h2 := (basis_orientation_eq_sphereOrientation_iff n x b).1 hb
  rw [hf.mfderiv] at h1
  refine absurd h1 (not_lt.2 ((det_cons_linear A x fun j => ?_).trans_le
    (mul_nonpos_of_nonpos_of_nonneg hA.le h2.le)))
  rfl

end Manifold
