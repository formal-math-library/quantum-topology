import Canon.Lemmas.Kirby.FennRourkeWitness
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# The exchange of the two pairs of coordinates is isotopic to the identity

The exchange `(x₀, x₁, x₂, x₃) ↦ (x₂, x₃, x₀, x₁)` of the 3-sphere is the end of a smooth family
of rotations that starts at the identity: the plane of the differences `(x₀ - x₂, x₁ - x₃)` turns
by the angle `π t`, the sums stay.

## Main definitions

* `Export.swapIsotopy`: the family, as diffeomorphisms of the sphere.
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- The rotation by the angle `θ` of the plane of the differences of the two pairs of
coordinates. -/
def differenceRot (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(x 0 + x 2) / 2 + (Real.cos θ * ((x 0 - x 2) / 2) - Real.sin θ * ((x 1 - x 3) / 2)),
    (x 1 + x 3) / 2 + (Real.sin θ * ((x 0 - x 2) / 2) + Real.cos θ * ((x 1 - x 3) / 2)),
    (x 0 + x 2) / 2 - (Real.cos θ * ((x 0 - x 2) / 2) - Real.sin θ * ((x 1 - x 3) / 2)),
    (x 1 + x 3) / 2 - (Real.sin θ * ((x 0 - x 2) / 2) + Real.cos θ * ((x 1 - x 3) / 2))]

/-- The rotation keeps the norm. -/
theorem norm_differenceRot (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ‖differenceRot θ x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [differenceRot, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  simp
  linear_combination (((x.ofLp 0 - x.ofLp 2) / 2) ^ 2 + ((x.ofLp 1 - x.ofLp 3) / 2) ^ 2) *
    2 * Real.sin_sq_add_cos_sq θ

/-- The opposite angle gives the inverse rotation. -/
theorem differenceRot_neg (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    differenceRot (-θ) (differenceRot θ x) = x := by
  ext i
  fin_cases i
  · simp [differenceRot]
    linear_combination ((x.ofLp 0 - x.ofLp 2) / 2) * Real.sin_sq_add_cos_sq θ
  · simp [differenceRot]
    linear_combination ((x.ofLp 1 - x.ofLp 3) / 2) * Real.sin_sq_add_cos_sq θ
  · simp [differenceRot]
    linear_combination -((x.ofLp 0 - x.ofLp 2) / 2) * Real.sin_sq_add_cos_sq θ
  · simp [differenceRot]
    linear_combination -((x.ofLp 1 - x.ofLp 3) / 2) * Real.sin_sq_add_cos_sq θ

/-- The rotations are smooth jointly in the angle and the point. -/
theorem contDiff_differenceRot :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => differenceRot p.1 p.2 := by
  rw [contDiff_piLp]
  intro i
  fin_cases i <;> simp [differenceRot] <;> fun_prop

/-- The rotations of the sphere are smooth jointly in the parameter and the point. -/
theorem contMDiff_differenceRot :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (⟨differenceRot (Real.pi * p.1) p.2,
          mem_sphere_zero_iff_norm.2 ((norm_differenceRot _ _).trans
            (mem_sphere_zero_iff_norm.1 p.2.2))⟩ :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  haveI := Manifold.fact_finrank_euclideanSpace_succ 3
  refine ContMDiff.codRestrict_sphere ?_ _
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 4)) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (Real.pi * p.1, (p.2 : EuclideanSpace ℝ (Fin 4))) :=
    ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk_space
      ((contMDiff_coe_sphere.of_le le_top).comp contMDiff_snd)
  exact contDiff_differenceRot.contMDiff.comp h

/-- The family of diffeomorphisms from the identity to the exchange of the pairs. -/
def swapIsotopy (t : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun x := ⟨differenceRot (Real.pi * t) x,
    mem_sphere_zero_iff_norm.2 ((norm_differenceRot _ _).trans (mem_sphere_zero_iff_norm.1 x.2))⟩
  invFun x := ⟨differenceRot (Real.pi * -t) x,
    mem_sphere_zero_iff_norm.2 ((norm_differenceRot _ _).trans (mem_sphere_zero_iff_norm.1 x.2))⟩
  left_inv x := Subtype.ext (by rw [mul_neg]; exact differenceRot_neg _ _)
  right_inv x := Subtype.ext (by
    rw [mul_neg]
    simpa using differenceRot_neg (-(Real.pi * t)) (x : EuclideanSpace ℝ (Fin 4)))
  contMDiff_toFun := contMDiff_differenceRot.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := contMDiff_differenceRot.comp (contMDiff_const.prodMk contMDiff_id)

/-- The family starts at the identity. -/
theorem swapIsotopy_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : swapIsotopy 0 x = x := by
  refine Subtype.ext ?_
  change differenceRot (Real.pi * 0) x = x
  ext i
  fin_cases i <;> simp [differenceRot] <;> ring

/-- The family ends at the exchange. -/
theorem swapIsotopy_one (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    swapIsotopy 1 x = Kirby.swapDiffeomorph x := by
  refine Subtype.ext ?_
  change differenceRot (Real.pi * 1) x = Manifold.swapPairs (x : EuclideanSpace ℝ (Fin 4))
  rw [Manifold.swapPairs_apply]
  ext i
  fin_cases i <;> simp [differenceRot] <;> ring

end Export

end
