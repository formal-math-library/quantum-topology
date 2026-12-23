/-
The figure-eight immersion of the circle in the plane.
-/
import Canon.Geometry.Manifold.VectorBundle.Tangent.Widening.ExampleSphereNormalLine
import Canon.Lemmas.Manifold.NormalBundleTrivialization

/-!
# The figure-eight immersion of the circle in the plane

The map `(x, y) ↦ (x, x y)` of the plane carries the unit circle `S¹ ⊂ ℝ²` to a figure eight: the
points `(0, 1)` and `(0, -1)` both go to the origin.  Its restriction to the circle is an
immersion of the circle in the plane that is not injective.

## Main definitions and results

* `Manifold.planeFold`: the map `(x, y) ↦ (x, x y)`.
* `Manifold.circleFigureEight`: its restriction to the unit circle.
* `Manifold.isSmoothImmersion_circleFigureEight`: it is an immersion.
* `Manifold.circleFigureEight_north`, `Manifold.circleFigureEight_south`: the two points over the
  crossing.
* `Manifold.single_sub_single_mem_normalSpace_circleFigureEight_north`,
  `Manifold.single_sub_single_not_mem_normalSpace_circleFigureEight_south`: the vector `(1, -1)`
  is normal at one of them and not at the other.
-/

open Bundle Metric Set
open scoped ContDiff InnerProductSpace Manifold

namespace Manifold

/-- The map `(x, y) ↦ (x, x y)` of the plane. -/
noncomputable def planeFold (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  p 0 • EuclideanSpace.single 0 1 + (p 0 * p 1) • EuclideanSpace.single 1 1

/-- The first coordinate of `planeFold (x, y)` is `x`. -/
theorem planeFold_apply_zero (p : EuclideanSpace ℝ (Fin 2)) : planeFold p 0 = p 0 := by
  simp [planeFold]

/-- The second coordinate of `planeFold (x, y)` is `x y`. -/
theorem planeFold_apply_one (p : EuclideanSpace ℝ (Fin 2)) : planeFold p 1 = p 0 * p 1 := by
  simp [planeFold]

/-- The derivative of `(x, y) ↦ (x, x y)` at `p` is `(a, b) ↦ (a, p₀ b + p₁ a)`. -/
theorem hasFDerivAt_planeFold (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt planeFold
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) +
        (p 0 • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
          p 1 • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))) p :=
  ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.smul_const
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))).add
    (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.mul
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).smul_const
      (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)))

/-- The derivative of `(x, y) ↦ (x, x y)` at `p` sends `(a, b)` to `(a, p₀ b + p₁ a)`. -/
theorem fderiv_planeFold_apply (p t : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ planeFold p t =
      t 0 • EuclideanSpace.single 0 1 + (p 0 * t 1 + p 1 * t 0) • EuclideanSpace.single 1 1 := by
  rw [(hasFDerivAt_planeFold p).fderiv]
  simp

/-- The map `(x, y) ↦ (x, x y)` is smooth. -/
theorem contDiff_planeFold : ContDiff ℝ ∞ planeFold :=
  ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.smul
      contDiff_const).add
    (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.mul
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).smul
      contDiff_const)

/-- The figure-eight immersion of the circle in the plane: the restriction to the unit circle
`S¹ ⊂ ℝ²` of the map `(x, y) ↦ (x, x y)`. -/
noncomputable def circleFigureEight (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    EuclideanSpace ℝ (Fin 2) :=
  planeFold (v : EuclideanSpace ℝ (Fin 2))

/-- The two points `(0, 1)` and `(0, -1)` of the circle. -/
theorem circleFigureEight_north :
    circleFigureEight ⟨EuclideanSpace.single 1 1, by simp⟩ = 0 := by
  ext i
  fin_cases i <;> simp [circleFigureEight, planeFold]

/-- The figure eight passes through the origin a second time, at `(0, -1)`. -/
theorem circleFigureEight_south :
    circleFigureEight ⟨EuclideanSpace.single 1 (-1), by simp⟩ = 0 := by
  ext i
  fin_cases i <;> simp [circleFigureEight, planeFold]

/-- The differential of the figure-eight map of the circle at `v` is the derivative of
`(x, y) ↦ (x, x y)` at `v` after the differential of the inclusion of the circle. -/
theorem mfderiv_circleFigureEight_apply (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (w : TangentSpace (𝓡 1) v) :
    mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) circleFigureEight v w =
      fderiv ℝ planeFold (v : EuclideanSpace ℝ (Fin 2))
        (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) v w) := by
  obtain ⟨hc, -⟩ := SphereNormalLine.isSmoothImmersion_coe 1
  have hcomp : mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) circleFigureEight v =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planeFold
        (v : EuclideanSpace ℝ (Fin 2))).comp
        (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) v) :=
    mfderiv_comp v (contDiff_planeFold.contMDiff.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))
  rw [hcomp, mfderiv_eq_fderiv]
  rfl

/-- The figure-eight map of the circle is an immersion: it is smooth, and its differential is
injective at every point.  A tangent vector `t = (a, b)` of the circle at `v`, orthogonal to `v`,
goes to `(a, v₀ b + v₁ a)`, which is zero only if `t` is. -/
theorem isSmoothImmersion_circleFigureEight :
    IsSmoothImmersion (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) circleFigureEight := by
  obtain ⟨hc, hinj⟩ := SphereNormalLine.isSmoothImmersion_coe 1
  refine ⟨contDiff_planeFold.contMDiff.comp hc, fun v ↦ ?_⟩
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  refine (injective_iff_map_eq_zero _).1 (hinj v) w ?_
  rw [mfderiv_circleFigureEight_apply] at hw
  set t : EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) v w with ht
  have hperp : inner ℝ (v : EuclideanSpace ℝ (Fin 2)) t = 0 := by
    have h1 : t ∈ (ℝ ∙ (v : EuclideanSpace ℝ (Fin 2)))ᗮ := by
      rw [← SphereNormalLine.range_mfderiv_coe 1 v]
      exact ⟨w, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h1
  have hw' : t 0 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) +
      ((v : EuclideanSpace ℝ (Fin 2)) 0 * t 1 + (v : EuclideanSpace ℝ (Fin 2)) 1 * t 0) •
        (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    rw [← fderiv_planeFold_apply]
    exact hw
  have h0 : t 0 = 0 := by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hw'
  have h1 : (v : EuclideanSpace ℝ (Fin 2)) 0 * t 1 = 0 := by
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hw'
    simpa [h0] using h
  have h2 : (v : EuclideanSpace ℝ (Fin 2)) 1 * t 1 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hperp
    simpa [h0, mul_comm] using hperp
  have hnorm : (v : EuclideanSpace ℝ (Fin 2)) 0 * (v : EuclideanSpace ℝ (Fin 2)) 0 +
      (v : EuclideanSpace ℝ (Fin 2)) 1 * (v : EuclideanSpace ℝ (Fin 2)) 1 = 1 := by
    have h := real_inner_self_eq_norm_sq (v : EuclideanSpace ℝ (Fin 2))
    rw [norm_eq_of_mem_sphere v, PiLp.inner_apply, Fin.sum_univ_two] at h
    simpa [sq] using h
  have h3 : t 1 = 0 := by
    linear_combination (-(t 1)) * hnorm + (v : EuclideanSpace ℝ (Fin 2)) 0 * h1 +
      (v : EuclideanSpace ℝ (Fin 2)) 1 * h2
  show t = 0
  ext i
  fin_cases i
  · exact h0
  · exact h3

/-- At the point `(0, 1)` of the circle the vector `(1, -1)` is normal to the figure eight. -/
theorem single_sub_single_mem_normalSpace_circleFigureEight_north :
    (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) ∈
      (normalSpace (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) circleFigureEight
        ⟨EuclideanSpace.single 1 1, by simp⟩ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := by
  refine (mem_normalSpace_iff_forall_inner _ _ _).2 fun u ↦ ?_
  rw [mfderiv_circleFigureEight_apply]
  set t : EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
    ⟨EuclideanSpace.single 1 1, by simp⟩ u with ht
  show inner ℝ (fderiv ℝ planeFold (EuclideanSpace.single 1 1) t)
    (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) = 0
  rw [fderiv_planeFold_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp

/-- At the point `(0, -1)` of the circle, which the figure eight also sends to the origin, the
vector `(1, -1)` is not normal: it is tangent there. -/
theorem single_sub_single_not_mem_normalSpace_circleFigureEight_south :
    (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) ∉
      (normalSpace (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) circleFigureEight
        ⟨EuclideanSpace.single 1 (-1), by simp⟩ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := by
  intro h
  have hmem : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ∈
      (ℝ ∙ (EuclideanSpace.single 1 (-1) : EuclideanSpace ℝ (Fin 2)))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [EuclideanSpace.inner_single_left]
  rw [← SphereNormalLine.range_mfderiv_coe 1 ⟨EuclideanSpace.single 1 (-1), by simp⟩] at hmem
  obtain ⟨u, hu⟩ := hmem
  have h1 := (mem_normalSpace_iff_forall_inner _ _ _).1 h u
  rw [mfderiv_circleFigureEight_apply] at h1
  replace hu : mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
      ⟨EuclideanSpace.single 1 (-1), by simp⟩ u = EuclideanSpace.single 0 1 := hu
  rw [hu] at h1
  have h2 : inner ℝ (fderiv ℝ planeFold (EuclideanSpace.single 1 (-1))
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) = 0 := h1
  rw [fderiv_planeFold_apply, PiLp.inner_apply, Fin.sum_univ_two] at h2
  simp at h2

end Manifold
