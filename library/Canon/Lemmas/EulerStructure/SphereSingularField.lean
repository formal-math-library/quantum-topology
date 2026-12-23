/-
The singular vector field of the 3-sphere triangulated by the boundary of a 4-simplex.
-/
import Canon.Lemmas.Manifold.QuaternionFrame
import Canon.Lemmas.Manifold.SphereTriangulationClass

/-!
# The singular vector field of the triangulated 3-sphere

The 3-sphere is triangulated by the boundary of the 4-simplex (`Manifold.sphereTriangulation 3`),
and its tangent bundle is trivialised by the quaternion frame (`Manifold.quatFrame`).  On the
standard simplex the vector field with components `y i * (∑ j, y j ^ 2 - y i)` is tangent to every
face and vanishes at the barycentres of the faces.  Its image under the differential of the
triangulation is a vector field on the whole sphere, continuous across the simplices, whose
coefficients in the quaternion frame are written out here (`Manifold.sphereSingularCoeff`).

## Main results

* `Manifold.continuous_sphereSingularCoeff`: the coefficients are continuous.
* `Manifold.quatFrame_sphereSingularCoeff`: the field with these coefficients is, at every point
  of every closed simplex, the image of the vector `y i * (∑ j, y j ^ 2 - y i)` under any
  derivative of the triangulation within this simplex.
* `Manifold.sphereSingularCoeff_eq_zero_iff`: it vanishes exactly where the vector
  `y i * (∑ j, y j ^ 2 - y i)` does.
* `Manifold.exists_sphereSingularCoeff_ne_zero`: it does not vanish everywhere.
-/

open scoped Manifold ContDiff
open Metric Module Set AbstractSimplicialComplex

namespace Manifold

/-- On the hyperplane of coordinates of sum one, the components `y i * (∑ j, y j ^ 2 - y i)` have
sum zero. -/
theorem sum_mul_sum_sq_sub {ι : Type*} [Fintype ι] (y : ι → ℝ) (hy : ∑ i, y i = 1) :
    ∑ i, y i * (∑ j, y j ^ 2 - y i) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy, one_mul, ← sq, sub_self]

/-- The barycentric coordinates of a point of the sphere `Sⁿ` in its triangulation by the
boundary of the simplex. -/
noncomputable def sphereBarycentric (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : Fin (n + 2) → ℝ :=
  ((sphereTriangulation n).toHomeomorph.symm x).1

/-- The barycentric coordinates of a point of the sphere are those of a point of the boundary of
the simplex. -/
theorem sphereBarycentric_mem (n : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereBarycentric n x ∈ (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization :=
  ((sphereTriangulation n).toHomeomorph.symm x).2

/-- The barycentric coordinates of the image of a point of the boundary of the simplex. -/
theorem sphereBarycentric_toHomeomorph (n : ℕ)
    (y : (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization) :
    sphereBarycentric n ((sphereTriangulation n).toHomeomorph y) = y :=
  congrArg Subtype.val ((sphereTriangulation n).toHomeomorph.symm_apply_apply y)

/-- The barycentric coordinates depend continuously on the point of the sphere. -/
theorem continuous_sphereBarycentric (n : ℕ) : Continuous (sphereBarycentric n) := by
  have h : Continuous fun y : (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization =>
      (y : Fin (n + 2) → ℝ) := continuous_subtype_val
  exact h.comp (sphereTriangulation n).toHomeomorph.symm.continuous

/-- The coefficients, in the quaternion frame, of the singular vector field of the 3-sphere
triangulated by the boundary of the 4-simplex: at the point `x` with barycentric coordinates `y`,
the scalar products with `x i`, `x j`, `x k` of the point `simplexPoint 3 b`,
`b i = y i * (∑ j, y j ^ 2 - y i)`, divided by the norm of `simplexPoint 3 y`. -/
noncomputable def sphereSingularCoeff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i =>
    ‖simplexPoint 3 (sphereBarycentric 3 x)‖⁻¹ *
      inner ℝ (simplexPoint 3 fun k => sphereBarycentric 3 x k *
          (∑ j, sphereBarycentric 3 x j ^ 2 - sphereBarycentric 3 x k))
        (quatMul (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single i 1))

/-- The coefficients of the singular field at the image of the point with barycentric
coordinates `y`. -/
theorem sphereSingularCoeff_apply
    (y : (AbstractSimplicialComplex.simplexBoundaryB 3).stdRealization) (i : Fin 3) :
    sphereSingularCoeff ((sphereTriangulation 3).toHomeomorph y) i =
      ‖simplexPoint 3 (y : Fin 5 → ℝ)‖⁻¹ *
        inner ℝ (simplexPoint 3 fun k => (y : Fin 5 → ℝ) k *
          (∑ j, (y : Fin 5 → ℝ) j ^ 2 - (y : Fin 5 → ℝ) k))
        (quatMul ((sphereTriangulation 3).toHomeomorph y : EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace.single i 1)) := by
  show ‖simplexPoint 3 (sphereBarycentric 3 ((sphereTriangulation 3).toHomeomorph y))‖⁻¹ * _ = _
  rw [sphereBarycentric_toHomeomorph]

/-- The coefficients of the singular field of the triangulated 3-sphere are continuous. -/
theorem continuous_sphereSingularCoeff : Continuous sphereSingularCoeff := by
  have hy := continuous_sphereBarycentric 3
  have hb : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (fun k => sphereBarycentric 3 x k *
        (∑ j, sphereBarycentric 3 x j ^ 2 - sphereBarycentric 3 x k) : Fin 5 → ℝ) := by
    refine continuous_pi fun k => ?_
    have h1 : ∀ j : Fin 5, Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        sphereBarycentric 3 x j := fun j => (continuous_apply j).comp hy
    exact (h1 k).mul ((continuous_finsetSum _ fun j _ => (h1 j).pow 2).sub (h1 k))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Continuous.mul ?_ ?_
  · exact ((simplexPoint 3).continuous.comp hy).norm.inv₀ fun x =>
      norm_ne_zero_iff.2 (simplexPoint_ne_zero (sphereBarycentric_mem 3 x))
  · exact ((simplexPoint 3).continuous.comp hb).inner
      (continuous_quatMul.comp (continuous_subtype_val.prodMk continuous_const))

/-- **The singular field of the triangulated 3-sphere.**  Let `g` agree with the triangulation of
the 3-sphere on the closed face spanned by a simplex `s`, and let `L` be a derivative of `g`
within this face at a point `y`.  The vector with the coefficients `sphereSingularCoeff` in the
quaternion frame at the image of `y` is the image under `L` of the vector with components
`y i * (∑ j, y j ^ 2 - y i)`. -/
theorem quatFrame_sphereSingularCoeff {s : Finset (Fin 5)}
    (hs : s ∈ (AbstractSimplicialComplex.simplexBoundaryB 3).faces)
    {g : (Fin 5 → ℝ) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : ∀ y : (AbstractSimplicialComplex.simplexBoundaryB 3).stdRealization,
      (y : Fin 5 → ℝ) ∈ closedFace s → g y = (sphereTriangulation 3).toHomeomorph y)
    (y : (AbstractSimplicialComplex.simplexBoundaryB 3).stdRealization)
    (hy : (y : Fin 5 → ℝ) ∈ closedFace s)
    {L : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (y : Fin 5 → ℝ) →L[ℝ] TangentSpace (𝓡 3) (g y)}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin 5 → ℝ) (𝓡 3) g (closedFace s) y L) :
    quatFrame (g y) (sphereSingularCoeff (g y)) =
      L (fun i => (y : Fin 5 → ℝ) i * (∑ j, (y : Fin 5 → ℝ) j ^ 2 - (y : Fin 5 → ℝ) i)) := by
  set b : Fin 5 → ℝ :=
    fun i => (y : Fin 5 → ℝ) i * (∑ j, (y : Fin 5 → ℝ) j ^ 2 - (y : Fin 5 → ℝ) i) with hb
  have hb0 : ∀ i, i ∉ s → b i = 0 := fun i hi => by
    show (y : Fin 5 → ℝ) i * _ = 0
    rw [hy.2 i hi, zero_mul]
  have hbsum : ∑ i, b i = 0 := sum_mul_sum_sq_sub _ hy.1.2
  obtain ⟨ν, hν⟩ := exists_simplexPoint_eq_smul_add hs hg hy hL hb0 hbsum
  have hy0 : simplexPoint 3 (y : Fin 5 → ℝ) ≠ 0 := simplexPoint_ne_zero y.2
  have hnorm : ‖simplexPoint 3 (y : Fin 5 → ℝ)‖ ≠ 0 := norm_ne_zero_iff.2 hy0
  have hgy : g y = (sphereTriangulation 3).toHomeomorph y := hg y hy
  have hin : ∀ a : EuclideanSpace ℝ (Fin 3), inner ℝ (simplexPoint 3 (y : Fin 5 → ℝ))
      (quatMul (g y : EuclideanSpace ℝ (Fin 4)) a) = 0 := fun a => by
    have h2 : (g y : EuclideanSpace ℝ (Fin 4)) =
        ‖simplexPoint 3 (y : Fin 5 → ℝ)‖⁻¹ • simplexPoint 3 (y : Fin 5 → ℝ) := by
      rw [hgy]
      exact coe_sphereTriangulation_toHomeomorph y
    have h3 := inner_quatMul_self (g y : EuclideanSpace ℝ (Fin 4)) a
    nth_rewrite 1 [h2] at h3
    rw [inner_smul_left] at h3
    exact (mul_eq_zero.1 h3).resolve_left (by simpa using hnorm)
  rw [← LinearEquiv.eq_symm_apply]
  ext i
  rw [quatFrame_symm_apply, hgy, sphereSingularCoeff_apply, ← hgy, ← hb, hν, inner_add_left,
    inner_smul_left, inner_smul_left, hin, mul_zero, zero_add]
  simp only [conj_trivial]
  rw [← mul_assoc, inv_mul_cancel₀ hnorm, one_mul]

/-- The coefficients of the singular field of the triangulated 3-sphere vanish, at the image of
the point with barycentric coordinates `y`, exactly when the vector with components
`y i * (∑ j, y j ^ 2 - y i)` does. -/
theorem sphereSingularCoeff_eq_zero_iff
    (y : (AbstractSimplicialComplex.simplexBoundaryB 3).stdRealization) :
    sphereSingularCoeff ((sphereTriangulation 3).toHomeomorph y) = 0 ↔
      (fun i => (y : Fin 5 → ℝ) i * (∑ j, (y : Fin 5 → ℝ) j ^ 2 - (y : Fin 5 → ℝ) i)) = 0 := by
  constructor
  · intro h
    obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 y.2
    have hg : ∀ w : (AbstractSimplicialComplex.simplexBoundaryB 3).stdRealization,
        (w : Fin 5 → ℝ) ∈ closedFace s →
          sphereTriangulationMap 3 w = (sphereTriangulation 3).toHomeomorph w := fun w _ =>
      sphereTriangulationMap_eq w
    have hsm : ContMDiffOn 𝓘(ℝ, Fin 5 → ℝ) (𝓡 3) ∞ (sphereTriangulationMap 3) (closedFace s) :=
      contMDiffOn_sphereTriangulationMap.mono fun w hw =>
        simplexPoint_ne_zero (closedFace_subset_simplexBoundary hs hw)
    have hL := ((hsm.mdifferentiableOn (by simp)) y hy).hasMFDerivWithinAt
    have h1 := quatFrame_sphereSingularCoeff hs hg y hy hL
    rw [hg y hy, h, map_zero] at h1
    exact eq_zero_of_hasMFDerivWithinAt_sphereTriangulation hs hg hy hL
      (fun i hi => by
        show (y : Fin 5 → ℝ) i * _ = 0
        rw [hy.2 i hi, zero_mul])
      (sum_mul_sum_sq_sub _ hy.1.2) h1.symm
  · intro h
    ext i
    rw [sphereSingularCoeff_apply, h, map_zero, inner_zero_left, mul_zero]
    rfl

/-- The singular field of the triangulated 3-sphere does not vanish everywhere: it does not
vanish at the point of an edge with barycentric coordinates `3 / 4` and `1 / 4`. -/
theorem exists_sphereSingularCoeff_ne_zero :
    ∃ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphereSingularCoeff p ≠ 0 := by
  have hmem : (![3 / 4, 1 / 4, 0, 0, 0] : Fin 5 → ℝ) ∈
      (AbstractSimplicialComplex.simplexBoundaryB 3).stdRealization := by
    refine mem_realization_simplexBoundary_iff.2 ⟨⟨fun i => ?_, ?_⟩, 2, rfl⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_five]
      norm_num
  refine ⟨(sphereTriangulation 3).toHomeomorph ⟨_, hmem⟩, fun h => ?_⟩
  have h1 := congrFun ((sphereSingularCoeff_eq_zero_iff ⟨_, hmem⟩).1 h) 0
  simp [Fin.sum_univ_five] at h1
  norm_num at h1

end Manifold
