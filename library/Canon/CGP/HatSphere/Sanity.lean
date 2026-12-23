/-
Tests for the decorated spheres `Ŝ_k` with their flips.
-/
import Canon.CGP.HatSphere
import Canon.CGP.Sphere.Sanity
import Canon.CGP.TypicalSphere
import Canon.Lemmas.CGP.SphereFlip
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# Tests for `CGP.DecoratedSurface.IsHatSphere`

* Examples: the sphere `Ŝ_k` with the reflection `(x, y, z) ↦ (-x, y, z)`, for every `k`; the
  sphere `Ŝ_0` with the antipodal map.
* Non-examples on `Ŝ_k`: the antipodal map for `k ≠ 0`, which moves the point coloured by
  `σ^k`; the identity; the half-turn `(x, y, z) ↦ (-x, -y, z)`, which exchanges and fixes the
  right points and preserves the orientation; the reflection `(x, y, z) ↦ (x, -y, z)`, which
  reverses the orientation and fixes the three points.  Non-examples of surfaces: the sphere
  `Ŝ_l` with `l ≠ k`; the empty surface.
* Properties: the surface is `CGP.sphere r k`, for one `k` only: the sphere with the zero
  Lagrangian subspace and marked points coloured by `V_0`, `σ^k` (for `k ≠ 0`) and `V_0` with
  the signs `+`, `+`, `-`; a flip carries `(-1, 0, 0)` to `(1, 0, 0)` and back and, for `k ≠ 0`,
  fixes `(0, 0, 1)`; it permutes the marked positions and its square fixes them; its inverse is
  a flip; for `k = 0` the sphere is a sphere `S_0` (`CGP.DecoratedSurface.IsTypicalSphere`).
-/

namespace CGP.HatSphereSanity

open scoped Manifold ContDiff
open BordismB QuantumGroup.UnrolledSl2 CGP.DecoratedSurface

/-! ### Examples -/

/-- Example. The sphere `Ŝ_k` with the reflection `(x, y, z) ↦ (-x, y, z)` in the plane
`x = 0`: the reflection reverses the orientation, exchanges the marked points `(-1, 0, 0)` and
`(1, 0, 0)` coloured by `V_0` and fixes the marked point `(0, 0, 1)` coloured by `σ^k`. -/
theorem isHatSphere_reflection (r : ℕ) [NeZero r] (k : ℤ) :
    IsHatSphere k (sphere r k) (sphereIsometry (axisReflection 0)) :=
  ⟨rfl, (reverses_sphereIsometry_iff _).2 (by rw [det_axisReflection]; norm_num),
    fun _ hp hc => exists_mem_marks_sphere_of_swap sphereIsometry_axisReflection_zero_leftPole
      sphereIsometry_axisReflection_zero_rightPole hp hc,
    fun hk _ hp hc => apply_pt_of_mem_marks_sphere_of_fix hk
      sphereIsometry_axisReflection_zero_topPole hp hc⟩

/-- Example. The sphere `Ŝ_0`, which has no third marked point, with the antipodal map
`(x, y, z) ↦ (-x, -y, -z)`. -/
theorem isHatSphere_zero_antipodal (r : ℕ) [NeZero r] :
    IsHatSphere 0 (sphere r 0) (sphereIsometry (LinearIsometryEquiv.neg ℝ)) :=
  ⟨rfl, (reverses_sphereIsometry_iff _).2 (by rw [det_neg_euclidean_three]; norm_num),
    fun _ hp hc => exists_mem_marks_sphere_of_swap sphereIsometry_neg_leftPole
      sphereIsometry_neg_rightPole hp hc,
    fun hk => absurd rfl hk⟩

/-! ### Properties -/

section Properties

variable {r : ℕ} [NeZero r] {k : ℤ}

/-- Property, the link with `CGP.sphere`. The surface of the pair is the sphere `Ŝ_k`. -/
theorem eq_sphere {S : DecoratedSurface r}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier} (h : IsHatSphere k S f) :
    S = sphere r k :=
  h.1

/-- Property. The integer `k` is determined by the surface. -/
theorem eq_of_isHatSphere {l : ℤ} {S : DecoratedSurface r}
    {f g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier} (h : IsHatSphere k S f)
    (h' : IsHatSphere l S g) : k = l :=
  Sphere.Sanity.sphere_injective r (h.1.symm.trans h'.1)

/-- Property. For `k = 0` the surface is a sphere `S_0`: its two marked points are coloured by
`V_0`, with the signs `+` and `-`. -/
theorem isTypicalSphere_of_isHatSphere_zero {S : DecoratedSurface r}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier} (h : IsHatSphere 0 S f) :
    IsTypicalSphere 0 S := by
  obtain ⟨rfl, -⟩ := h
  exact ⟨rfl, sphereLeftMark r, sphereRightMark r, marks_sphere_zero, rfl, rfl, rfl, rfl⟩

/-- Property, the surface. The surface of the pair is the sphere `S²` with the zero Lagrangian
subspace. -/
theorem toExtendedSurface_of_isHatSphere {S : DecoratedSurface r}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier} (h : IsHatSphere k S f) :
    S.toExtendedSurface = extendedSphere := by
  obtain ⟨rfl, -⟩ := h
  rfl

/-- Property, the marked points. The marked points of the surface are a positive point
coloured by `V_0`, a negative point coloured by `V_0` and, exactly when `k ≠ 0`, a positive
point coloured by `σ^k`. -/
theorem exists_marks_of_isHatSphere {S : DecoratedSurface r}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier} (h : IsHatSphere k S f) :
    ∃ p₁ p₃ : MarkedPoint r S.surface,
      p₁.colour = typicalModule r 0 ∧ p₁.positive = true ∧
      p₃.colour = typicalModule r 0 ∧ p₃.positive = false ∧
      ((k = 0 ∧ S.marks = {p₁, p₃}) ∨
        (k ≠ 0 ∧ ∃ p₂ : MarkedPoint r S.surface,
          p₂.colour = sigmaModule r k ∧ p₂.positive = true ∧ S.marks = {p₁, p₂, p₃})) := by
  obtain ⟨rfl, -⟩ := h
  refine ⟨sphereLeftMark r, sphereRightMark r, rfl, rfl, rfl, rfl, ?_⟩
  by_cases hk : k = 0
  · subst hk
    exact Or.inl ⟨rfl, marks_sphere_zero⟩
  · refine Or.inr ⟨hk, sphereTopMark r k, rfl, rfl, ?_⟩
    ext p
    constructor
    · intro hp
      rcases eq_of_mem_marks_sphere hp with rfl | rfl | ⟨-, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | rfl)
      · exact sphereLeftMark_mem_marks_sphere k
      · exact sphereTopMark_mem_marks_sphere hk
      · exact sphereRightMark_mem_marks_sphere k

variable {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}

/-- Property. A flip of `Ŝ_k` carries the positive point `(-1, 0, 0)` coloured by `V_0` to the
negative point `(1, 0, 0)` coloured by `V_0`. -/
theorem apply_leftPole (h : IsHatSphere k (sphere r k) f) : f leftPole = rightPole := by
  obtain ⟨q, hq, hne, hc, hf⟩ :=
    h.2.2.1 (sphereLeftMark r) (sphereLeftMark_mem_marks_sphere k) rfl
  rcases eq_of_mem_marks_sphere hq with rfl | rfl | ⟨hk, rfl⟩
  · exact absurd rfl hne
  · exact hf
  · exact absurd hc.symm (typicalModule_zero_ne_sigmaModule hk)

/-- Property. A flip of `Ŝ_k` carries the negative point `(1, 0, 0)` coloured by `V_0` to the
positive point `(-1, 0, 0)` coloured by `V_0`. -/
theorem apply_rightPole (h : IsHatSphere k (sphere r k) f) : f rightPole = leftPole := by
  obtain ⟨q, hq, hne, hc, hf⟩ :=
    h.2.2.1 (sphereRightMark r) (sphereRightMark_mem_marks_sphere k) rfl
  rcases eq_of_mem_marks_sphere hq with rfl | rfl | ⟨hk, rfl⟩
  · exact hf
  · exact absurd rfl hne
  · exact absurd hc.symm (typicalModule_zero_ne_sigmaModule hk)

/-- Property. For `k ≠ 0` a flip of `Ŝ_k` fixes the point `(0, 0, 1)` coloured by `σ^k`. -/
theorem apply_topPole (h : IsHatSphere k (sphere r k) f) (hk : k ≠ 0) : f topPole = topPole :=
  h.2.2.2 hk (sphereTopMark r k) (sphereTopMark_mem_marks_sphere hk) rfl

/-- Property. The square of a flip of `Ŝ_k` fixes every marked point. -/
theorem apply_apply_pt (h : IsHatSphere k (sphere r k) f)
    {p : MarkedPoint r (ClosedOrientedManifold.sphere 2)} (hp : p ∈ (sphere r k).marks) :
    f (f p.pt) = p.pt := by
  rcases eq_of_mem_marks_sphere hp with rfl | rfl | ⟨hk, rfl⟩
  · exact (congrArg f (apply_leftPole h)).trans (apply_rightPole h)
  · exact (congrArg f (apply_rightPole h)).trans (apply_leftPole h)
  · exact (congrArg f (apply_topPole h hk)).trans (apply_topPole h hk)

/-- Property. A flip of `Ŝ_k` permutes the positions of the marked points. -/
theorem image_pt_marks (h : IsHatSphere k (sphere r k) f) :
    f '' (MarkedPoint.pt '' (sphere r k).marks) = MarkedPoint.pt '' (sphere r k).marks := by
  ext x
  constructor
  · rintro ⟨-, ⟨p, hp, rfl⟩, rfl⟩
    rcases eq_of_mem_marks_sphere hp with rfl | rfl | ⟨hk, rfl⟩
    · exact ⟨sphereRightMark r, sphereRightMark_mem_marks_sphere k, (apply_leftPole h).symm⟩
    · exact ⟨sphereLeftMark r, sphereLeftMark_mem_marks_sphere k, (apply_rightPole h).symm⟩
    · exact ⟨sphereTopMark r k, sphereTopMark_mem_marks_sphere hk, (apply_topPole h hk).symm⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨f p.pt, ?_, apply_apply_pt h hp⟩
    rcases eq_of_mem_marks_sphere hp with rfl | rfl | ⟨hk, rfl⟩
    · exact ⟨sphereRightMark r, sphereRightMark_mem_marks_sphere k, (apply_leftPole h).symm⟩
    · exact ⟨sphereLeftMark r, sphereLeftMark_mem_marks_sphere k, (apply_rightPole h).symm⟩
    · exact ⟨sphereTopMark r k, sphereTopMark_mem_marks_sphere hk, (apply_topPole h hk).symm⟩

/-- Property. The inverse of a flip of `Ŝ_k` is a flip of `Ŝ_k`. -/
theorem isHatSphere_symm (h : IsHatSphere k (sphere r k) f) :
    IsHatSphere k (sphere r k) f.symm := by
  have hL : f.symm leftPole = rightPole := by
    rw [← apply_rightPole h]
    exact f.symm_apply_apply _
  have hR : f.symm rightPole = leftPole := by
    rw [← apply_leftPole h]
    exact f.symm_apply_apply _
  refine ⟨rfl, ?_, fun _ hp hc => exists_mem_marks_sphere_of_swap hL hR hp hc,
    fun hk _ hp hc => apply_pt_of_mem_marks_sphere_of_fix hk ?_ hp hc⟩
  · exact Manifold.Orientation.neg_preserves_iff.1
      (Manifold.Orientation.Preserves.of_inverse h.2.1 f.apply_symm_apply
        (f.mdifferentiable (by simp)) (f.symm.mdifferentiable (by simp)))
  · have hT := apply_topPole h hk
    exact (congrArg f.symm hT).symm.trans (f.symm_apply_apply _)

end Properties

/-! ### Non-examples -/

/-- Non-example. For `k ≠ 0` the antipodal map is not a flip of `Ŝ_k`: it reverses the
orientation and exchanges the points coloured by `V_0`, and carries the point `(0, 0, 1)`
coloured by `σ^k` to `(0, 0, -1)`. -/
theorem not_isHatSphere_antipodal (r : ℕ) [NeZero r] {k : ℤ} (hk : k ≠ 0) :
    ¬ IsHatSphere k (sphere r k) (sphereIsometry (LinearIsometryEquiv.neg ℝ)) := fun h =>
  bottomPole_ne_topPole (sphereIsometry_neg_topPole.symm.trans (apply_topPole h hk))

/-- Non-example. The identity is not a flip of `Ŝ_k`. -/
theorem not_isHatSphere_refl (r : ℕ) [NeZero r] (k : ℤ) :
    ¬ IsHatSphere k (sphere r k)
      (Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞) := fun h =>
  rightPole_ne_leftPole (apply_leftPole h).symm

/-- Non-example. The half-turn `(x, y, z) ↦ (-x, -y, z)` around the third axis exchanges the
points `(-1, 0, 0)` and `(1, 0, 0)` and fixes `(0, 0, 1)`, and it is not a flip of `Ŝ_k`: it
preserves the orientation. -/
theorem not_isHatSphere_halfTurn (r : ℕ) [NeZero r] (k : ℤ) :
    ¬ IsHatSphere k (sphere r k)
      (sphereIsometry ((axisReflection 0).trans (axisReflection 1))) := by
  intro h
  have h1 := (reverses_sphereIsometry_iff _).1 h.2.1
  rw [det_axisReflection_trans] at h1
  norm_num at h1

/-- Non-example. The reflection `(x, y, z) ↦ (x, -y, z)` in the plane `y = 0` reverses the
orientation, and it is not a flip of `Ŝ_k`: it fixes the two points coloured by `V_0`. -/
theorem not_isHatSphere_reflection_one (r : ℕ) [NeZero r] (k : ℤ) :
    ¬ IsHatSphere k (sphere r k) (sphereIsometry (axisReflection 1)) := fun h =>
  rightPole_ne_leftPole
    ((apply_leftPole h).symm.trans sphereIsometry_axisReflection_one_leftPole)

/-- Non-example. For `l ≠ k` the sphere `Ŝ_l` is not the surface of a sphere `Ŝ_k` with a
flip. -/
theorem not_isHatSphere_of_ne (r : ℕ) [NeZero r] {k l : ℤ} (hkl : k ≠ l)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ IsHatSphere k (sphere r l) f := fun h =>
  hkl (Sphere.Sanity.sphere_injective r h.1).symm

/-- Non-example. The empty decorated surface, with the only map of the empty set, is not a
sphere `Ŝ_k` with a flip. -/
theorem not_isHatSphere_empty (r : ℕ) [NeZero r] (k : ℤ) :
    ¬ IsHatSphere k (DecoratedSurface.empty r)
      (Diffeomorph.refl (𝓡 2) (DecoratedSurface.empty r).surface.carrier ∞) := fun h =>
  (Sphere.Sanity.sphere_ne_empty r k).1 h.1.symm

end CGP.HatSphereSanity
