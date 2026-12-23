import Canon.Lemmas.ComplementaryLemmas.CylinderFaces
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# The sphere with charts in the quadrant, and a reflection

## Main definitions and results

* `ComplementaryLemmas.QuadrantSphere.diffeomorph`: the sphere is the sphere with charts in the quadrant.
* `ComplementaryLemmas.exists_reverses_sphere`: some diffeomorphism of the sphere reverses its orientation.
* `ComplementaryLemmas.QuadrantSphere.exists_preserves`: for any orientation of the sphere with charts in
  the quadrant there is a diffeomorphism from the sphere that preserves orientation.
-/

open Function Manifold Module Set Metric
open scoped ContDiff Manifold

noncomputable section

namespace ComplementaryLemmas

/-- The sphere is diffeomorphic to the sphere with charts in the quadrant. -/
def QuadrantSphere.diffeomorph (k : ℕ) [NeZero k] :
    sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1
      ≃ₘ^∞⟮𝓡 k, modelWithCornersEuclideanQuadrant k⟯ QuadrantSphere k :=
  (OverHalfSpace.diffeomorph k _ ∞).trans (OverQuadrant.diffeomorph k _ ∞)

/-- A reflection is a diffeomorphism of the sphere that reverses the orientation. -/
theorem exists_reverses_sphere (n : ℕ) :
    ∃ φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
      ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (sphereOrientation n).Reverses (sphereOrientation n) φ := by
  let L := Submodule.span ℝ {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))}
  have hdet : LinearMap.det (Lᗮ.reflection.toLinearEquiv :
      EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) < 0 := by
    have h := Lᗮ.det_reflection
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp), pow_one] at h
    exact h.trans_lt (by norm_num)
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  exact ⟨⟨sphereEquiv Lᗮ.reflection, (contMDiff_sphereEquiv (n := n) _).of_le le_top,
    (contMDiff_sphereEquiv (n := n) (LinearIsometryEquiv.symm _)).of_le le_top⟩,
    (reverses_sphereEquiv_iff n _).2 hdet⟩

/-- For both orientations of the sphere with charts in the quadrant, the sphere with its standard
orientation has a diffeomorphism to it that preserves orientation. -/
theorem QuadrantSphere.exists_preserves (k : ℕ) [NeZero k]
    (o : Manifold.Orientation (modelWithCornersEuclideanQuadrant k) (QuadrantSphere k)) :
    ∃ φ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1
      ≃ₘ^∞⟮𝓡 k, modelWithCornersEuclideanQuadrant k⟯ QuadrantSphere k,
        (sphereOrientation k).Preserves o φ := by
  let φ := QuadrantSphere.diffeomorph k
  have hφ : (transportOrientation φ.symm o).Preserves o φ :=
    (preserves_transportOrientation φ.symm o).diffeomorph_symm
  obtain h | h := eq_sphereOrientation_or_eq_neg k NeZero.one_le (transportOrientation φ.symm o)
  · exact ⟨φ, h ▸ hφ⟩
  · obtain ⟨r, hr⟩ := exists_reverses_sphere k
    exact ⟨r.trans φ, Orientation.Preserves.diffeomorph_trans hr (h ▸ hφ)⟩

end ComplementaryLemmas
