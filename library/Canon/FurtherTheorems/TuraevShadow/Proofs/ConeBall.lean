/-
The cone over a polyhedral three-sphere.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.TetrahedronSide
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.LocallyCube
import Canon.Lemmas.Topology.RegularCells.SphereChains
import Canon.FurtherTheorems.TuraevShadow.Proofs.HandleRegions

/-!
# Cones over polyhedral three-spheres

The cone over a polyhedron that is homeomorphic to the 3-sphere is a piecewise-linear 4-ball with
the polyhedron as boundary.

Route: a polyhedral 3-sphere is the boundary of the standard cube (Moise), and the map extends along
the segments of the cones.

## Main results

* `FurtherTheorems.ShadowExistence.exists_coneChart`
* `FurtherTheorems.ShadowExistence.isLocallyCube_coneOver`
-/

open Set Metric PLBlob PLTopology Geometry.SimplicialComplex HandleCalculus Canon Canon.Ends

namespace FurtherTheorems.ShadowExistence

/-- The unit ball of the maximum norm is the centred cube. -/
theorem closedBall_eq_Icc (n : ℕ) : closedBall (0 : Fin n → ℝ) 1 = Icc (-1) 1 := by
  ext y
  simp [pi_norm_le_iff_of_nonneg zero_le_one, abs_le, Pi.le_def, forall_and]

/-- The surface of the centred cube is the unit sphere of the maximum norm. -/
theorem plSphere_eq (n : ℕ) : plSphere n = sphere (0 : Fin (n + 1) → ℝ) 1 := by
  ext y
  rw [mem_sphere_zero_iff_norm, eq_iff_le_not_lt, pi_norm_le_iff_of_nonneg zero_le_one,
    pi_norm_lt_iff one_pos, not_forall]
  exact and_congr_right fun h => exists_congr fun i => (not_lt.trans (h i).ge_iff_eq).symm

/-- The boundary points of the centred cube are those of norm `1`. -/
theorem mem_boundarySet_cube_iff_norm {n : ℕ} {y : Fin (n + 1) → ℝ} :
    y ∈ boundarySet (n + 1) (Icc (-1 : Fin (n + 1) → ℝ) 1) ↔ ‖y‖ = 1 := by
  rw [← mem_sphere_zero_iff_norm, ← plSphere_eq, mem_boundarySet_cube_iff]
  simp [plSphere, plBall, abs_le, Pi.le_def, forall_and]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E}
  {v : E}

omit [FiniteDimensional ℝ E] in
/-- The cone over a set contains the set. -/
theorem subset_coneOver (v : E) (S : Set E) : S ⊆ coneOver v S := fun x hx =>
  ⟨(x, 1), ⟨hx, by simp⟩, by simp⟩

/-- The cone over a compact polyhedron is one. -/
theorem isCompactPolyhedron_coneOver (hS : IsCompactPolyhedron S) (v : E) :
    IsCompactPolyhedron (coneOver v S) := by
  obtain ⟨K, hK, rfl⟩ := hS
  have := hK.to_subtype
  have h : coneOver v K.space = ⋃ s : K.faces, convexHull ℝ (insert v (s.1 : Set E)) := by
    ext x
    simp only [coneOver, mem_image, mem_prod, mem_space_iff, mem_iUnion, Prod.exists]
    constructor
    · rintro ⟨y, t, ⟨⟨s, hs, hy⟩, ht⟩, rfl⟩
      refine ⟨⟨s, hs⟩, ?_⟩
      rw [convexHull_insert (K.nonempty_of_mem_faces hs), convexJoin_singleton_left]
      exact mem_iUnion₂.2 ⟨y, hy, by rw [segment_eq_image']; exact ⟨t, ht, rfl⟩⟩
    · rintro ⟨⟨s, hs⟩, hx⟩
      rw [convexHull_insert (K.nonempty_of_mem_faces hs), convexJoin_singleton_left] at hx
      obtain ⟨y, hy, hx⟩ := mem_iUnion₂.1 hx
      rw [segment_eq_image'] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact ⟨y, t, ⟨⟨s, hs, hy⟩, ht⟩, rfl⟩
  exact h ▸ GluingSpines.isCompactPolyhedron_iUnion fun s =>
    GluingSpines.isCompactPolyhedron_convexHull (s.1.finite_toSet.insert v)

/-- The cone over a polyhedral 3-sphere is carried to the standard cube, the sphere to its
boundary. -/
theorem exists_coneChart (hS : IsCompactPolyhedron S)
    (e : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hv : IsRadialBase v S) :
    ∃ f : E → Fin 4 → ℝ, IsPiecewiseAffineBijOn f (coneOver v S) (Icc (-1) 1) ∧
      ∀ x ∈ coneOver v S, ‖f x‖ = 1 ↔ x ∈ S := by
  obtain ⟨K, hK, rfl⟩ := hS
  obtain ⟨K', hK', hB⟩ := exists_complex_plSphere 3
  obtain ⟨φ, hφ⟩ := exists_bijOn_of_homeomorph_sphere hK hK' e
    ((Homeomorph.setCongr (hB.trans (plSphere_eq 3))).trans
      (Topology.sphereHomeomorphOfContinuousLinearEquiv (EuclideanSpace.equiv (Fin 4) ℝ).symm))
  rw [hB, plSphere_eq, ← univ_inter (sphere (0 : Fin 4 → ℝ) 1)] at hφ
  have hne : (univ ∩ sphere (0 : Fin 4 → ℝ) 1).Nonempty := by
    rw [univ_inter]
    exact NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨f, hf, hval⟩ := exists_bijOn_coneOver hK hv
    (isRadialBase_of_subset_sphere inter_subset_right) hφ
  rw [coneOver_inter_sphere (R := univ) (fun _ _ _ _ => trivial) hne, univ_inter,
    closedBall_eq_Icc] at hf
  refine ⟨f, hf, ?_⟩
  have hφ1 : ∀ y ∈ K.space, ‖φ y‖ = 1 := fun y hy =>
    mem_sphere_zero_iff_norm.1 (hφ.bijOn.mapsTo hy).2
  rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
  have h1 : ‖f (v + t • (y - v))‖ = t := by
    rw [hval y hy t ht, sub_zero, zero_add, norm_smul, hφ1 y hy, mul_one,
      Real.norm_of_nonneg ht.1]
  refine h1.symm ▸ ⟨fun h => ?_, fun h => ?_⟩
  · obtain rfl : t = 1 := h
    simpa using hy
  · have h2 := hval _ h 1 (by simp)
    rw [one_smul, add_sub_cancel] at h2
    rw [← h1, h2, one_smul, sub_zero, zero_add, hφ1 _ h]

/-- The cone over a polyhedral 3-sphere is a manifold with the sphere as boundary. -/
theorem isLocallyCube_coneOver (hS : IsCompactPolyhedron S)
    (e : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hv : IsRadialBase v S) :
    IsCompactPolyhedron (coneOver v S) ∧
      (∀ x ∈ coneOver v S, IsLocallyCube 4 (coneOver v S) x) ∧
        boundarySet 4 (coneOver v S) = S := by
  obtain ⟨f, hf, hfS⟩ := exists_coneChart hS e hv
  have hp := isCompactPolyhedron_coneOver hS v
  refine ⟨hp, fun x hx => isLocallyCube_of_sameGerm (sameGerm_of_bijOn hp hf hx)
    (isLocallyCube_Icc _), ?_⟩
  ext x
  by_cases hx : x ∈ coneOver v S
  · rw [mem_boundarySet_iff_of_sameGerm (sameGerm_of_bijOn hp hf hx),
      mem_boundarySet_cube_iff_norm, hfS x hx]
  · exact iff_of_false (fun h => hx (boundarySet_subset _ h)) fun h => hx (subset_coneOver v S h)

end FurtherTheorems.ShadowExistence
