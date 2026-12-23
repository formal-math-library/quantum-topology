/-
Labels with decorated duals have the transverse spheres around them.
-/
import Canon.DefectTQFT.Orbifold.Theory
import Canon.Lemmas.DefectTQFT.Orbifold.Compatibility
import Canon.Lemmas.DefectTQFT.Orbifold.SphereDual

/-!
# Labels that decorate all triangulations

Labels that decorate all triangulations decorate the triangulated spheres, among them the boundary
of the simplex with either sign. So the defect data put around each of the labels the sphere
transverse to its stratum.

## Main results

* `DefectTQFT.OrbifoldLabels.Decoration.hasLowerSpheres`: the transverse spheres.
-/

namespace DefectTQFT.OrbifoldLabels

universe u

variable {m : ℕ} {D : DefectData.{u} (m + 1)} {A : OrbifoldLabels D}

/-- **Labels that decorate all triangulations are compatible**: the defect data put around each of
them the sphere transverse to its stratum in a dual. -/
theorem Decoration.hasLowerSpheres (Δ : A.Decoration) : A.HasLowerSpheres := by
  refine A.hasLowerSpheres_iff.2 fun ε v hv => ?_
  obtain ⟨W, t, ht⟩ := A.exists_dualBordismComplex_eq_sphereComplex ε
  have hempty : ∀ w, w ∉ (Δ.obj (EmptyModel.triangulation
      (BordismB.ClosedOrientedManifold.empty m))).complex.vertices := fun w hw => by
    rw [Δ.obj_complex] at hw
    exact (mem_faces_of_mem_vertices_dualComplex hw).1.elim
  rw [← ht, ← Δ.bordism_complex t] at hv ⊢
  exact (Δ.bordism t).isModelled v hv (fun ⟨w, hw, _⟩ => hempty w hw) fun ⟨w, hw, _⟩ => hempty w hw

end DefectTQFT.OrbifoldLabels
