/-
Barycentric coordinates on a Euclidean tetrahedron.
-/
import Canon.TuraevViro.GluedTetrahedra
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Barycentric coordinates on a Euclidean tetrahedron

The vertices of a tetrahedron in `ℝ³` are an affine basis, and a point of the tetrahedron is given
by its barycentric coordinates.  A permutation of the vertices extends to an affine map.

## Main definitions

* `ComparisonTheorems.IdealTriangulation.baryPoint b`: the point with given barycentric coordinates.
* `ComparisonTheorems.IdealTriangulation.baryPerm b σ`: the affine map that permutes the vertices.
-/

open Set TuraevViro

namespace ComparisonTheorems.IdealTriangulation

/-- There is a tetrahedron in `ℝ³`. -/
theorem nonempty_affineBasis : Nonempty (AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))) :=
  AffineBasis.exists_affineBasis_of_finiteDimensional (by simp)

variable (b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)))

/-- The point with the given barycentric coordinates. -/
noncomputable def baryPoint : (Fin 4 → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Finset.univ.affineCombination ℝ b

variable {b}

/-- The point with given barycentric coordinates has these coordinates. -/
theorem coord_baryPoint {w : Fin 4 → ℝ} (hw : ∑ a, w a = 1) (a : Fin 4) :
    b.coord a (baryPoint b w) = w a :=
  b.coord_apply_combination_of_mem (Finset.mem_univ a) hw

/-- A point is determined by its barycentric coordinates. -/
theorem baryPoint_coord (x : EuclideanSpace ℝ (Fin 3)) : baryPoint b (fun a => b.coord a x) = x :=
  b.affineCombination_coord_eq_self x

/-- A point depends continuously on its barycentric coordinates. -/
theorem continuous_baryPoint : Continuous (baryPoint b) :=
  (baryPoint b).continuous_of_finiteDimensional

variable (b) in
/-- The affine map that sends each vertex `a` to the vertex `σ a`. -/
noncomputable def baryPerm (σ : Equiv.Perm (Fin 4)) :
    EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (baryPoint b).comp ((LinearMap.funLeft ℝ ℝ σ.symm).toAffineMap.comp b.coords)

/-- The affine map of a permutation of the vertices permutes the coordinates. -/
theorem coord_baryPerm (σ : Equiv.Perm (Fin 4)) (x : EuclideanSpace ℝ (Fin 3)) (a : Fin 4) :
    b.coord a (baryPerm b σ x) = b.coord (σ.symm a) x :=
  coord_baryPoint ((Equiv.sum_comp σ.symm fun a => b.coord a x).trans
    (b.sum_coord_apply_eq_one x)) a

/-- The affine map of the inverse permutation is the inverse map. -/
theorem baryPerm_symm_baryPerm (σ : Equiv.Perm (Fin 4)) (x : EuclideanSpace ℝ (Fin 3)) :
    baryPerm b σ.symm (baryPerm b σ x) = x :=
  b.ext_elem fun a => by rw [coord_baryPerm, coord_baryPerm, Equiv.symm_symm, σ.symm_apply_apply]

/-- The tetrahedron is the set of the points with nonnegative coordinates. -/
theorem mem_convexHull_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ convexHull ℝ (range b) ↔ ∀ a, 0 ≤ b.coord a x := by
  rw [b.convexHull_eq_nonneg_coord]
  rfl

/-- The coordinates of a point of the tetrahedron lie in the standard simplex. -/
theorem coord_mem_stdSimplex {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ convexHull ℝ (range b)) :
    (fun a => b.coord a x) ∈ stdSimplex ℝ (Fin 4) :=
  ⟨mem_convexHull_iff.1 hx, b.sum_coord_apply_eq_one x⟩

/-- A point with coordinates in the standard simplex lies in the tetrahedron. -/
theorem baryPoint_mem_convexHull {w : Fin 4 → ℝ} (hw : w ∈ stdSimplex ℝ (Fin 4)) :
    baryPoint b w ∈ convexHull ℝ (range b) :=
  mem_convexHull_iff.2 fun a => by
    rw [coord_baryPoint hw.2]
    exact hw.1 a

variable (b) in
/-- The tetrahedron truncated at all four vertices, in barycentric coordinates, is the part of a
Euclidean tetrahedron where no coordinate exceeds `2 / 3`. -/
noncomputable def truncatedHomeomorph {I : Fin 4 → Prop} (hI : ∀ a, I a) :
    truncatedTetrahedron I ≃ₜ
      {x : EuclideanSpace ℝ (Fin 3) | x ∈ convexHull ℝ (range b) ∧ ∀ a, b.coord a x ≤ 2 / 3} where
  toFun w := ⟨baryPoint b w, baryPoint_mem_convexHull w.2.1, fun a => by
    rw [coord_baryPoint w.2.1.2]
    exact w.2.2 a (hI a)⟩
  invFun x := ⟨fun a => b.coord a x, coord_mem_stdSimplex x.2.1, fun a _ => x.2.2 a⟩
  left_inv w := Subtype.ext (funext fun a => coord_baryPoint w.2.1.2 a)
  right_inv x := Subtype.ext (baryPoint_coord x.1)
  continuous_toFun := (continuous_baryPoint.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_pi fun a =>
    (b.coord a).continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _

end ComparisonTheorems.IdealTriangulation
