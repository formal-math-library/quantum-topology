/-
The spheres as closed oriented manifolds; on the 2-sphere every subspace of the first cohomology
is Lagrangian.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.Manifold.SphereTriangulation

/-!
# The sphere as a closed oriented surface

The unit sphere `Sⁿ` with its standard orientation is a closed oriented manifold, and it has a
fundamental cycle, the boundary of a simplex projected radially.  The first real cohomology of
the sphere `S²` vanishes, so its intersection form is zero and every subspace of the first
cohomology, that is the zero subspace, is Lagrangian.

## Main definitions

* `BordismB.ClosedOrientedManifold.sphere n`: the sphere `Sⁿ` as a closed oriented manifold.

## Main results

* `BordismB.ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_of_subsingleton`: on a
  closed oriented surface with a fundamental cycle whose first real cohomology vanishes, every
  subspace is Lagrangian for an intersection form.
* `BordismB.ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sphere`: the case of the
  sphere `S²`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace BordismB

namespace ClosedOrientedManifold

/-- The unit sphere `Sⁿ` of `ℝⁿ⁺¹` with its standard orientation, as a closed oriented
manifold. -/
def sphere (n : ℕ) : ClosedOrientedManifold n where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  orientation := Manifold.sphereOrientation n

/-- The sphere has a point. -/
instance nonempty_sphere_carrier (n : ℕ) : Nonempty (sphere n).carrier :=
  ⟨(⟨EuclideanSpace.single 0 1, by simp⟩ :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)⟩

/-- On a closed oriented surface with a fundamental cycle whose first real cohomology vanishes,
the zero form is an intersection form and every subspace of the first cohomology is Lagrangian
for it. -/
theorem exists_isIntersectionForm_isLagrangian_of_subsingleton (S : ClosedOrientedManifold 2)
    [Subsingleton (singularCohomologyB ℝ S.carrier ℝ 1)] {z : singularChain S.carrier (1 + 1)}
    (hz : Manifold.IsFundamentalCycle S.orientation z)
    (L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) :
    ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1),
      S.IsCupPairing (p := 1) (q := 1) ℝ β ∧ β.IsLagrangianB L := by
  refine ⟨0, ⟨z, hz, fun φ ψ => ?_⟩,
    LinearMap.BilinForm.isLagrangian_of_forall_mem_iff fun a => ?_⟩
  · have hφ : (φ : singularCochain S.carrier ℝ 1) ∈ singularCoboundariesB ℝ S.carrier ℝ 1 := by
      have h0 : (Submodule.Quotient.mk φ : singularCohomologyB ℝ S.carrier ℝ 1) = 0 :=
        Subsingleton.elim (α := singularCohomologyB ℝ S.carrier ℝ 1) _ _
      exact (Submodule.Quotient.mk_eq_zero ((singularCoboundariesB ℝ S.carrier ℝ 1).submoduleOf
        (singularCocyclesB ℝ S.carrier ℝ 1))).1 h0
    obtain ⟨χ, hχ⟩ := mem_singularCoboundaries_succ.mp
      (cochainCup_mem_singularCoboundaries_left (LinearMap.mul ℝ ℝ) hφ ψ.2)
    rw [← hχ, linearCombination_singularCoboundary_eq, hz.boundary_eq_zero, map_zero]
    rfl
  · rw [Subsingleton.elim a 0]
    simp

/-- On the sphere `S²` every subspace of the first real cohomology, which vanishes, is Lagrangian
for an intersection form of the sphere. -/
theorem exists_isIntersectionForm_isLagrangian_sphere
    (L : Submodule ℝ (singularCohomologyB ℝ (sphere 2).carrier ℝ 1)) :
    ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ (sphere 2).carrier ℝ 1),
      (sphere 2).IsCupPairing (p := 1) (q := 1) ℝ β ∧ β.IsLagrangianB L := by
  have : Subsingleton (singularCohomologyB ℝ (sphere 2).carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  exact (sphere 2).exists_isIntersectionForm_isLagrangian_of_subsingleton
    (Manifold.isFundamentalCycle_sphereTriangulation 2) L

end ClosedOrientedManifold

end BordismB
