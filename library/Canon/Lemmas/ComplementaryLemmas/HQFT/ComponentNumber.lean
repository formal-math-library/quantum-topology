/-
The number of components of an X-manifold.
-/
import Canon.AlgebraicTopology.HQFT.Basic

/-!
# The number of components of an X-manifold

Every component of an X-manifold has one base point, so the number of components is the number of
base points.

## Main definitions

* `ComplementaryLemmas.componentNumber M`: the number of components, as an integer.

## Main statements

* `ComplementaryLemmas.componentNumber_congr`, `ComplementaryLemmas.componentNumber_disjointUnion`: it is the same
  for X-homeomorphic X-manifolds, and it is additive under disjoint union.
-/

open HQFT Set

universe u v

namespace ComplementaryLemmas

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ} {M N L : XManifold.{u} X x n}

/-- A closed manifold has finitely many base points. -/
theorem finite_basepoints (M : XManifold.{u} X x n) : M.basepoints.Finite := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) M.M
  have h : Function.Injective fun p : M.basepoints => (p : ConnectedComponents M.M) := fun p q h =>
    Subtype.ext ((M.existsUnique_basepoint p).unique ⟨p.2, mem_connectedComponent⟩
      ⟨q.2, ConnectedComponents.coe_eq_coe'.1 h.symm⟩)
  have : Finite (ConnectedComponents M.M) := inferInstance
  exact Finite.of_injective _ h

/-- The number of components of an X-manifold. -/
noncomputable def componentNumber (M : XManifold.{u} X x n) : ℤ := M.basepoints.ncard

/-- X-homeomorphic X-manifolds have the same number of components. -/
theorem componentNumber_congr (f : M.XHomeomorph N) : componentNumber M = componentNumber N := by
  have h : Function.Injective f.toDiffeomorph := f.toDiffeomorph.injective
  rw [componentNumber, componentNumber, ← f.image_basepoints, ncard_image_of_injective _ h]

/-- The number of components is additive under disjoint union. -/
theorem componentNumber_disjointUnion (D : M.DisjointUnion N L) :
    componentNumber L = componentNumber M + componentNumber N := by
  rw [componentNumber, D.basepoints, ncard_union_eq
    (D.isCompl_range.disjoint.mono (image_subset_range _ _) (image_subset_range _ _))
    ((finite_basepoints M).image _) ((finite_basepoints N).image _),
    ncard_image_of_injective _ D.injective_i, ncard_image_of_injective _ D.injective_j,
    Nat.cast_add, componentNumber, componentNumber]

end ComplementaryLemmas
