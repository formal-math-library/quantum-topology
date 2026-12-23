import Canon.CobordismProgram.CobordismCategory
import Canon.CobordismProgram.TangentialStructure

/-!
# The nerve of the cobordism category of a tangential structure

A tangential structure of rank `d` is a map `θ : X → BO(d)`, and a `θ`-structure on a vector
bundle is a map of bundles into `θ^*γ_d`. The nerve of the cobordism category of `θ`-manifolds is
formed from smooth families of cobordisms with such structures.

## Main definitions

* `ComparisonTheorems.CobordismCategory.thetaNerve θ`: the nerve, as a simplicial space.
-/

open CobordismProgram

namespace ComparisonTheorems.CobordismCategory

/-- The **nerve of the cobordism category `Cob_θ(d)`** of `θ`-manifolds, for a tangential structure
`θ : X → BO(d)`, as a simplicial space: the nerve of the cobordism category in dimension `d` of the
bundle `θ^*γ_d`, whose fibre at `x` is the plane `θ x` and whose total space is a subspace of
`X × ℝ^∞`. An `l`-simplex of the space of strings of `k` morphisms is a chain of `k` composable
smooth families of cobordisms over the extended simplex of dimension `l`, with a bundle map from the
vertical tangent bundle to `θ^*γ_d`.

See more: gmtw-homotopy-type-cobordism p.11
See more: gmtw-homotopy-type-cobordism p.22
Convention: spaces are simplicial sets, topologised by smooth families over extended simplices; θ is any continuous map, a θ-structure a bundle map into θ^*γ_d (for a fibration, up to homotopy a lift through θ). -/
noncomputable def thetaNerve {d : ℕ} {X : Type} [TopologicalSpace X]
    (θ : C(X, TopCat.infiniteGrassmannian d)) : HigherCat.NUpleSimplicialSpace.{0} 1 :=
  cobordismNerve (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d

end ComparisonTheorems.CobordismCategory
