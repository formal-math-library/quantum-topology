import Canon.CobordismProgram.CobordismCategory
import Canon.CobordismProgram.TangentialStructure

/-!
# The classifying space of the cobordism category of a tangential structure

A tangential structure of rank `d` is a map `θ : X → BO(d)`, and a `θ`-structure on a vector
bundle is a map of bundles into `θ^*γ_d`. The cobordism category `Cob_θ(d)` is the one of this
bundle.

## Main definitions

* `CobordismProgram.thetaClassifyingSpace θ`: the classifying space `B Cob_θ(d)`.
-/

namespace CobordismProgram

/-- The **classifying space `B Cob_θ(d)`** of the cobordism category of `θ`-manifolds, for a
tangential structure `θ : X → BO(d)`: the classifying space of the cobordism category in
dimension `d` of the bundle `θ^*γ_d`, whose fibre at `x` is the plane `θ x` and whose total space
is a subspace of `X × ℝ^∞`. A `θ`-structure on a `d`-manifold is a bundle map from its tangent
bundle to `θ^*γ_d`, on a `(d-1)`-manifold one from the sum of a line and its tangent bundle.

The source takes a Serre fibration `θ`, and replaces other maps by one. Here the bundle maps into
`θ^*γ_d` are for every `θ` the lifts of the Gauss map through a Serre fibration that replaces it
(`StrictLifts.existsUnique_frameObject`, `Topological.isSerreFibration_frames`). So if `θ` is
constant, the manifolds are framed, and their tangent spaces may be any planes.

See more: schommer-pries-invertible-tft p.12
See more: gmtw-homotopy-type-cobordism p.22
Convention: θ is any continuous map, a θ-structure a bundle map into θ^*γ_d (for a fibration, up to homotopy a lift through θ), ℝ^∞ with coordinatewise topology, giving the same continuous structures as the colimit's; spaces are simplicial sets, topologised by smooth families over extended simplices. -/
noncomputable def thetaClassifyingSpace {d : ℕ} {X : Type} [TopologicalSpace X]
    (θ : C(X, TopCat.infiniteGrassmannian d)) : SSet.{0} :=
  cobordismClassifyingSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d

end CobordismProgram
