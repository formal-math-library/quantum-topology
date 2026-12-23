import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Boundary collars and embedded manifolds equipped with them

In Lurie's account, a boundary condition is described through manifolds having two strata: the
boundary, and a bulk that carries no further structure.  The objects that arise are smooth manifolds
with boundary, each with a chosen collar.  Here we define smooth collars, together with a variant of
these objects that sits inside a vector space, from which spaces of bordisms can be built.

## Main definitions

* `Manifold.BoundaryCollar I X`: smooth collars of the boundary of `X`.
* `Manifold.DomainWall Y`: decompositions of `Y` into two sides along a bicollared wall.
* `Bordism.CollaredBoundaryPoint d E U`: `d`-manifolds with collared boundary inside `U × ℝᵈ`.
-/

open Manifold Set Topology
open scoped ContDiff

universe u

namespace Manifold

variable {B K : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace K]
  (I : ModelWithCorners ℝ B K)
  (X : Type*) [TopologicalSpace X] [ChartedSpace K X] in
/-- A **smooth collar** of the boundary of `X`, a smooth manifold with boundary modelled on `I`.
This is a map `∂X × [0, 1) → X` which at time `0` is the inclusion of `∂X`, and which is a
diffeomorphism onto an open subset of `X`.  Since the source is a subset of `X × ℝ` and the image a
subset of `X`, smoothness means that the collar and its inverse extend to functions on the ambient
manifold that are smooth on the given subset.

Convention: with `I = 𝓡∂ n` this is the usual notion; for a model with corners the boundary includes the corners, and smoothness is again that of maps on subsets.
See more: lurie-classification-tft-cobordism-hypothesis p.103
See more: lurie-classification-tft-cobordism-hypothesis p.103 -/
structure BoundaryCollar [IsManifold I ∞ X] where
  /-- The underlying map, which moves a boundary point into `X` for a given time. -/
  toFun (p : I.boundary X × Ico (0 : ℝ) 1) : X
  apply_zero (b : I.boundary X) : toFun (b, ⟨0, left_mem_Ico.2 zero_lt_one⟩) = b
  exists_smooth_toFun :
    ∃ Φ : X × ℝ → X, ContMDiffOn (I.prod 𝓘(ℝ)) I ∞ Φ (I.boundary X ×ˢ Ico 0 1) ∧
      ∀ p, Φ ((p.1 : X), (p.2 : ℝ)) = toFun p
  exists_smooth_inverse :
    IsOpen (range toFun) ∧
      ∃ Ψ : X → X × ℝ, ContMDiffOn I (I.prod 𝓘(ℝ)) ∞ Ψ (range toFun) ∧
        ∀ p, Ψ (toFun p) = ((p.1 : X), (p.2 : ℝ))

variable (Y : Type*) [TopologicalSpace Y] in
/-- A way to cut `Y` into a negative and a positive side along a wall with a bicollar.  Both sides
are closed and together they fill `Y`; the wall is their intersection, and is the frontier of each.
The bicollar embeds the product of the wall with `(-1, 1)` as an open subset.  At height `0` it is
the inclusion, while heights `≤ 0` land in the negative side and heights `≥ 0` in the positive
one. -/
structure DomainWall where
  /-- The negative side, which receives the heights `≤ 0`. -/
  minus : Set Y
  /-- The positive side, which receives the heights `≥ 0`. -/
  plus : Set Y
  isClosed_minus : IsClosed (minus : Set Y)
  isClosed_plus : IsClosed (plus : Set Y)
  union_eq_univ : (minus ∪ plus : Set Y) = Set.univ
  frontier_minus : frontier minus = (minus ∩ plus : Set Y)
  frontier_plus : frontier plus = (minus ∩ plus : Set Y)
  /-- The thickening of the wall in both directions. -/
  bicollar (p : ↥(minus ∩ plus) × Ioo (-1 : ℝ) 1) : Y
  isOpenEmbedding_bicollar : Topology.IsOpenEmbedding bicollar
  bicollar_apply_zero (x : ↥(minus ∩ plus)) :
    bicollar (x, ⟨0, neg_one_lt_zero, one_pos⟩) = x
  mapsTo_bicollar_minus :
    MapsTo bicollar {p | (p.2 : ℝ) ≤ 0} minus
  mapsTo_bicollar_plus :
    MapsTo bicollar {p | 0 ≤ (p.2 : ℝ)} plus

end Manifold

namespace Bordism

variable (d : ℕ) [NeZero d]
  (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (U : Submodule ℝ E) in
/-- A `d`-dimensional **manifold with collared boundary embedded in `U × ℝᵈ`**, where `U` is a
subspace of `E`.  The data are a closed subset, another subset, and a map from the product of the
latter with `[0, 1)` to the former.  The condition is that some structure of smooth manifold with
boundary on the closed subset makes its inclusion a smooth embedding, has the other subset as its
boundary, and makes the map a smooth collar.

Convention: this is the embedded form of a manifold with boundary and a chosen collar.  The smooth structure is not part of the data, being determined by the smooth embedding.
See more: lurie-classification-tft-cobordism-hypothesis p.103
See more: lurie-classification-tft-cobordism-hypothesis p.103 -/
structure CollaredBoundaryPoint : Type u where
  /-- The embedded manifold, as a subset of `U × ℝᵈ`. -/
  carrier : Set (U × (Fin d → ℝ))
  /-- The boundary of the embedded manifold, as a subset of `U × ℝᵈ`. -/
  boundary : Set (U × (Fin d → ℝ))
  /-- The chosen collar of the boundary. -/
  collar (p : boundary × Ico (0 : ℝ) 1) : carrier
  isClosed_carrier : IsClosed (carrier : Set (U × (Fin d → ℝ)))
  exists_smooth_collar :
    ∃ _charts : ChartedSpace (EuclideanHalfSpace d) carrier,
      ∃ _smooth : IsManifold (𝓡∂ d) ∞ carrier,
        IsSmoothEmbedding (𝓡∂ d) 𝓘(ℝ, U × (Fin d → ℝ)) ∞
            (Subtype.val : carrier → U × (Fin d → ℝ)) ∧
          Set.image Subtype.val ((𝓡∂ d).boundary carrier) = boundary ∧
          ∃ c : BoundaryCollar (𝓡∂ d) carrier,
            ∀ x t (hx : (x.1 : U × (Fin d → ℝ)) ∈ boundary),
              c.toFun (x, t) = collar (⟨x.1, hx⟩, t)

end Bordism
