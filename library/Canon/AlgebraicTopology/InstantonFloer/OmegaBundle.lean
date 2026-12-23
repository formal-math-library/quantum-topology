/-
The bundle of singular bundle data determined by a surface dual to its second Stiefel–Whitney class.
-/
import Canon.AlgebraicTopology.InstantonFloer.Functor
import Canon.InstantonFloer.OmegaOne

/-!
# The bundle `P_Δ` determined by a surface `ω`

Let `Σ` be a surface in a closed 4-manifold `X` and `ω` a compact surface in `X` whose boundary
circles lie on `Σ`.  The circles determine a double cover `Δ` of `Σ`, and `ω` with one sheet of the
cover a 2-complex `ω₁` in the doubled space `X_Δ`.  Kronheimer and Mrowka take the `SO(3)` bundle
over the Hausdorff doubled space `X_Δ^h` whose second Stiefel–Whitney class is dual to the
preimage of `ω₁`.

## Main definitions

* `InstantonFloer.omegaOneH`: the preimage `ω₁^h` of `ω₁` in `X_Δ^h`.
* `InstantonFloer.IsOmegaBundle`: the bundle is the one that `ω` determines.
-/

open Set SingularInstanton
open scoped Manifold ContDiff

namespace InstantonFloer

variable {X F W : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
  [IsManifold (𝓡∂ 2) ∞ W] [CompactSpace W] {j : F → X} {e : W → X}

/-- The 2-complex `ω₁^h`: the preimage of `ω₁ = π⁻¹(ω) ∪ Σ₋` in the Hausdorff doubled space
`X_Δ^h`. -/
def omegaOneH (hω : MeetsAlongBoundary j e) (N : TubularNbhd (range j)) :
    Set (HausdorffDouble N (RegluedCover.proj (boundaryCircles j e))) :=
  HausdorffDouble.collapse N _ ⁻¹' omegaOne hω

/-- The `SO(3)` bundle `P` is *determined by the surface* `ω`, for a surface `Σ`, the image of `j`,
in a closed 4-manifold `X` and a compact surface with boundary `(ω, ∂ω) ⊂ (X, Σ)`, the image of
`e`, that meets `Σ` normally along its boundary circles and transversely at finitely many further
points (`hω`).

The circles determine the double cover `Δ` of `Σ` that is cut along them and reglued with the
sheets exchanged.  The bundle lives on the Hausdorff doubled space `X_Δ^h` made with this cover and
the disc bundle `N`, a closed tubular neighbourhood of `Σ`, and its second Stiefel–Whitney class is
dual to the complex `ω₁^h` in this space: it has a trivialisation off `ω₁^h` relative to which this
class is the Thom class.

See more: kronheimer-mrowka-unknot-detector p.51; kronheimer-mrowka-unknot-detector p.51
Convention: a relation between the surface and the bundle, which is unique only up to adding instantons and monopoles. -/
def IsOmegaBundle [T2Space X] [CompactSpace X] (hω : MeetsAlongBoundary j e)
    (N : TubularNbhd (range j))
    (P : SO3Bundle (HausdorffDouble N (RegluedCover.proj (boundaryCircles j e)))) : Prop :=
  IsW2Dual P (omegaOneH hω N)

end InstantonFloer
