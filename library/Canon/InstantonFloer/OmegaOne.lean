/-
The 2-complex made of the preimage of a surface and of one sheet of a doubled surface.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Bundle
import Canon.InstantonFloer.RegluedCover
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# The 2-complex `ω₁ = π⁻¹(ω) ∪ Σ₋`

Kronheimer and Mrowka start from a surface `Σ` in a 4-manifold `X` and a compact surface `ω`
whose boundary circles lie on `Σ`.  The circles `∂ω` determine a double cover of `Σ`, cut along
them and reglued with the sheets exchanged, and with it the non-Hausdorff space `X_Δ` with two
points over every point of `Σ`.  The complex `ω₁` consists of the preimage of `ω` and of the
closure `Σ₋` of the sheet labelled `-1`.

## Main definitions

* `SingularInstanton.MeetsAlongBoundary j e`: the surface `ω`, the image of `e`, meets the
  surface `Σ`, the image of `j`, normally along `∂ω` and transversely in finitely many points.
* `SingularInstanton.boundaryCircles j e`: the circles `∂ω`, as a subset of `Σ`.
* `SingularInstanton.negSheetClosure`: the closure `Σ₋` of the sheet labelled `-1`.
* `SingularInstanton.omegaOne`: the subset `π⁻¹(ω) ∪ Σ₋` of the doubled space of the double
  cover `SingularInstanton.RegluedCover` of `Σ` cut along `∂ω` and reglued with the sheets
  exchanged.
-/

open Set
open scoped Manifold ContDiff

namespace SingularInstanton

variable {X F W : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace 2) W]

/-- The compact surface with boundary `ω`, the image of `e`, and the surface `Σ`, the image of
`j`, in a 4-manifold are in the position Kronheimer and Mrowka require:

* both surfaces are smoothly embedded;
* the boundary of `ω` lies on `Σ`, and only finitely many interior points of `ω` lie on `Σ`;
* along the boundary `ω` is nowhere tangent to `Σ`: at a boundary point the tangent plane of `ω`
  is not contained in that of `Σ`;
* at the interior points of `ω` on `Σ` the two tangent planes span the tangent space of `X`.

See more: kronheimer-mrowka-unknot-detector p.51
Convention: `ω` is compact, so it has finitely many circles and crossing points; meeting normally means being nowhere tangent to `Σ` along `∂ω`. -/
structure MeetsAlongBoundary [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 2) ∞ F]
    [IsManifold (𝓡∂ 2) ∞ W] [CompactSpace W] (j : F → X) (e : W → X) : Prop where
  surface : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ j
  embedding : Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 4) ∞ e
  boundary_subset : e '' (𝓡∂ 2).boundary W ⊆ range j
  finite_crossings : (e ⁻¹' range j \ (𝓡∂ 2).boundary W).Finite
  normal : ∀ x y, e x = j y → (𝓡∂ 2).IsBoundaryPoint x →
    ¬ range (fun v => (mfderiv (𝓡∂ 2) (𝓡 4) e x v : EuclideanSpace ℝ (Fin 4))) ⊆
      range fun u => (mfderiv (𝓡 2) (𝓡 4) j y u : EuclideanSpace ℝ (Fin 4))
  transverse : ∀ x y, e x = j y → (𝓡∂ 2).IsInteriorPoint x →
    ∀ w : EuclideanSpace ℝ (Fin 4), ∃ v u,
      (show EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡∂ 2) (𝓡 4) e x v) +
        (show EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡 2) (𝓡 4) j y u) = w

/-- The circles `∂ω`, as a subset of the surface `Σ`: the points of the image of `j` that are
images under `e` of boundary points. -/
def boundaryCircles (j : F → X) (e : W → X) : Set (range j) :=
  Subtype.val ⁻¹' (e '' (𝓡∂ 2).boundary W)

/-- The surface `Σ₋`: the closure in the doubled space of the sheet labelled `-1` over the
complement of the cut `C`. -/
def negSheetClosure {E : Type} [TopologicalSpace E] {S : Set X} {C : Set S} (p : C(E, S)) (sheet : p ⁻¹' Cᶜ → ℤˣ) :
    Set (NonHausdorffDouble S p) :=
  closure {q | ∃ y : p ⁻¹' Cᶜ, sheet y = -1 ∧ q.toSum = Sum.inr y.1}

/-- The *2-complex `ω₁ = π⁻¹(ω) ∪ Σ₋`* in the space `X_Δ`, for a surface `Σ` in a 4-manifold `X`
and a compact surface with boundary `(ω, ∂ω) ⊂ (X, Σ)` that meets `Σ` normally along `∂ω` and
transversely at finitely many further points (`hω`).

The double cover `Σ_Δ → Σ` is `RegluedCover.proj (boundaryCircles j e)`: over `Σ ∖ ∂ω` it is two
sheets with the labels `RegluedCover.sheet`, `1` and `-1`, which are exchanged across each circle
of `∂ω`.  `X_Δ` is `NonHausdorffDouble` of this cover, with its projection `π` to `X`.

* `Σ₋` is the closure in `X_Δ` of the sheet over `Σ ∖ ∂ω` labelled `-1`.
* `ω₁` is the union of the preimage of `ω` under `π` with `Σ₋`.

See more: kronheimer-mrowka-unknot-detector p.51
Convention: `ω` is compact, so has finitely many circles and crossings; meeting normally is being nowhere tangent to `Σ` along `∂ω`; regluing the two sheets over `Σ ∖ ∂ω` is realised by the germs of the labellings that change sign across `∂ω`, the trivial double cover away from the circles. -/
def omegaOne [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 2) ∞ F] [IsManifold (𝓡∂ 2) ∞ W]
    [CompactSpace W] {j : F → X} {e : W → X} (_hω : MeetsAlongBoundary j e) :
    Set (NonHausdorffDouble (range j) (RegluedCover.proj (boundaryCircles j e))) :=
  NonHausdorffDouble.proj ⁻¹' range e ∪
    negSheetClosure (RegluedCover.proj (boundaryCircles j e))
      (RegluedCover.sheet (boundaryCircles j e))

end SingularInstanton
