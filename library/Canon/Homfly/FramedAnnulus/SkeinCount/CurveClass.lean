/-
The relative homology class of a curve with boundary on a Lagrangian.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BorderedOrientation
import Canon.Lasagna.HomologyClass

/-!
# The class of a curve

A map `u` of a compact Riemann surface `S` with boundary to a space `X` that sends the boundary of
`S` into a subset `L` has a class `u_*[S]` in `H₂(X, L; ℤ)`.

## Main definition

* `SkeinCount.HasClass L u A`: the class of `u` is `A`.
-/

open AlgebraicTopology CategoryTheory Opposite Set Simplicial
open scoped Manifold

noncomputable section

namespace SkeinCount

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {X : Type} [TopologicalSpace X]

/-- The map `u` of a compact Riemann surface `S` with boundary to `(X, L)` **has the class** `A` in
`H₂(X, L; ℤ)`: it is continuous, sends the boundary of `S` into `L`, and the image of a fundamental
cycle of `S`, for the complex orientation, is a chain of class `A`.  This image is a relative cycle,
since a fundamental cycle has its boundary in that of `S`.

See more: ekholm-shende-skeins-branes p.14 -/
def HasClass (L : Set X) (u : S → X)
    (A : relativeHomology ℤ (univ : Set X) L (subset_univ L) 2) : Prop :=
  ∃ hu : Continuous u, MapsTo u ((𝓡∂ 2).boundary S) L ∧
    ∃ z, Manifold.IsFundamentalCycle (BorderedRiemannSurface.orientation S) z ∧
      A = Lasagna.relativeClass L (Finsupp.lmapDomain ℤ ℤ
        ((TopCat.toSSet.map (TopCat.ofHom ⟨u, hu⟩)).app (op ⦋2⦌)) z)

end SkeinCount
