/-
The defining property of the immersed curve invariant.
-/
import Canon.BorderedFloer.DecoratedCurve
import Canon.BorderedFloer.TorusBoundary

/-!
# The curve invariant of a manifold with torus boundary

## Main definitions

* `BorderedFloer.IsCurveInvariant`: a collection of decorated curves, up to equivalence, encodes
  the type D invariant of a parametrised manifold.
-/

open scoped Manifold ContDiff

namespace BorderedFloer

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The collection `C` in the punctured torus represents the immersed curve invariant `HF̂(M)` of
the manifold `M` with torus boundary, read from the parametrisation `φ`: it is equivalent, as a
collection, to a reduced collection of pulled tight curves whose type D structure in that
parametrisation is `CFD(M, α, β)`.  The collections that represent it are one equivalence class
(`FurtherNotions.BorderedCurves.isCurveInvariant_iff_isEquivalent`); there is one, and it gives `CFD` in
every parametrisation: `FurtherNotions.BorderedCurves.exists_isCurveInvariant_unique`.  A collection of
pulled tight curves represents `HF̂(M)` exactly when its type D structure is `CFD(M, α, β)` in every
parametrisation, and one parametrisation is enough:
`FurtherNotions.BorderedCurves.isCurveInvariant_tfae`.

The boundary torus is identified with the plane modulo the lattice by `φ`, and `M` is oriented so
that `φ` respects the orientation of its boundary.

See more: hrw-bordered-floer-homology p.4 ; hrw-bordered-floer-homology p.51
Convention: `α`, `β` are the images of the axes under `φ`; a representative is equivalent (p.51) to a reduced, pulled tight collection, i.e. with fewest self-intersections: p.4 leaves it implicit, and since CFD sees only free homotopy, invariance up to regular homotopy is false without it. -/
def IsCurveInvariant (φ : ℝ × ℝ → M) {r : ℕ} (C : Fin r → DecoratedCurve) : Prop :=
  ∃ (r' : ℕ) (C' : Fin r' → DecoratedCurve),
    DecoratedCurve.IsEquivalent (Finset.univ.val.map C) (Finset.univ.val.map C') ∧
      IsReducedCollection C' ∧ (∀ c, (C' c).IsPulledTight) ∧
      ∃ (n : ℕ) (N : TypeD (Fin n)),
        IsTorusCFD φ N ∧ IsTypeDOfCurves N C' (Homeomorph.refl (ℝ × ℝ))

end BorderedFloer
