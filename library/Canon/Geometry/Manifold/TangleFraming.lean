import Canon.Geometry.Manifold.VectorBundle.Tangent
import Canon.Topology.VectorBundle.Framing

/-!
# Framings of tangles in a cube

An `n`-tangle in `n + k` dimensions is a smooth `n`-manifold with corners embedded in the cube
`[0, 1]^(n + k)`, with its corners of codimension `j` where the last `j` coordinates are `0` or
`1`.  A framing of it is a homotopy class of trivializations of its normal bundle.

## Main definitions

* `Manifold.TangleFraming.IsTangle n k f`: the map `f` embeds its source as an `n`-tangle in
  `n + k` dimensions.
* `Manifold.TangleFraming n k f hf`: the framings of the `n`-tangle `f`.
* `Manifold.TangleFraming.mk φ`: the framing represented by the trivialization `φ`.
-/

open Set

open scoped Manifold ContDiff

namespace Manifold

variable (n k : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M]

/-- The map `f` embeds the smooth `n`-manifold with corners `M` as an *`n`-tangle in `n + k`
dimensions*.  The manifold `M` has a smooth atlas of charts in the quadrant `[0, ∞)ⁿ`.  The map
`f` of `M` to `ℝ^(n + k)` is a smooth embedding: it is smooth, its differential is injective at
every point, and it is a homeomorphism onto its image.  The image lies in the cube
`[0, 1]^(n + k)`.  At a point `p` where `j` of the `n` coordinates of a chart of the atlas
vanish, a corner of codimension `j`, each of the last `j` coordinates of `f p` is `0` or `1`. -/
def TangleFraming.IsTangle [IsManifold (modelWithCornersEuclideanQuadrant n) ∞ M]
    (f : M → EuclideanSpace ℝ (Fin (n + k))) : Prop :=
  ContMDiff (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) ∞ f ∧
    Topology.IsEmbedding f ∧
    (∀ p, Function.Injective
      (mfderiv (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) f p)) ∧
    (∀ p i, f p i ∈ Icc (0 : ℝ) 1) ∧
    ∀ φ ∈ atlas (EuclideanQuadrant n) M, ∀ p ∈ φ.source, ∀ i : Fin (n + k),
      n + k ≤ i.val + (Finset.univ.filter fun l : Fin n => (φ p).1 l = 0).card →
        f p i = 0 ∨ f p i = 1

/-- The *framings* of an `n`-tangle in `n + k` dimensions, for integers `n, k ≥ 0`.

The tangle is a smooth `n`-manifold with corners `M` with a smooth embedding `f` in the cube
`[0, 1]^(n + k)` whose corners of codimension `j` lie where each of the last `j` coordinates is
`0` or `1` (`Manifold.TangleFraming.IsTangle`).  Its normal bundle is the normal bundle of the
embedding `f` (`Manifold.NormalBundle`), of rank `k`: the fibre over `p` is the space of the
vectors of `ℝ^(n + k)` orthogonal to the tangent space of the tangle at `f p`.  A trivialization
of the normal bundle is an isomorphism of vector bundles with the product bundle `M × ℝᵏ`
(`Bundle.Framing`).  A framing is a class of trivializations, two of them being in the same
class when a one-parameter family of trivializations joins them
(`Bundle.Framing.HomotopyClass`).

See more: baez-dolan-higher-dimensional-algebra-tqft p.23
See more: baez-dolan-higher-dimensional-algebra-tqft p.23
Convention: trivializations and the homotopies between them are continuous, not smooth (`Bundle.Framing.HomotopyClass`); the normal spaces are orthogonal complements for the standard inner product of `ℝ^(n + k)`; `M` need not be compact. -/
def TangleFraming [IsManifold (modelWithCornersEuclideanQuadrant n) ∞ M]
    (f : M → EuclideanSpace ℝ (Fin (n + k))) (_hf : TangleFraming.IsTangle n k f) : Type _ :=
  Bundle.Framing.HomotopyClass ℝ (EuclideanSpace ℝ (Fin k))
    (NormalBundle (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) f)

variable {n k}

/-- The framing of a tangle represented by a trivialization of its normal bundle. -/
noncomputable def TangleFraming.mk [IsManifold (modelWithCornersEuclideanQuadrant n) ∞ M]
    {f : M → EuclideanSpace ℝ (Fin (n + k))} {hf : TangleFraming.IsTangle n k f}
    (φ : Bundle.Framing ℝ (EuclideanSpace ℝ (Fin k))
      (NormalBundle (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k)))
        f)) :
    TangleFraming n k f hf :=
  Quotient.mk _ φ

end Manifold
