import Canon.Bordism.Higher.Structured
import Canon.Manifold.Orientation
import Canon.Topology.ClassifyingReduction
import Canon.Topology.OrthonormalFrameBundle
import Canon.Topology.RotationGroup
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Closed oriented manifolds as top-dimensional morphisms of the structured bordism categories

A closed `n`-manifold is an `n`-morphism of the bordism `n`-category from the empty bordism to
itself, in every direction.  In the model of Calaque and Scheimbauer such a morphism is a compact
`n`-dimensional submanifold of `ℝ^r × ℝ^n` lying, in each of the `n` directions, strictly between
the two intervals that mark its source and its target.  An orientation is an `SO(n)`-structure:
an `(X, E)`-structure for the classifying space `X = BSO(n)` with its vector bundle
`E = (ℝ^n × ESO(n)) / SO(n)`, whose fibres are oriented by the frames that come from `ESO(n)`.
This file says when an abstract closed oriented manifold is the one given by such a morphism.

## Main definitions

* `HigherBord.PBordStrGamma.IsClosedOrientedManifold pr φ p M o`: the pair `(X, E)` is a
  classifying pair of the inclusion of `SO(n)` in `O(n)` through `pr` and `φ`, and the vertex
  `p` of the level `(1, …, 1)` of the bordisms with an `(X, E)`-structure is the closed manifold
  `M`, embedded between the intervals, with the orientation `o` that its `SO(n)`-structure
  determines.
* `HigherBord.PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ p o j`: the map `j` from `M`
  to `ℝ^r × ℝ^n` is such an embedding, for the frames `φ`.
-/

open CategoryTheory Opposite Bundle Module
open scoped Manifold ContDiff Simplicial

namespace HigherBord

/-- The map `j : M → ℝ^r × ℝ^n` embeds the manifold `M` with the orientation `o` as the vertex
`p` of the level `(1, …, 1)` of the bordisms with an `(X, E)`-structure, for the family `φ` of
orthonormal frames of `E`: the map `j` is smooth and injective with injective differentials, and

* the manifold of `p`, the set of points of `ℝ^∞ × ℝ^n` under the graph of `p`, is the image
  of `j`;
* in each of the `n` directions every point of the image lies strictly between the right end
  of the first interval of `p` and the left end of the second;
* at every point `m` of `M` some basis `b` of the tangent space that is positive for `o` goes
  to a frame `φ q`: the triple of the point `j m`, the image of `b i` under the differential of
  `j` at `m` and the `i`-th vector of the frame lies in the graph of `p`. -/
def PBordStrGamma.IsClosedOrientedManifold.IsEmbedding {n : ℕ} [NeZero n] {X P : Type}
    [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    (φ : P → OrthonormalFrameB n E)
    (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj
      (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) ∞ M] (o : Manifold.Orientation (𝓡∂ n) M) {r : ℕ}
    (j : M → (Fin r → ℝ) × (Fin n → ℝ)) : Prop :=
  ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j ∧ Function.Injective j ∧
    (∀ m, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m)) ∧
    GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0) =
      Set.range (fun m => Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0)) ∧
    (∀ m i, (p.1.1 i).b 0 (ExtSimplex.vertex 0) < (j m).2 i ∧
      (j m).2 i < (p.1.1 i).a 1 (ExtSimplex.vertex 0)) ∧
    ∀ m, ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡∂ n) m))
        (q : P), b.orientation = o.toFun m ∧
      ∀ i, ((Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0),
          (extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (b i)).1,
            (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (b i)).2)),
          (⟨(φ q).proj, (φ q).basis (Fin.cast finrank_euclideanSpace_fin i)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ p.1.2 0

/-- The vertex `p` of the level `(1, …, 1)` of the value at `⟨1⟩` of the `Γ`-object of
`n`-dimensional bordisms with an `(X, E)`-structure, one `n`-morphism of the bordism category,
is the closed `n`-manifold `M` with the orientation `o`, the structure being an
`SO(n)`-structure.

The pair `(X, E)` is a classifying pair of the inclusion of `SO(n)` in `O(n)`
(`Matrix.rotationGroup.inclusion`) through `pr` and `φ` (`Bundle.IsClassifyingReduction`):
`pr : Q → X` is a principal `SO(n)`-bundle with weakly
contractible total space, in the role of `ESO(n) → BSO(n)`, and `φ` is a continuous map over
`X` from `Q` to the orthonormal frames of `E` with `φ (g • q) = g • φ q`.  So an
`(X, E)`-structure is an `SO(n)`-structure, and the frames `φ q` over one point of `X`, which
differ by rotations, orient the fibre of `E` there.  And some smooth injective map
`j : M → ℝ^r × ℝ^n` with injective differentials is such that

* the manifold of `p`, the set of points of `ℝ^∞ × ℝ^n` under the graph of `p`, is the image
  of `j`;
* in each of the `n` directions every point of the image lies strictly between the right end
  of the first interval of `p` and the left end of the second, so the source and the target
  of `p` are empty;
* `o` is the orientation that the `SO(n)`-structure of `p` determines: at every point `m` of
  `M` some basis `b` of the tangent space positive for `o` goes to a frame `φ q`, the
  structure of `p` sending the image of `b i` under the differential of `j` at `m` to the
  `i`-th vector of the frame.

See more: calaque-scheimbauer-infinity-n-cobordisms p.69
See more: lurie-classification-tft-cobordism-hypothesis p.46
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
Convention: BSO(n) with its bundle is any classifying pair (pr, φ) of the inclusion of SO(n); M is the abstract manifold of the bordism p, up to diffeomorphism by the choice of j, and o is the orientation that the SO(n)-structure of p gives it: positive bases go to frames of the pair. -/
def PBordStrGamma.IsClosedOrientedManifold {n : ℕ} [NeZero n] {X Q : Type}
    [TopologicalSpace X] [TopologicalSpace Q]
    [MulAction (Matrix.rotationGroup n) Q]
    {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    (pr : Q → X) (φ : Q → (orthonormalFrameBundle n E).TotalSpace)
    (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj
      (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ n) M] (o : Manifold.Orientation (𝓡∂ n) M) : Prop :=
  IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ ∧
    ∃ (r : ℕ) (j : M → (Fin r → ℝ) × (Fin n → ℝ)),
      PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ p o j

end HigherBord
