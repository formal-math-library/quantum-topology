import Canon.Bordism.Higher.ClosedManifold
import Canon.Bordism.Higher.ColouredBoundary

/-!
# Compact oriented manifolds with boundary as morphisms of the bordisms with coloured boundary

A compact `n`-manifold `W` with boundary is an `n`-morphism of the category of bordisms with
coloured boundary from the empty bordism to itself, in every direction: the whole boundary of
`W` is coloured.  In the model of `Canon.Bordism.Higher.ColouredBoundary` such a morphism is a
compact `n`-dimensional submanifold with boundary of `ℝ^r × ℝ^n`, lying in the closed half-space
where the first coordinate is not negative, with exactly its boundary on the bounding
hyperplane, and lying, in each of the `n` directions, strictly between the two intervals that
mark its source and its target.  As for closed manifolds
(`Canon.Bordism.Higher.ClosedManifold`), an orientation is an `SO(n)`-structure.  This file says
when an abstract compact oriented manifold with boundary is the one given by such a morphism.

## Main definitions

* `HigherBord.PBordStrBdryGamma.IsOrientedManifold pr φ p W o`: the pair `(X, E)` is a
  classifying pair of the inclusion of `SO(n)` in `O(n)` through `pr` and `φ`, and the vertex
  `p` of the level `(1, …, 1)` of the bordisms with coloured boundary is the compact manifold
  `W` with its boundary coloured, embedded between the intervals, with the orientation `o` that
  its `SO(n)`-structure determines.
* `HigherBord.PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o j`: the map `j` from `W`
  to `ℝ^r × ℝ^n` is such an embedding, for the frames `φ`.
-/

open CategoryTheory Opposite Bundle Module
open scoped Manifold ContDiff Simplicial

namespace HigherBord

/-- The map `j : W → ℝ^r × ℝ^n` embeds the manifold `W` with boundary and with the orientation
`o` as the vertex `p` of the level `(1, …, 1)` of the bordisms with coloured boundary and an
`(X, E)`-structure, for the family `φ` of orthonormal frames of `E`: the map `j` is smooth and
injective with injective differentials, and

* the manifold of `p`, the set of points of `ℝ^∞ × ℝ^n` under the graph of `p`, is the image
  of `j`; it lies in the closed half-space, as the graph of `p` does;
* the points of `W` that `j` sends to the hyperplane, where the first coordinate of `ℝ^∞`
  vanishes, are exactly the boundary points of `W`: the coloured boundary of `p` is the
  boundary of `W`;
* in each of the `n` directions every point of the image lies strictly between the right end
  of the first interval of `p` and the left end of the second;
* at every point `w` of `W` some basis `b` of the tangent space that is positive for `o` goes
  to a frame `φ q`: the triple of the point `j w`, the image of `b i` under the differential of
  `j` at `w` and the `i`-th vector of the frame lies in the graph of `p`. -/
def PBordStrBdryGamma.IsOrientedManifold.IsEmbedding {n : ℕ} [NeZero n] {X P : Type}
    [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    (φ : P → OrthonormalFrameB n E)
    (p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj
      (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌)
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace n) W]
    [IsManifold (𝓡∂ n) ∞ W] (o : Manifold.Orientation (𝓡∂ n) W) {r : ℕ}
    (j : W → (Fin r → ℝ) × (Fin n → ℝ)) : Prop :=
  ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j ∧ Function.Injective j ∧
    (∀ w, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j w)) ∧
    GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0) =
      Set.range (fun w => Total.toInf ((j w).1, (j w).2, ExtSimplex.vertex 0)) ∧
    (∀ w, (𝓡∂ n).IsBoundaryPoint w ↔ extendZero r (j w).1 0 = 0) ∧
    (∀ w i, (p.1.1 i).b 0 (ExtSimplex.vertex 0) < (j w).2 i ∧
      (j w).2 i < (p.1.1 i).a 1 (ExtSimplex.vertex 0)) ∧
    ∀ w, ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡∂ n) w))
        (q : P), b.orientation = o.toFun w ∧
      ∀ i, ((Total.toInf ((j w).1, (j w).2, ExtSimplex.vertex 0),
          (extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j w (b i)).1,
            (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j w (b i)).2)),
          (⟨(φ q).proj, (φ q).basis (Fin.cast finrank_euclideanSpace_fin i)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ p.1.2 0

/-- The vertex `p` of the level `(1, …, 1)` of the value at `⟨1⟩` of the `Γ`-object of
`n`-dimensional bordisms with coloured boundary and an `(X, E)`-structure, one `n`-morphism of
the category of bordisms with coloured boundary, is the compact `n`-manifold `W`, with its
whole boundary coloured and with the orientation `o`, the structure being an `SO(n)`-structure.

The pair `(X, E)` is a classifying pair of the inclusion of `SO(n)` in `O(n)`
(`Matrix.rotationGroup.inclusion`) through `pr` and `φ` (`Bundle.IsClassifyingReduction`), as
for the closed oriented manifolds (`PBordStrGamma.IsClosedOrientedManifold`).  And some smooth
injective map `j : W → ℝ^r × ℝ^n` with injective differentials is such that

* the manifold of `p`, the set of points of `ℝ^∞ × ℝ^n` under the graph of `p`, is the image
  of `j`;
* the coloured boundary of `p` is the boundary of `W`: the points that `j` sends to the
  hyperplane where the first coordinate of `ℝ^∞` vanishes are exactly the boundary points;
* in each of the `n` directions every point of the image lies strictly between the right end
  of the first interval of `p` and the left end of the second, so the source and the target
  of `p` are empty;
* `o` is the orientation that the `SO(n)`-structure of `p` determines: at every point `w` of
  `W` some basis `b` of the tangent space positive for `o` goes to a frame `φ q`, the
  structure of `p` sending the image of `b i` under the differential of `j` at `w` to the
  `i`-th vector of the frame.

The collar of the boundary is not a datum of `W`: it stays with `p`, whose embedding gives it.
A closed `W` is a bordism that does not meet the hyperplane.

See more: lurie-classification-tft-cobordism-hypothesis p.103
See more: calaque-scheimbauer-infinity-n-cobordisms p.69
See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: BSO(n) is any classifying pair (pr, φ) of the inclusion of SO(n); W is the manifold with boundary of p, up to diffeomorphism by the choice of j, all boundary coloured; the collar of Lurie's example stays with p, given by its embedding; o is the orientation that the SO(n)-structure of p gives. -/
def PBordStrBdryGamma.IsOrientedManifold {n : ℕ} [NeZero n] {X Q : Type}
    [TopologicalSpace X] [TopologicalSpace Q]
    [MulAction (Matrix.rotationGroup n) Q]
    {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    (pr : Q → X) (φ : Q → (orthonormalFrameBundle n E).TotalSpace)
    (p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj
      (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌)
    (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W] [CompactSpace W]
    (o : Manifold.Orientation (𝓡∂ n) W) : Prop :=
  IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ ∧
    ∃ (r : ℕ) (j : W → (Fin r → ℝ) × (Fin n → ℝ)),
      PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o j

end HigherBord
