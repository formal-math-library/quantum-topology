/-
Restricting field theories on bordisms with an (X, E)-structure to the points with a frame.
-/
import Canon.Bordism.Higher.FrameRestriction
import Canon.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.EquivariantPairing

/-!
# Field theories on bordisms with an `(X, E)`-structure as equivariant maps from the frames

Every orthonormal frame of a vector bundle `E` of rank `n` over `X` makes a point into a
manifold with an `(X, E)`-structure, and more generally makes every framed bordism into one
with such a structure. A field theory `Z` on the bordisms with an `(X, E)`-structure therefore
gives, frame by frame, a framed field theory, whose value at the point is the value of `Z` at
the point with the structure of the frame. Rotating the frame translates the framed field
theory, and the construction is a map of simplicial sets from the space of field theories on
bordisms with an `(X, E)`-structure to the space of equivariant maps from the bundle of
orthonormal frames to the framed field theories: the comparison map of the cobordism
hypothesis for `(X, E)`-manifolds.

## Main definitions

* `HigherBord.PBordStrGamma.evalFrames n E C`: this map.
-/

open CategoryTheory MonoidalCategory Opposite

namespace HigherBord

open HigherCat

variable (n : ℕ) {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The map from the space of field theories on bordisms with an `(X, E)`-structure to the
space of maps, equivariant for the orthogonal group, from the bundle of orthonormal frames of
`E` to the space of framed field theories, by restriction to the points with such a structure. For a
target with duals this map is an equivalence, and every other space with the action of `O(n)` on the
objects gives an equivalent space of equivariant maps, with the same values at the points:
`CobordismLurie.isWeakEquivalence_evalFrames_and_areWeaklyEquivalentOver`. A simplex `T` of field
theories goes to the family that assigns to a simplicial operator `θ` and a simplex `β` of frames, a
continuous family of frames parametrised by the extended simplex, the simplex of framed field
theories `M ↦ θ*T (M, β)`: over every parameter the framed bordism `M` gets the structure whose map
to `X` is constant at the base point of the frame and whose isomorphism is the framing followed by
the isometry of the frame. Evaluated at the point, this is the value of `T` at the point with the
structure of the frame.

See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: the map of Remark 2.4.19 only; that it is an equivalence is Theorem 2.4.18, a statement. C∼ with its O(n)-action is the space of framed field theories (Corollary 2.4.10); spaces enter by singular simplices on extended simplices; C is any functor from Segal's category. 

The space of framed field theories may be taken to be a topological space `Y` with a continuous
action of `O(n)` (`CobordismLurie.exists_space_areEquivalentOver`); for a target with duals the
field theories are then the continuous equivariant maps from the frames to `Y`
(`CobordismLurie.areWeaklyEquivalentOver_frameValues_of_continuous`). -/
noncomputable def PBordStrGamma.evalFrames (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core ⟶
      ((equivariantHom
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
          (ContinuousMap.yonedaPresheaf extSimplexTop
            (Bundle.orthonormalFrameBundle n E).TotalSpace)
          (symmMonoidalFun (PBordFrGamma n n) C).core : SSet.Subcomplex _) : SSet.{0}) :=
  equivariantHom.curry
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
    (symmMonoidalFun.pair (S := ContinuousMap.yonedaPresheaf extSimplexTop
        (Bundle.orthonormalFrameBundle n E).TotalSpace)
      (PBordFrGamma.frame (n := n) (d := n) E)
      (fun m _ _ g => PBordFrGamma.frame_map m g) (fun _ _ f K => PBordFrGamma.frame_app f K) C)
    fun c T g β => symmMonoidalFun.pair_smulApp
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      (PBordFrGamma.frame (n := n) (d := n) E)
      (fun m _ _ g => PBordFrGamma.frame_map m g) (fun _ _ f K => PBordFrGamma.frame_app f K)
      (fun m K c g x s => PBordFrGamma.frame_smulApp m K c g x s) C c T g β

end HigherBord
