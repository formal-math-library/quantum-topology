/-
The map of the cobordism hypothesis for manifolds with a structure group, from the field theories
to the homotopy fixed points of the group on the framed field theories.
-/
import Canon.Bordism.Higher.FrameRestriction
import Canon.HigherCat.SingularCompHom
import Canon.Lemmas.HigherCat.EquivariantPairing
import Canon.Lemmas.HigherCat.FixedPointMap
import Canon.Topology.ClassifyingReduction
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# The map from field theories with a structure group to homotopy fixed points

A continuous homomorphism `χ : G → O(n)` makes the group `G` act on the space of `n`-framed
field theories with values in a symmetric monoidal `n`-category, through the framings. Let the
space `X` with its bundle be a classifying pair of `χ`, with principal bundle `Q → X`, so that
`Q` is weakly contractible with a free action of `G`: it is `EG`, and `X` is `BG`. A point of
`Q` gives a frame, so a structure on the framed bordisms, and restriction along these structures
sends a field theory on bordisms with structure group `G` to a `G`-equivariant map from `Q` to
the framed field theories. The equivariant maps from `EG` are the homotopy fixed points of `G`,
so this is the map of the cobordism hypothesis for manifolds with structure group `G`.

## Main definitions

* `HigherBord.PBordStrGamma.toHomotopyFixedPoints χ E hφ`: for a classifying pair `(X, E)` of
  `χ` with principal bundle `Q`, this map from the space of field theories on bordisms with an
  `(X, E)`-structure to the simplicial set of `G`-equivariant maps from `Q` to the framed field
  theories.
* `HigherBord.PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z h`: the field theory `Z` on bordisms
  with an `(X, E)`-structure is a field theory of the homotopy fixed point `h`, given in the
  model with the universal space of `G`: the map sends `Z` to the path component of `h`.
-/

namespace HigherBord

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

section Frames

variable {n : ℕ} {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The restriction of the field theories on bordisms with an `(X, E)`-structure along the
frames of `E`: the map of simplicial sets from the product of the space of these field
theories with the singular simplices of the space of orthonormal frames of `E` to the space
of `n`-framed field theories that sends a field theory `Z` and a frame `b` to the framed
field theory `M ↦ Z (M, b)`, where `(M, b)` is the framed bordism `M` sent to the base point
of `b` with its framing followed by the isometry of `b`; simplices of field theories and of
frames of the same dimension go to the simplex of framed field theories given by this
formula parameter by parameter. -/
noncomputable def PBordStrGamma.restrictFramesMap
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core ⊗
        ContinuousMap.yonedaPresheaf extSimplexTop (Bundle.OrthonormalFrameB n E) ⟶
      (symmMonoidalFun (PBordFrGamma n n) A).core :=
  symmMonoidalFun.pair (PBordFrGamma.frame E)
    (fun m _ _ g => PBordFrGamma.frame_map m g) (fun _ _ f K => PBordFrGamma.frame_app f K) A

/-- The restriction of the field theories along the frames is equivariant in the frames for
the orthogonal group, which rotates the frames and acts on the framed field theories through
the framings: a simplex of field theories paired with the rotated simplex `g • b` of frames
goes to the translate by `g` of its image paired with `b`. -/
theorem PBordStrGamma.restrictFramesMap_smulApp (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (c : SimplexCategoryᵒᵖ)
    (w : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core.obj c)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)).obj c)
    (b : (ContinuousMap.yonedaPresheaf extSimplexTop (Bundle.OrthonormalFrameB n E)).obj c) :
    (PBordStrGamma.restrictFramesMap E A).app c (w, smulApp _ _ g b) =
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
        (symmMonoidalFun (PBordFrGamma n n) A).core g
        ((PBordStrGamma.restrictFramesMap E A).app c (w, b)) :=
  symmMonoidalFun.pair_smulApp _ (PBordFrGamma.frame E)
    (fun m _ _ g => PBordFrGamma.frame_map m g) (fun _ _ f K => PBordFrGamma.frame_app f K)
    (fun m K c g x s => PBordFrGamma.frame_smulApp m K c g x s) A c w g b

end Frames

section Canonical

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) {X : Type} [TopologicalSpace X]
  (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {Q : Type} [TopologicalSpace Q] [MulAction G Q] [ContinuousSMul G Q] {pr : Q → X}
  {φ : Q → (Bundle.orthonormalFrameBundle n E).TotalSpace}

/-- The map of the cobordism hypothesis for manifolds with a structure group, from the space of
field theories on bordisms with the structure to the homotopy fixed points of the group on the
framed field theories: a field theory `Z` goes to `q ↦ (M ↦ Z (M, φ q))`.

Let `χ : G → O(n)` be a continuous homomorphism of topological groups, and let the space `X`
with its vector bundle `E` of rank `n` with inner product be a classifying pair of `χ` through
`pr : Q → X` and `φ` (`Bundle.IsClassifyingReduction`): `pr` is a principal `G`-bundle with
weakly contractible total space, so `Q` is `EG` and `X` is `BG`, and `φ` is a continuous map over
`X` from `Q` to the orthonormal frames of `E` with `φ (g • q) = χ g • φ q`. The group `G` acts
through `χ` on the space of `n`-framed field theories with values in `A`
(`HigherBord.PBordFrGamma.symmMonoidalFunModObj.compHom`), and the homotopy fixed points are
the simplicial set of `G`-equivariant maps from the singular simplices of `EG = Q` to this
space. Here `(M, φ q)` is the framed bordism `M` sent to the point `pr q` with its framing
followed by the isometry of the frame `φ q`; a simplex of field theories and a simplex of `Q`
of one dimension go to the simplex of framed field theories given by the same formula parameter
by parameter. At the point with its standard framing the value is the value of `Z` at the point
with the structure of the frame `φ q`.

See more: lurie-classification-tft-cobordism-hypothesis p.46
See more: freed-cobordism-hypothesis p.28
See more: lurie-classification-tft-cobordism-hypothesis p.47
Convention: the map F ↦ F(pt₊) of (6.12) and Remark 2.4.19, EG being the Q that defines the G-structures, spaces read as simplicial sets; (C^fd)∼ with its O(n)-action is the space of framed theories, by (6.9); only the map is defined, so for any Γ-object A; bordisms are those before completion. -/
noncomputable def PBordStrGamma.toHomotopyFixedPoints
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core ⟶
      (equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (ContinuousMap.yonedaPresheaf extSimplexTop Q)
        (symmMonoidalFun (PBordFrGamma n n) A).core).toSSet :=
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  equivariantHom.curry (ContinuousMap.yonedaPresheaf extSimplexTop G)
    (_ ◁ extSing.map ⟨φ, hφ.2.2.1⟩ ≫ PBordStrGamma.restrictFramesMap E A)
    fun c w g q =>
      (congrArg (fun b => (PBordStrGamma.restrictFramesMap E A).app c (w, b))
        (ContinuousMap.ext fun _ => hφ.2.2.2.2 _ _)).trans
        (PBordStrGamma.restrictFramesMap_smulApp E A c w
          ((extSing.map (χ : C(G, Matrix.orthogonalGroup (Fin n) ℝ))).app c g)
          ((extSing.map ⟨φ, hφ.2.2.1⟩).app c q))

/-- The field theory `Z` on bordisms with the structure is a field theory of the homotopy fixed
point `h` of `G` on the framed field theories: the map of the cobordism hypothesis for manifolds
with a structure group sends `Z` into the path component of `h`.

The homotopy fixed point `h` is given in the model of `HigherCat.homotopyFixedPoints`, as an
equivariant map from the universal space of `G`, so that it does not depend on a classifying
pair, while the map `HigherBord.PBordStrGamma.toHomotopyFixedPoints` of the pair has values in
the equivariant maps from `Q`. The two models of `EG` are compared by an equivariant map `u` from
the universal space to `Q`: the composite of `u` with the value at `Z` lies in the path component
of `h`. There is such a `u` and any two are joined by an edge, so any one will do.

See more: freed-cobordism-hypothesis p.28
See more: dsps-dualizable-tensor-categories p.17
See more: lurie-classification-tft-cobordism-hypothesis p.47
Convention: equality in the homotopy fixed point space is taken up to paths, as generated by edges; EG is the universal space for h and Q for the map, compared by an equivariant map, unique up to homotopy. -/
def PBordStrGamma.IsTheoryOfFixedPoint
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj)
    (h : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌) : Prop :=
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  ∃ u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌,
    SSet.π₀.mk ((homotopyFixedPoints.precomp u).app (op ⦋0⦌)
        ((PBordStrGamma.toHomotopyFixedPoints χ E hφ).app (op ⦋0⦌) Z)) = SSet.π₀.mk h

end Canonical

end HigherBord
