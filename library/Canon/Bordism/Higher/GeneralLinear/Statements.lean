/-
The cobordism hypothesis for the general linear group recovers the cobordism hypothesis for
(X, ζ)-manifolds: statement.
-/
import Canon.Bordism.Higher.FrameEvaluation
import Canon.Bordism.Higher.FramedAction
import Canon.Bordism.Higher.FramedPoint
import Canon.Bordism.Higher.LinearAction
import Canon.Bordism.Higher.PointEvaluation
import Canon.Bordism.Higher.ShapeEvaluation
import Canon.Bordism.Higher.StructurePresheaf
import Canon.Bordism.Higher.Structured
import Canon.HigherCat.DerivedShape
import Canon.HigherCat.Duals
import Canon.HigherCat.Equivariant
import Canon.HigherCat.EquivariantWeakEquivalence
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.MonoidalFunAction
import Canon.HigherCat.SingularAction
import Canon.Topology.OrthonormalFrameBundle
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The cobordism hypothesis for the general linear group, and Lurie's form of it

Let `C` be a symmetric monoidal `(∞, n)`-category with duals. The general linear group acts on
the framed bordisms by changing the framings, hence on the space of framed field theories with
values in `C`, and the orthogonal group acts by restriction. A kind of structure on
`n`-manifolds has a shape, a space with an action of the general linear group, and the field
theories on bordisms with such a structure are the equivariant maps from the shape to the
framed field theories. For the structures given by a space `X` with a vector bundle `ζ` of rank
`n` with inner product, the shape is weakly equivalent, as a space with an action of the
orthogonal group, to the space of orthonormal frames of `ζ`, and the classification becomes
the one by the maps from the frames that are equivariant for the orthogonal group.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace HigherBord

open HigherCat

/-- **The cobordism hypothesis for the general linear group recovers the cobordism hypothesis
for `(X, ζ)`-manifolds** (Grady–Pavlov, Remark 4.1.29). Let `C` be a symmetric monoidal
`(∞, n)`-category with duals, let `X` be a CW complex and let `ζ` be a real vector bundle of
rank `n` on `X` with an inner product, with bundle of orthonormal frames `X̃`. Let `S` be the
presheaf of `(X, ζ)`-structures on cartesian spaces. The space `LB∫ S` with an action of the
general linear group is formed as the Borel homotopy colimit of `S`. Then:

* its image in the homotopy category of spaces with an action is the left derived shape of `S`;
* the inclusion of the orthogonal group into the general linear group is a weak equivalence
  of simplicial groups;
* the action of the general linear group on the space of framed field theories with values
  in `C`, restricted along this inclusion, is the action of the orthogonal group;
* evaluation at the point is an equivalence from the space of framed field theories to the
  underlying `∞`-groupoid of `C`, which thereby carries both actions;
* the `(∞, n)`-category of field theories on bordisms with an `(X, ζ)`-structure is an
  `∞`-groupoid;
* restriction to the points with an `(X, ζ)`-structure is an equivalence `f` from that
  `∞`-groupoid to the space of maps from `X̃` to the framed field theories that are equivariant
  for the orthogonal group: for every simplex of field theories, its image at a frame, evaluated
  at the point, is its value at the point with the structure of that frame;
* the comparison map `g` of the cobordism hypothesis for the general linear group, from the
  `∞`-groupoid to the space of maps from `LB∫ S` to the framed field theories that are
  equivariant for that group, is an equivalence, and both legs `p`, `q` of the span from the
  frames and `LB∫ S` are weak equivalences of spaces with an action of the orthogonal group;
  `g` followed by restriction along `q` is `f` followed by restriction along `p`: so `g`
  specialises to the evaluation `f`.

Catalogue: qt-cor-cobordism-hypothesis-lurie-s-formulation

First proved or stated (we believe): Lurie (2009), On the classification of topological field theories [statement and proof sketch]; Grady, Pavlov (2021), The geometric cobordism hypothesis [proof].
See more: grady-pavlov-geometric-cobordism-hypothesis p.31
See more: grady-pavlov-geometric-cobordism-hypothesis p.30
See more: lurie-classification-tft-cobordism-hypothesis p.46

Convention: C is constant in smooth parameters; C× with its GL(n)- and O(n)-actions is the framed field theories, a Kan complex; LB∫(S) and X̃ being free, homotopy fixed points are equivariant maps; spaces with an action are weakly equivalent when equivariant weak equivalences from a third reach both. -/
theorem exists_isWeakEquivalence_symmMonoidalFun_equivariantHom_leftDerivedShape (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    Nonempty ((CartesianSpace.leftDerivedShape n).obj ((CartesianSpace.cechWeakEquivalences
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).Q.obj
            (structurePresheaf n E)) ≅
        (MorphismProperty.inverseImage (fun _ _ f => IsWeakEquivalence f) (Mod.forget
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)))).Q.obj
            ((borelHomotopyColimit CartesianSpaceᵒᵖ (ContinuousMap.yonedaPresheaf extSimplexTop
              (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj (structurePresheaf n E))) ∧
      IsWeakEquivalence (orthogonalToGL n) ∧
      Mod.scalarRestriction (orthogonalToGL n) (symmMonoidalFun (PBordFrGamma n n) C).core =
        PBordFrGamma.symmMonoidalFunModObj n C ∧
      IsWeakEquivalence (PBordFrGamma.evalPoint n C) ∧
      IsEssentiallyConstant (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) ∧
      IsWeakEquivalence (PBordStrGamma.evalFrames n E C) ∧
      (∀ (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) (k : SimplexCategoryᵒᵖ)
          (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.obj k),
          (PBordFrGamma.evalPoint n C).app k
              (((PBordStrGamma.evalFrames n E C).app k T).1.app k (𝟙 k)
                (ContinuousMap.const _ (Bundle.TotalSpace.mk x b :
                  (Bundle.orthonormalFrameBundle n E).TotalSpace))) =
            (PBordStrGamma.evalPoint x b C).app k T) ∧
      IsWeakEquivalence (PBordStrGamma.evalShape n E C) ∧
      IsEquivariantWeakEquivalence (frameShapeSpan n E).2.1 ∧
      IsEquivariantWeakEquivalence (frameShapeSpan n E).2.2 ∧
      PBordStrGamma.evalShape n E C ≫ SSet.Subcomplex.ι _ ≫
          (MonoidalClosed.pre (frameShapeSpan n E).2.2.hom).app
            (symmMonoidalFun (PBordFrGamma n n) C).core =
        PBordStrGamma.evalFrames n E C ≫ SSet.Subcomplex.ι _ ≫
          (MonoidalClosed.pre (frameShapeSpan n E).2.1.hom).app
            (symmMonoidalFun (PBordFrGamma n n) C).core :=
  sorry

end HigherBord
