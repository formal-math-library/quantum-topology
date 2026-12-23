import Canon.Bordism.Higher.FrameEvaluation
import Canon.Bordism.Higher.FramedAction
import Canon.Bordism.Higher.FramedPoint
import Canon.Bordism.Higher.PointEvaluation
import Canon.Bordism.Higher.Structured
import Canon.HigherCat.Duals
import Canon.HigherCat.Equivariant
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.MonoidalFun
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence
import Canon.Topology.OrthonormalFrameBundle
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The cobordism hypothesis for `(X, ζ)`-manifolds in dimension two

The form of the cobordism hypothesis for manifolds with a structure given by a plane bundle with
inner product, over the bordisms, evaluations and equivariant maps of the library's general
`(X, ζ)` statement, with the dimension set to two and the equivalence named.
-/

namespace CobordismGeneral

open CategoryTheory Simplicial HigherCat HigherBord

/-- **The cobordism hypothesis for `(X, ζ)`-manifolds in dimension two.** Let `C` be a symmetric
monoidal `(∞, 2)`-category with duals, `X` a CW complex and `E` a plane bundle with inner product
on `X`. Evaluation at the point is a weak homotopy equivalence from the space of framed field
theories onto the space of objects of `C`; the field theories on bordisms with an
`(X, E)`-structure form an `∞`-groupoid, and restriction along the frames is a weak homotopy
equivalence onto the space of `O(2)`-equivariant maps from the frames to the space of framed
field theories.

Catalogue: qt-thm-w-structured-cobordism-hypothesis-in-dimension-two

See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: categories are small symmetric monoidal complete 2-fold Segal spaces; C∼ with its O(2)-action is the space of framed theories; equivariant maps are strict maps from the free space of singular frames, the model of the general statement. -/
theorem structured_cobordism_hypothesis_dimension_two
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] :
    IsWeakEquivalence (PBordFrGamma.evalPoint 2 C) ∧
      IsEssentiallyConstant
        (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2) C) ∧
      IsWeakEquivalence (PBordStrGamma.evalFrames 2 E C) :=
  sorry

end CobordismGeneral
