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
# The cobordism hypothesis for manifolds with an `(X, ζ)`-structure

The framed cobordism hypothesis in dimension `n` gives the form for `(X, ζ)`-manifolds, and in
dimension one the form holds outright.  Both are stated over the definitions of the general
statement in `Canon.Bordism.Higher.StructureGroup.Statements`, with the equivalence named.
-/

namespace CobordismLow

open CategoryTheory Simplicial HigherCat HigherBord

/-- **The framed cobordism hypothesis implies the `(X, ζ)` form.** Assume that for every
symmetric monoidal `(∞, n)`-category with duals the framed field theories form an `∞`-groupoid
and evaluation at the point is a weak homotopy equivalence onto the space of objects. Let `C`
have duals, let `X` be a CW complex and `E` a vector bundle of rank `n` with inner product on
`X`. Then the field theories on bordisms with an `(X, E)`-structure with values in `C` form an
`∞`-groupoid, and restriction along the frames is a weak homotopy equivalence onto the space of
`O(n)`-equivariant maps from the frames to the space of framed field theories.

Catalogue: qt-thm-w-framed-implies-structured-cobordism-hypothesis

See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: categories are small symmetric monoidal complete n-fold Segal spaces; C∼ with its O(n)-action is the space of framed theories; equivariant maps are strict maps from the free space of singular frames, the model of the general statement. -/
theorem framed_implies_structured_cobordism_hypothesis (n : ℕ)
    (hframed : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete D →
      HasDuals D → IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma n n) D) ∧
        IsWeakEquivalence (PBordFrGamma.evalPoint n D))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    IsEssentiallyConstant (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) ∧
      IsWeakEquivalence (PBordStrGamma.evalFrames n E C) :=
  sorry

/-- **The cobordism hypothesis for `(X, ζ)`-manifolds in dimension one.** Let `C` be a symmetric
monoidal `(∞, 1)`-category with duals, `X` a CW complex and `E` a line bundle with inner product
on `X`. Evaluation at the point is a weak homotopy equivalence from the space of framed field
theories onto the space of objects of `C`; the field theories on bordisms with an
`(X, E)`-structure form an `∞`-groupoid, and restriction along the frames is a weak homotopy
equivalence onto the space of `O(1)`-equivariant maps from the frames to the space of framed
field theories.

Catalogue: qt-thm-w-structured-cobordism-hypothesis-in-dimension-one

See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: categories are small symmetric monoidal complete Segal spaces; C∼ with its O(1)-action is the space of framed theories; equivariant maps are strict maps from the free space of singular frames, the model of the general statement. -/
theorem structured_cobordism_hypothesis_dimension_one
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 1)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 1)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1)) E] :
    IsWeakEquivalence (PBordFrGamma.evalPoint 1 C) ∧
      IsEssentiallyConstant
        (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 1)) E 1 1) C) ∧
      IsWeakEquivalence (PBordStrGamma.evalFrames 1 E C) :=
  sorry

end CobordismLow
