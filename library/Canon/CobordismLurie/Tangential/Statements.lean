import Canon.Bordism.Higher.FrameEvaluation
import Canon.Bordism.Higher.PointEvaluation
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The cobordism hypothesis for manifolds over a space with a vector bundle, with the map named

The equivalence between field theories on bordisms with an `(X, ζ)`-structure and equivariant
maps from the frames of `ζ` to framed field theories is the restriction map along the frames.
-/

namespace CobordismLurie

open CategoryTheory Simplicial HigherCat HigherBord

/-- **The cobordism hypothesis for `(X, ζ)`-manifolds, with its map.** Let `n ≥ 1`, let `C` be a
symmetric monoidal `(∞, n)`-category with duals, `X` a CW complex and `E` a vector bundle of rank
`n` with inner product on `X`. The field theories on bordisms with an `(X, E)`-structure form an
`∞`-groupoid; restriction to the framed bordisms along each frame is a weak homotopy equivalence
from their space to the space of `O(n)`-equivariant maps from the frames to the framed field
theories; and this map, followed by evaluation at a frame and then at the framed point, is
evaluation at the point whose structure is that frame, on simplices of field theories of every
dimension.

Catalogue: qt-thm-w-lurie-form-tangential-structure

See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: C is a small symmetric monoidal complete n-fold Segal space; C∼ with its O(n)-action is the space of framed theories; spaces enter by singular complexes on extended simplices, and the value at a frame is taken at its constant simplices. -/
theorem tangential_cobordism_hypothesis (n : ℕ) (hn : 1 ≤ n)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    IsEssentiallyConstant (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) ∧
      IsWeakEquivalence (PBordStrGamma.evalFrames n E C) ∧
      ∀ (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) (k : SimplexCategoryᵒᵖ)
        (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.obj k),
        (PBordFrGamma.evalPoint n C).app k
            (((PBordStrGamma.evalFrames n E C).app k T).1.app k (𝟙 k)
              (ContinuousMap.const _ (Bundle.TotalSpace.mk x b :
                (Bundle.orthonormalFrameBundle n E).TotalSpace))) =
          (PBordStrGamma.evalPoint x b C).app k T :=
  sorry

end CobordismLurie
