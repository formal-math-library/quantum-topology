import Canon.CobordismLurie.Completion
import Canon.CobordismLurie.EquivariantZigzag
import Canon.CobordismLurie.LiftedFramed
import Canon.CobordismLurie.LiftedTangential
import Canon.CobordismLurie.LiftedTopologicalEquivariant
import Canon.CobordismLurie.RecursiveAdjoints
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The cobordism hypothesis for manifolds with tangential structure, in any universe

The bordism category is a completion of the lifted fibrewise bounded bordisms, duals are defined
by recursion on the dimension of the morphisms, and the target lies in an arbitrary universe.
-/

universe w

open CategoryTheory Simplicial HigherCat HigherBord

namespace CobordismLurie

/-- **The cobordism hypothesis for manifolds with an `(X, E)`-structure, at any size.** Let
`n ≥ 0`, let `C` be a symmetric monoidal `(∞, n)`-category in a universe `w` with duals in the
recursive sense, and `E` a bundle of rank `n` with inner product over a CW complex `X`, with
bundle of orthonormal frames `X~`. For `n = 0` the group `O(0)` is trivial and `X~` is `X`.

* A symmetric monoidal `(∞, n)`-category can be built from the lifted fibrewise bounded
  `(X, E)`-bordisms by a map `k` that is a completion.
* The space `F` of lifted fibrewise bounded framed theories is a Kan complex, and evaluation at
  the framed point is a weak homotopy equivalence from it to the objects of `C`.
* For every such completion `k : A → B` the functors `B → C` form a complete n-fold Segal space
  that is an `∞`-groupoid, and restriction along `k` and along the frames is a weak homotopy
  equivalence to the `Sing O(n)`-equivariant maps `Sing X~ → F`.
* There are a space `Y` with a continuous action of `O(n)` and a zigzag of equivariant weak
  equivalences of Kan complexes between `Sing Y` and `F`. For every such `Y` and zigzag all the
  maps that the zigzag induces on equivariant maps out of `Sing X~`, and the passage from
  continuous equivariant maps `X~ → Y` to those of singular complexes, are weak homotopy
  equivalences.

Catalogue: qt-thm-w-lurie-final-tangential

See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: bordisms are those of Calaque and Scheimbauer, bounded member by member, for cut points; X, E, O(n) are small, lifted to w, the universe of C and Y; an ∞-groupoid is an essentially constant complete n-fold Segal space; spaces, also of continuous equivariant maps, enter by extended singular simplices. -/
theorem tangential_cobordism_hypothesis_any_universe (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDualsRec C hC)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
        (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B),
        IsCompletionOfGamma k ∧ IsSymmetricMonoidalComplete B) ∧
      (SSet.KanComplex (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core ∧
        IsWeakEquivalence (liftedEvalFibPoint n C)) ∧
      (∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
        (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B)
        (hk : IsCompletionOfGamma k), IsSymmetricMonoidalComplete B →
          IsCompleteNFoldSegal (symmMonoidalFun B C) ∧
            IsEssentiallyConstant (symmMonoidalFun B C) ∧
            IsWeakEquivalence (liftedEvalFramesAlong n E k (Or.inl hk) C)) ∧
      (∃ (Y : Type w) (_ : TopologicalSpace Y)
          (_ : MulAction (Matrix.orthogonalGroup (Fin n) ℝ) Y)
          (_ : ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) Y),
        Nonempty (EquivariantZigzag
          (liftSSet.{w}
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
          { X := ContinuousMap.yonedaPresheaf extSimplexTop Y }
          { X := (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core })) ∧
      ∀ (Y : Type w) [TopologicalSpace Y] [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) Y]
        [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) Y]
        (z : EquivariantZigzag
          (liftSSet.{w}
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
          { X := ContinuousMap.yonedaPresheaf extSimplexTop Y }
          { X := (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core }),
        z.InducesWeakEquivalences (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
            (Bundle.orthonormalFrameBundle n E).TotalSpace)) ∧
          IsWeakEquivalence (liftedSingularEquivariantMap (Matrix.orthogonalGroup (Fin n) ℝ)
            (Bundle.orthonormalFrameBundle n E).TotalSpace Y) :=
  sorry

end CobordismLurie
