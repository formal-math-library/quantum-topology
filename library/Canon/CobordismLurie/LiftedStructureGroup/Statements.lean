import Canon.CobordismLurie.Completion
import Canon.CobordismLurie.FixedPointsPullback
import Canon.CobordismLurie.LiftedFramed
import Canon.CobordismLurie.LiftedStructureGroup
import Canon.CobordismLurie.RecursiveAdjoints
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The cobordism hypothesis for a structure group in any universe

The bordism category is a completion of the lifted fibrewise bounded bordisms, duals are defined
by recursion on the dimension of the morphisms, and the target lies in an arbitrary universe.
-/

universe w

open CategoryTheory Simplicial HigherCat HigherBord

namespace CobordismLurie

/-- **The cobordism hypothesis for a structure group, at any size.** Let `n ≥ 1`, let `C` be a
symmetric monoidal `(∞, n)`-category in a universe `w` with duals in the recursive sense,
`χ : G → O(n)` a continuous homomorphism and `pr : P → X` a principal `G`-bundle with weakly
contractible total space over a CW complex, with a map `φ` over `X` to the frames of a bundle `E`
of rank `n` with inner product, equivariant along `χ`.

* A symmetric monoidal `(∞, n)`-category can be built from the lifted fibrewise bounded
  `(X, E)`-bordisms by a map `k` that is a completion.
* The space `F` of lifted fibrewise bounded framed theories is a Kan complex, and evaluation at
  the framed point is a weak homotopy equivalence from it to the objects of `C`.
* Equivariant maps `u` from `EG` to the singular complex of `P` exist.
* For every such completion `k : A → B` the functors `B → C` form a complete n-fold Segal space
  that is an `∞`-groupoid; for every `u` restriction along `k` and along the frames, pullback
  along `φ` and precomposition with `u` give a weak homotopy equivalence to the homotopy fixed
  points of `G` on `F`; any two choices of `u` give homotopic maps.

Catalogue: qt-thm-w-lurie-final-structure-group

See more: lurie-classification-tft-cobordism-hypothesis p.47
See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: bordisms are those of Calaque and Scheimbauer, bounded member by member, in place of cut points; X, E, G, P are small and lifted to w, the universe of C; an ∞-groupoid is an essentially constant complete n-fold Segal space; the action on P is continuous; homotopic means by one simplicial homotopy. -/
theorem structureGroup_cobordism_hypothesis_any_universe (n : ℕ) (hn : 1 ≤ n)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDualsRec C hC)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    {X P : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    (pr : P → X) (φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace)
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    letI := liftedFibCompHom C χ
    (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
        (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B),
        IsCompletionOfGamma k ∧ IsSymmetricMonoidalComplete B) ∧
      (SSet.KanComplex (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core ∧
        IsWeakEquivalence (liftedEvalFibPoint n C)) ∧
      Nonempty ((homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))) _⦋0⦌) ∧
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
        (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B)
        (hk : IsCompletionOfGamma k), IsSymmetricMonoidalComplete B →
          IsCompleteNFoldSegal (symmMonoidalFun B C) ∧
            IsEssentiallyConstant (symmMonoidalFun B C) ∧
            (∀ u, IsWeakEquivalence (liftedTheoriesToFixedPointsAlong E k (Or.inl hk) C χ hφ ≫
              pullbackToUniversalSpace u _)) ∧
            ∀ u u', Nonempty (SSet.Homotopy
              (liftedTheoriesToFixedPointsAlong E k (Or.inl hk) C χ hφ ≫
                pullbackToUniversalSpace u _)
              (liftedTheoriesToFixedPointsAlong E k (Or.inl hk) C χ hφ ≫
                pullbackToUniversalSpace u' _)) :=
  sorry

end CobordismLurie
