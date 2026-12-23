import Canon.CobordismLurie.LiftedTangential.Proofs.Bordisms
import Canon.CobordismLurie.LiftedTangential.Proofs.EvalFrames
import Canon.CobordismLurie.LiftedTangential.Proofs.Mapping
import Canon.CobordismLurie.LiftedTangential.Proofs.Theories
import Canon.CobordismLurie.LiftedTangential.Statements
import Canon.CobordismLurie.LiftedTopologicalEquivariant.Proofs.SingularComparison
import Canon.CobordismLurie.LiftedTopologicalEquivariant.Proofs.SpaceModel.Zigzag
import Canon.CobordismLurie.RecursiveAdjoints.Proofs.Recursive

/-!
# Proof of the cobordism hypothesis for manifolds with tangential structure, in any universe

The theorem has three parts, proved one by one for a target whose duals are given by recursion:
the framed theories are the objects of the target, the `(X, E)`-theories are the equivariant maps
from the frames to the framed theories, and a space with an action of `O(n)` can stand for the
framed theories. Nothing is assumed about the dimension `n`.

## Main results

* `CobordismLurie.LiftedTangential.framedTheories`
* `CobordismLurie.LiftedTangential.structuredTheories`
* `CobordismLurie.LiftedTangential.equivariantMaps`
* `CobordismLurie.tangential_cobordism_hypothesis_any_universe_proved`
-/

universe w

open CategoryTheory Simplicial HigherCat HigherBord

namespace CobordismLurie

-- The instances that the statement elaborates to; other imports would pick equal ones.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver RCLike.instContinuousStar

namespace LiftedTangential

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- The framed theories with values in a target with duals form a Kan complex, and evaluation at
the framed point identifies them with the objects of the target. -/
theorem framedTheories (hC : IsSymmetricMonoidalComplete C) (hd : HasDualsRec C hC) :
    SSet.KanComplex (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core ∧
      IsWeakEquivalence (liftedEvalFibPoint n C) :=
  ⟨kanComplex_core_symmMonoidalFun _ hC,
    isWeakEquivalence_liftedEvalFibPoint hC ((hasDuals_iff_hasDualsRec' hC).2 hd)⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The theories on a completion of the `(X, E)`-bordisms with values in a target with duals form
an `∞`-groupoid, and restriction to the frames identifies them with equivariant maps. -/
theorem structuredTheories (hC : IsSymmetricMonoidalComplete C) (hd : HasDualsRec C hC)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    {k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B}
    (hk : IsCompletionOfGamma k) :
    IsCompleteNFoldSegal (symmMonoidalFun B C) ∧ IsEssentiallyConstant (symmMonoidalFun B C) ∧
      IsWeakEquivalence (liftedEvalFramesAlong n E k (Or.inl hk) C) := by
  replace hd := (hasDuals_iff_hasDualsRec' hC).2 hd
  rw [← and_assoc]
  exact ⟨Completion.isCompleteNFoldSegal_and_isEssentiallyConstant hk hC
      (isEssentiallyConstant_fibStructuredTheories E hC hd),
    isWeakEquivalence_liftedEvalFramesAlong E hk hC hd⟩

/-- A zigzag of equivariant weak equivalences between the singular complex of a space `Y` and a
simplicial set `F` changes neither the equivariant maps out of the frames nor their passage from
spaces to simplicial sets: the frames are free, and a principal bundle over a CW complex. -/
theorem equivariantMaps {Y : Type w} [TopologicalSpace Y]
    [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) Y]
    [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) Y]
    {F : Mod SSet.{w} (liftSSet.{w}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))}
    (z : EquivariantZigzag
      (liftSSet.{w}
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
      { X := ContinuousMap.yonedaPresheaf extSimplexTop Y } F) :
    z.InducesWeakEquivalences (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
        (Bundle.orthonormalFrameBundle n E).TotalSpace)) ∧
      IsWeakEquivalence (liftedSingularEquivariantMap (Matrix.orthogonalGroup (Fin n) ℝ)
        (Bundle.orthonormalFrameBundle n E).TotalSpace Y) :=
  ⟨inducesWeakEquivalences_of_free (isLevelwiseFree_frames E) z,
    TopEq.isWeakEquivalence_liftedSingularEquivariantMap
      (Bundle.orthonormalFrameBundle n E).isPrincipalBundle Y⟩

end LiftedTangential

/-- **The cobordism hypothesis for manifolds with an `(X, E)`-structure, at any size.**

Route: Lurie's Theorem 2.4.18, which he deduces from 2.4.6, is the library's form for small
targets, `CobordismLow.framed_implies_structured_cobordism_hypothesis_proved`; it reaches a target
of any size by `AnyUniverse.isWeakEquivalence_liftedEvalFrames`, and completions of the fibrewise
bounded bordisms by `LiftedTangential.structuredTheories`. Such completions exist by
`LiftedTangential.exists_completion_pBordStrFibGamma`. The objects of the target are the framed
theories (Corollary 2.4.10, from 2.4.6) by `LiftedTangential.framedTheories`. Departures: targets
of any size are reduced to small ones by `AnyUniverse.exists_small_piece`; bordisms bounded member
by member are compared with uniformly bounded ones by `isWeakEquivalence_toFib_proved`, and duals
by recursion with the library's by `hasDuals_iff_hasDualsRec'`; the passage from spaces with an
action of `O(n)` to simplicial sets, on which he is silent, is
`SpaceModel.exists_equivariantZigzag` and `LiftedTangential.equivariantMaps`. -/
theorem tangential_cobordism_hypothesis_any_universe_proved (n : ℕ)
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
  ⟨LiftedTangential.exists_completion_pBordStrFibGamma E, LiftedTangential.framedTheories hC hd,
    fun _ _ hk _ => LiftedTangential.structuredTheories E hC hd hk,
    haveI := (LiftedTangential.framedTheories hC hd).1
    SpaceModel.exists_equivariantZigzag (Matrix.orthogonalGroup (Fin n) ℝ) _,
    fun _ _ _ _ => LiftedTangential.equivariantMaps E⟩

end CobordismLurie
