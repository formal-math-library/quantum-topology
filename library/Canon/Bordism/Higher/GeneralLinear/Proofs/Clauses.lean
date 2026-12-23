import Canon.CobordismLow.Structured.Proofs
import Canon.Lemmas.Bordism.Higher.FrameRestriction

/-!
# The cobordism hypothesis for the general linear group: the clauses on field theories

The value of the restriction along the frames at a constant frame is the value at the point with
the structure of that frame, and the clauses on evaluation follow from the framed cobordism
hypothesis.

## Main results

* `CobordismGeneral.evalPoint_evalFrames`: the value at a constant frame.
* `CobordismGeneral.evaluation_clauses_of_framed`: the clauses on evaluation.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord

namespace CobordismGeneral

variable {n : ℕ}

variable {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The restriction of a simplex of field theories at a constant frame takes at the point its
value at the point with the structure of that frame. -/
theorem evalPoint_evalFrames (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (x : X)
    (b : OrthonormalBasis (Fin n) ℝ (E x)) (k : SimplexCategoryᵒᵖ)
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.obj k) :
    (PBordFrGamma.evalPoint n C).app k
        (((PBordStrGamma.evalFrames n E C).app k T).1.app k (𝟙 k)
          (ContinuousMap.const _ (Bundle.TotalSpace.mk x b :
            (Bundle.orthonormalFrameBundle n E).TotalSpace))) =
      (PBordStrGamma.evalPoint x b C).app k T := by
  let s : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Bundle.orthonormalFrameBundle n E).TotalSpace) _⦋0⦌ :=
    ContinuousMap.const _ (Bundle.TotalSpace.mk x b)
  have hβ : (SSet.yonedaEquiv.symm
      ((ContinuousMap.const _ (Bundle.TotalSpace.mk x b) :
        C(ExtSimplex k.unop.len, (Bundle.orthonormalFrameBundle n E).TotalSpace)) :
        (ContinuousMap.yonedaPresheaf extSimplexTop
          (Bundle.orthonormalFrameBundle n E).TotalSpace).obj k) :
      SSet.stdSimplex.obj k.unop ⟶ _) = SSet.const s := by
    apply SSet.yonedaEquiv.injective
    exact (Equiv.apply_symm_apply _ _).trans rfl
  change (symmMonoidalFun.evalObj C (PBordFrGamma.point n)).app k
    ((symmMonoidalFun.pair (PBordFrGamma.frame E) (fun m _ _ g => PBordFrGamma.frame_map m g)
      (fun _ _ f K => PBordFrGamma.frame_app f K) C).app k
    ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.map (𝟙 k) T,
      _)) = (symmMonoidalFun.evalObj C (PBordStrGamma.point x b)).app k T
  rw [Functor.map_id_apply, symmMonoidalFun.evalObj_eq, symmMonoidalFun.evalObj_eq]
  refine congrArg SSet.yonedaEquiv ?_
  refine (congrArg (fun β => CoherentFamily.evalAt _ _ (CoherentFamily.pair _ β T.1)) hβ).trans ?_
  refine (CoherentFamily.evalAt_pair_const _ s _ _ T.1).trans ?_
  exact congrArg (fun p => CoherentFamily.evalAt _ p T.1)
    (Prod.ext (StableStrTuple.frame_point (Bundle.TotalSpace.mk x b)) rfl)

/-- **The clauses on evaluation follow from the framed cobordism hypothesis.** -/
theorem evaluation_clauses_of_framed
    (hframed : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete D →
      HasDuals D → IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma n n) D) ∧
        IsWeakEquivalence (PBordFrGamma.evalPoint n D))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) [T2Space X] [Topology.CWComplex (Set.univ : Set X)] :
    IsWeakEquivalence (PBordFrGamma.evalPoint n C) ∧
      IsEssentiallyConstant (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) ∧
      IsWeakEquivalence (PBordStrGamma.evalFrames n E C) :=
  ⟨(hframed C hC hd).2,
    CobordismLow.framed_implies_structured_cobordism_hypothesis_proved n hframed C hC hd E⟩

end CobordismGeneral
