import Canon.Bordism.Higher.GeneralLinear.Proofs.Clauses
import Canon.Bordism.Higher.GeneralLinear.Proofs.OrthogonalGroup
import Canon.Lemmas.CobordismGeneral.GeneralLinear.PointSpace
import Canon.Lemmas.CobordismGeneral.GeneralLinear.ShapeComparison

/-!
# The form for the general linear group from the framed cobordism hypothesis

The singular frames map to the shape of the structures: a frame goes to the constant chain at the
point on its constant structure, paired with a semilinear map to the universal space. This map is
a weak equivalence, on simplices and on orbits, so the statement follows from the framed
cobordism hypothesis.

## Main results

* `CobordismGeneral.generalLinearForm_of_framed`: the statement from the framed cobordism
  hypothesis.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Limits

namespace CobordismGeneral

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- **The cobordism hypothesis for the general linear group follows from the framed one.** -/
theorem generalLinearForm_of_framed [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (hframed : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete D →
      HasDuals D → IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma n n) D) ∧
        IsWeakEquivalence (PBordFrGamma.evalPoint n D))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) :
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
            (symmMonoidalFun (PBordFrGamma n n) C).core := by
  obtain ⟨hev, hconst, hfr⟩ := evaluation_clauses_of_framed (E := E) hframed C hC hd
  obtain ⟨e, hq, hm, horb⟩ := exists_frameShape_orbit (n := n) (E := E)
  obtain ⟨hp, hq'⟩ := isEquivariantWeakEquivalence_frameShapeSpan e (isWeakEquivalence_frameShape e)
  exact ⟨isWeakEquivalence_orthogonalToGL n,
    PBordFrGamma.scalarRestriction_orthogonalToGL n C, hev, hconst, hfr, evalPoint_evalFrames C,
    isWeakEquivalence_evalShape e hq horb C hC hfr, hp, hq', evalShape_comp_frameShapeSpan C⟩

end CobordismGeneral
