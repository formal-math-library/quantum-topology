import Canon.CobordismGeneral.StructuredTwo.Statements
import Canon.CobordismLow.DimensionTwo.Proofs
import Canon.CobordismLow.Structured.Proofs

/-!
# The cobordism hypothesis for `(X, ζ)`-manifolds in dimension two: proof

The framed theorem holds in dimension two, and in every dimension it implies the theorem for
manifolds with an `(X, ζ)`-structure.

## Main results

* `CobordismGeneral.structured_cobordism_hypothesis_dimension_two_proved`: the theorem.
-/

open CategoryTheory Simplicial HigherCat HigherBord

namespace CobordismGeneral

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The cobordism hypothesis for `(X, ζ)`-manifolds in dimension two.**

Route: Lurie obtains the theorem from the framed one by building `X` out of points, both sides
turning homotopy colimits in `X` into homotopy limits.  The framed theorem (Theorem 2.4.6) at
n = 2 is `CobordismLow.cobordism_hypothesis_framed_dimension_two_proved`, whose second part is the
case of targets with duals, and the passage to a general base is
`CobordismLow.framed_implies_structured_cobordism_hypothesis_proved` at n = 2.  Departure: he
takes the homotopy colimit property of bordisms from Theorem 3.1.8, which is not used; in its
place excision in the base is proved directly, by `CobordismLow.isLocal_valuesOver_cover_le` for
bordisms and `CobordismLow.isLocal_pointOrbitsOver_cover` for maps out of frames, and the case of a
point is `CobordismLow.isLocal_overMap_of_contractible`. -/
theorem structured_cobordism_hypothesis_dimension_two_proved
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
  have F : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2, IsSymmetricMonoidalComplete D →
      HasDuals D → IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma 2 2) D) ∧
        IsWeakEquivalence (PBordFrGamma.evalPoint 2 D) :=
    fun D hD hDd => (CobordismLow.cobordism_hypothesis_framed_dimension_two_proved D hD).2 hDd
  ⟨(F C hC hd).2,
    CobordismLow.framed_implies_structured_cobordism_hypothesis_proved 2 F C hC hd E⟩

end CobordismGeneral
