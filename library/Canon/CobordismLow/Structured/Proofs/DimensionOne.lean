import Canon.CobordismLow.GeneralFormOne.Proofs
import Canon.CobordismLow.Structured.Proofs

/-!
# The cobordism hypothesis for `(X, ζ)`-manifolds in dimension one: proof

The framed theorem holds in dimension one, and it implies the theorem for manifolds with
`(X, ζ)`-structure in every dimension.

## Main results

* `CobordismLow.structured_cobordism_hypothesis_dimension_one_proved`: the theorem.
-/

open CategoryTheory Simplicial HigherCat HigherBord

namespace CobordismLow

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The cobordism hypothesis for `(X, ζ)`-manifolds in dimension one.**

Route: Lurie deduces the theorem from the framed one by decomposing `X` into pieces, an excision
that he does not prove directly.  Here it is deduced in the same way: the framed theorem in
dimension one is `cobordism_hypothesis_framed_general_form_one_proved`, and
`framed_implies_structured_cobordism_hypothesis_proved` at `n = 1` gives from it that restriction
along the frames is an equivalence and that the structured theories form an `∞`-groupoid.
Departure: the excision is proved directly, as said at that theorem. -/
theorem structured_cobordism_hypothesis_dimension_one_proved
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
  have F : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1, IsSymmetricMonoidalComplete D →
      HasDuals D → IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma 1 1) D) ∧
        IsWeakEquivalence (PBordFrGamma.evalPoint 1 D) :=
    fun D hD hDd => (cobordism_hypothesis_framed_general_form_one_proved D hD).2 hDd
  ⟨(F C hC hd).2, framed_implies_structured_cobordism_hypothesis_proved 1 F C hC hd E⟩

end CobordismLow
