import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CoverPoints

/-!
# Coloured curves in targets whose objects have duals

Theories of coloured curves, read in two directions, only see the truncation of the target: its
objects, its 1-morphisms and their invertible higher morphisms.  So where the evaluations of
dimension one are weak equivalences it is enough that every object of the truncation has a dual;
the 1-morphisms of the target need no adjoints.

## Main results

* `CobordismProgram.Noncompact.isWeakEquivalence_precomp_colourPoints`
* `CobordismProgram.Noncompact.isWeakEquivalence_precomp_pointAt`
* `CobordismProgram.Noncompact.isWeakEquivalence_precomp_fieldPointAt`,
  `CobordismProgram.Noncompact.isWeakEquivalence_precomp_negPointAt`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
  HigherBord Canon.Bordism Set
open scoped SSet.modelCategoryQuillen
open CobordismLow CobordismLow.Slices

noncomputable section

namespace CobordismProgram.Noncompact

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

variable (X : Type) [TopologicalSpace X] {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Theories of framed curves with colours, read in two directions, are families of objects
over the simplices of the colours**, for targets with duals. -/
theorem isWeakEquivalence_precomp_colourPoints (hC : IsSymmetricMonoidalComplete C)
    (hD' : HasDuals (C ⋙ NUpleSimplicialSpace.truncation 1 1)) :
    Canon.IsWeakEquivalence (Canon.mapSpace.precomp (colourPoints X) (Local.model C)) := by
  have hfib := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have := isIso_tensorColours X
  have hT := isSymmetricMonoidalComplete_truncation hC
  rw [colourPoints, Functor.whiskerLeft_comp, Canon.mapSpace.precomp_comp]
  have hpoints := isWeakEquivalence_precomp_curvePoints hT hD'
  rw [← Bridge.isWeakEquivalence_iff, Bridge.precomp_eq,
    Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _),
    Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)] at hpoints
  exact (isWeakEquivalence_precomp_forgetLast
      (Local.isLocal_of_isIso (tensorColours X)) hC).comp
    (MappingTensor.isWeakEquivalence_precomp_tensorRight hfib
      (isWeakEquivalence_precomp_forgetLast_of hC hpoints) _)

variable {X} 

/-- **Over contractible colours theories of coloured curves are objects**, by evaluation at any
coloured point, for targets whose objects have duals. -/
theorem isWeakEquivalence_precomp_pointAt [ContractibleSpace X] (hC : IsSymmetricMonoidalComplete C)
    (hT' : HasDuals (C ⋙ NUpleSimplicialSpace.truncation 1 1)) (x : X) :
    Canon.IsWeakEquivalence (Canon.mapSpace.precomp (pointAt x) (Local.model C)) := by
  have hfib := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have hp := isIso_pointCurves
  have hpc : Canon.mapSpace.precomp (pointColours X) (Local.model C) =
      Canon.mapSpace.precomp (colourPoints X) (Local.model C) ≫
        Canon.mapSpace.precomp (Functor.whiskerRight pointCurves (tensorRight (extComplex X)))
          (Local.model C) :=
    Canon.mapSpace.precomp_comp _ _ _
  rw [← colourSection_pointColours, Canon.mapSpace.precomp_comp, hpc]
  exact ((isWeakEquivalence_precomp_colourPoints X hC hT').comp
    ((Local.isLocal_of_isIso _).isWeakEquivalence
      (Local.isTarget_of_isSymmetricMonoidalComplete hC))).comp
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise (isWeakEquivalence_colourSection x) hfib)

/-- **Evaluation at a positive point is a weak equivalence over contractible colours.** -/
theorem isWeakEquivalence_precomp_fieldPointAt [T1Space X] [ContractibleSpace X]
    (hC : IsSymmetricMonoidalComplete C) (hT' : HasDuals (C ⋙ NUpleSimplicialSpace.truncation 1 1))
    (x : X) :
    Canon.IsWeakEquivalence (Canon.mapSpace.precomp (fieldPointAt x) (Local.model C)) := by
  rw [fieldPointAt, Canon.mapSpace.precomp_comp]
  exact (isWeakEquivalence_precomp_toFields hC).comp (isWeakEquivalence_precomp_pointAt hC hT' x)

/-- **Evaluation at a negative point is a weak equivalence over contractible colours.** -/
theorem isWeakEquivalence_precomp_negPointAt [T1Space X] [ContractibleSpace X]
    (hC : IsSymmetricMonoidalComplete C) (hT' : HasDuals (C ⋙ NUpleSimplicialSpace.truncation 1 1))
    (x : X) :
    Canon.IsWeakEquivalence (Canon.mapSpace.precomp (negPointAt x) (Local.model C)) := by
  have : IsIso (reverseFrames X) :=
    ⟨reverseFrames X, reverseFrames_reverseFrames, reverseFrames_reverseFrames⟩
  rw [negPointAt, Canon.mapSpace.precomp_comp]
  exact ((Local.isLocal_of_isIso
    (Functor.whiskerLeft forgetLast (reverseFrames X))).isWeakEquivalence
      (Local.isTarget_of_isSymmetricMonoidalComplete hC)).comp
    (isWeakEquivalence_precomp_fieldPointAt hC hT' x)


end CobordismProgram.Noncompact
