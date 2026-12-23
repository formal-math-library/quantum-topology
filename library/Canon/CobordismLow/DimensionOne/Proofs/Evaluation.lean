import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Bordism.Higher.PointEvaluation
import Canon.CobordismLow.DimensionOne.Proofs.PointCell
import Canon.Lemmas.HigherCat.CoherentEvalEdge
import Canon.Lemmas.HigherCat.Strictification

/-!
# Evaluation at the point along the models

The space of field theories is that of the coherent transformations out of the continuous open
bordisms, and evaluation at the point becomes evaluation at the positively framed point.

## Main definitions

* `CobordismLow.DimensionOne.coreToContBord`: the first step, the coherent transformations out of
  the diagram of smooth bordisms.

## Main results

* `CobordismLow.DimensionOne.evalAt_eq_of_π₀_mk_eq`: evaluations at two vertices of one component
  are homotopic.
* `CobordismLow.DimensionOne.evalPoint_eq`: evaluation at the point along these models.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord MonoidalCategory
  CartesianMonoidalCategory

namespace CobordismLow.DimensionOne

/-- Evaluations at two vertices of one component are homotopic. -/
theorem evalAt_eq_of_π₀_mk_eq {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{0}} (d : D)
    {x y : F.obj d _⦋0⦌} (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    HomotopyClass.mk (coherentNat.evalAt (G := G) d x) =
      HomotopyClass.mk (coherentNat.evalAt (G := G) d y) :=
  congrArg (SSet.π₀.lift (fun z => HomotopyClass.mk (coherentNat.evalAt (G := G) d z))
    fun a b e => by
      refine (congrArg (fun z => HomotopyClass.mk (coherentNat.evalAt (G := G) d z))
        e.src_eq.symm).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => HomotopyClass.mk (coherentNat.evalAt (G := G) d z))
        e.tgt_eq)
      exact HomotopyClass.mk_eq_of_homotopy (coherentNat.evalAtHomotopy G d e.edge)) h

/-- The diagram of a functor is that of its product with the cell of multi-index `0`. -/
theorem isIso_pointCell_app (F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (d : Index) :
    IsIso ((symmMonoidalFun.pointCell F).app d) := by
  have := isIso_fst_zeroCell (Functor.uncurry.obj F)
  exact IsIso.of_isIso_fac_right (congrArg (fun t : Functor.uncurry.obj F ⟶ Functor.uncurry.obj F =>
    t.app d) (lift_fst (𝟙 _) (symmMonoidalFun.toZeroCell _)))

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)

/-- Field theories as coherent transformations out of the diagram of smooth bordisms. -/
noncomputable def coreToContBord : (symmMonoidalFun (PBordFrGamma 1 1) C).core ⟶
    coherentNat (Functor.uncurry.obj (PBordFrGamma 1 1)) (Functor.uncurry.obj C) :=
  coherentNat.precomp (symmMonoidalFun.pointCell (PBordFrGamma 1 1)) (Functor.uncurry.obj C)

/-- The first step is a weak equivalence. -/
theorem isWeakEquivalence_coreToContBord (hC : IsSymmetricMonoidalComplete C) :
    IsWeakEquivalence (coreToContBord C) :=
  Bridge.isWeakEquivalence_precomp (fun d => have := isIso_pointCell_app (PBordFrGamma 1 1) d
      isWeakEquivalence_of_isIso _) (fun d => (hC.2 d.1).2.1 d.2.unop)

/-- Evaluation at the point is evaluation of coherent transformations at the point. -/
theorem evalPoint_eq :
    PBordFrGamma.evalPoint 1 C = coreToContBord C ≫
      coherentNat.evalAt (F := Functor.uncurry.obj (PBordFrGamma 1 1)) (Index.mk 1 0)
        (PBordFrGamma.point 1) := by
  refine (symmMonoidalFun.evalObj_eq C _).trans (Eq.trans ?_
    (coherentNat.precomp_evalAt (symmMonoidalFun.pointCell (PBordFrGamma 1 1)) (Index.mk 1 0)
      (PBordFrGamma.point 1)).symm)
  rfl

end CobordismLow.DimensionOne
