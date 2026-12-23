import Canon.FurtherTheorems.TangleHypothesis.Proofs.ConstantTargets
import Canon.FurtherTheorems.TangleHypothesis.Proofs.PositiveCodimension

/-!
# Monoidal functors out of tangles form an `∞`-groupoid

In positive codimension this holds for every target with adjoints.  In codimension zero it holds for
the targets that are `∞`-groupoids themselves.

## Main results

* `FurtherTheorems.TangleHypothesis.isEssentiallyConstant_monoidalFun_of_isEssentiallyConstant`
* `FurtherTheorems.TangleHypothesis.isEssentiallyConstant_monoidalFun`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace FurtherTheorems.TangleHypothesis

open Canon TangleGeneral HigherCat HigherTangle
open Canon.MultiSimplicialSpace

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {m k : ℕ}

/-- All edges of the replacement of an essentially constant space are invertible. -/
theorem isInvertibleEdge_replacementEnd {C : NUpleSimplicialSpace.{0} (m + k)}
    (h : HigherCat.IsEssentiallyConstant C) (x : C.Obj) (i : Fin (m + k)) (l : MultiSimplex (m + k))
    (f) : ((replacementEnd x).direction i l).IsInvertibleEdge f := by
  let η := toReplacement C x
  let g := (directionFunctor i l).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
  have hg : Canon.IsWeakEquivalence ((replacementEnd x).map g.op) := by
    refine (canon_isWeakEquivalence_comp_iff_right
      (isLevelwiseWeakEquivalence_toReplacement C x _)).1 ?_
    rw [← (toReplacement C x).naturality]
    exact canon_isWeakEquivalence_comp ((Bridge.isWeakEquivalence_iff _).2
      (h.isWeakEquivalence_map_op g)) (isLevelwiseWeakEquivalence_toReplacement C x _)
  obtain ⟨c, hc⟩ := (canon_bijective_mapπ₀ hg).2 (SSet.π₀.mk f)
  obtain ⟨z, rfl⟩ := c.mk_surjective
  exact CobordismProgram.Powers.isInvertibleEdge_of_π₀_eq_degeneracy (z := z)
    ((SSet.mapπ₀_mk _ _).symm.trans hc)

/-- **Monoidal functors to an `∞`-groupoid form an `∞`-groupoid**, in every codimension. -/
theorem isEssentiallyConstant_monoidalFun_of_isEssentiallyConstant
    {C : NUpleSimplicialSpace.{0} (m + k)} (hT : IsTangleTarget m C)
    (h : HigherCat.IsEssentiallyConstant C) (x : C.Obj) :
    HigherCat.IsEssentiallyConstant (Tang.monoidalFun m k (pointedDiagram C x)) := by
  cases k with
  | zero => exact isEssentiallyConstant_of_isEmpty _
  | succ N =>
    have hR := isInjectivelyFibrant_replacement x fun d => hT.kanComplex d.unop
    have hZ := isInjectivelyFibrant_replacementEnd x hT
    have hC := fun (i : Fin (N + 1)) =>
      HigherFusion.Condensation.isCompleteSegalSpace_direction_exponential hZ
        (isCompleteSegalSpace_direction_replacementEnd x hT i)
    have hX := fun X κ => isWeakEquivalence_precomp_tailCell (X := X) hZ (fun i => hC i X)
      (fun l _ => isInvertibleEdge_direction_diagramExp hZ (hC 0)
        (isInvertibleEdge_replacementEnd h x _) X l) κ
    exact isEssentiallyConstant_monoidalFun_of_precomp _ fun κ =>
      isWeakEquivalence_precomp_whiskerLeft_snd _ _ hR
        (Values.isWeakEquivalence_precomp_of_contractible (isInjectivelyFibrant_sectR hR 0)
          (isWeakEquivalence_toUnit_replacement_zero x) _) (hX _ κ) (hX _ κ)

/-- **Monoidal functors out of tangles form an `∞`-groupoid**, in codimension zero when the target
is one. -/
theorem isEssentiallyConstant_monoidalFun {C : NUpleSimplicialSpace.{0} (m + k)}
    (hC : IsKMonoidal m 0 C) (hA : HigherCat.HasAdjoints C) (x : C.Obj)
    (h : 0 < m ∨ HigherCat.IsEssentiallyConstant C) :
    HigherCat.IsEssentiallyConstant (Tang.monoidalFun m k (pointedDiagram C x)) :=
  h.elim (fun hm => isEssentiallyConstant_monoidalFun_of_pos hm hC hA x) fun h =>
    isEssentiallyConstant_monoidalFun_of_isEssentiallyConstant
      (isTangleTarget_of_hasAdjoints hC hA) h x

end FurtherTheorems.TangleHypothesis
