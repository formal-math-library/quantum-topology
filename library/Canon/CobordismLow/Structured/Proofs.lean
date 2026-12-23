import Canon.CobordismLow.Structured.Proofs.Assembly.Restriction
import Canon.CobordismLow.Structured.Proofs.Mapping.Cells
import Canon.CobordismLow.Structured.Proofs.Tower.RobustAll
import Canon.CobordismLow.Structured.Statements

/-!
# The framed cobordism hypothesis implies the form for structured manifolds: proof

Orbits of framed bordisms and frames map locally to the bordisms with structure.  This is proved
over finite subcomplexes by gluing, deformation and excision, and then over the whole complex.

## Main results

* `CobordismLow.framed_implies_structured_cobordism_hypothesis_proved`: the theorem.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

namespace CobordismLow

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The framed cobordism hypothesis implies the `(X, ζ)` form.**

Route: Lurie reduces to a point by preservation of homotopy colimits in the base on both sides.
For bordisms he obtains this from his inductive description of structured bordisms by Theorem
3.1.8; that theorem is not used here, a departure: the excision is proved directly, as
`isLocal_valuesOver_cover_le` from `Tower.isLocal_stageTowerι`, by cutting families in each
direction (`Stage.isLocal_le_stageTower`) after moving them to general position
(`Generic.exists_thinning_of_keep`, `Tower.exists_trim_mem_stageTower_point`).  The same property
of the equivariant maps out of frames is `isLocal_pointOrbitsOver_cover` and
`isLocal_pointOrbitsOver_exhaust`.  The case of a point, for which he quotes the framed theorem,
needs only the free orbit of frames: `isLocal_overMap_of_contractible`.  His presentation of a CW
complex as a colimit of points is `isLocal_frameFieldMap_of_excision`, an induction over finite
subcomplexes and then exhaustion.  Hence restriction is a weak equivalence into every complete
target; duals and the framed hypothesis enter only for the `∞`-groupoid, through
`isEssentiallyConstant_structured_of_isLocal`. -/
theorem framed_implies_structured_cobordism_hypothesis_proved (n : ℕ)
    (hframed : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete D →
      HasDuals D → IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma n n) D) ∧
        IsWeakEquivalence (PBordFrGamma.evalPoint n D))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    IsEssentiallyConstant (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) ∧
      IsWeakEquivalence (PBordStrGamma.evalFrames n E C) := by
  have hloc : Local.IsLocal (frameOrbitsToBord (n := n) E) :=
    isLocal_frameOrbitsToBord_of_top E fun T U V hU hV hT =>
      Tower.isLocal_stageTowerι_of_isOpen (fun i => isOpen_coverValues _ _ hU hV i)
        fun σ p => exists_coverValues _ _ hT
          ((σ.str : Canon.Bordism.TangentField _ σ.family.total).isAdmissible p).2
  exact ⟨isEssentiallyConstant_structured_of_isLocal E hloc hC (hframed C hC hd).1,
    isWeakEquivalence_evalFrames_of_isLocal E C hloc hC⟩

end CobordismLow
