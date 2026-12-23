/-
States of disjoint unions under a monoidal translation.
-/
import Canon.Bridge.Proofs.CGP.State.Functor.Degree
import Canon.Bridge.Proofs.CGP.State.Product.InducedMap
import Canon.Bridge.Proofs.CGP.State.RelabelProduct
import Canon.Bridge.Proofs.CGP.State.UnionMap

/-!
# States of disjoint unions

A translation that keeps disjoint unions sends the state of a union of two fillings to the union
of their states, read through the relabelling of the surfaces.  So the disjoint union map of
vector spaces exists and is the product of classes of states.

## Main results

* `CGP.IsMonoidalTranslation.isDiffeomorphic_state_sum`.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon.DecoratedCobordism (isDiffeomorphic_refl isDiffeomorphic_relabelIn_changeEmptyIn
  isDiffeomorphic_relabelIn_relabel isDiffeomorphic_relabelIn_relabelIn
  isDiffeomorphic_relabelIn_congr isDiffeomorphic_disjointSum_relabelIn
  isDiffeomorphic_relabel_symm isDisjointUnion_disjointSum)
open Canon.DecoratedSurface (Relabelling)

namespace CGP.IsMonoidalTranslation

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]
  {F : ∀ ⦃S T : DecoratedSurface r⦄, DecoratedCobordism S T →
    Canon.DecoratedCobordism S.toOther T.toOther} (hF : IsMonoidalTranslation F)
  {S T : DecoratedSurface r}

include hF in
/-- The state of a union of fillings is the union of their states, relabelled. -/
theorem isDiffeomorphic_state_sum (E E' : DecoratedSurface r) [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] (M : DecoratedCobordism E S) (M' : DecoratedCobordism E' T)
    (X : DecoratedCobordism (E.sum E') (S.sum T)) (hX : M.IsDisjointUnion M' X)
    (U) (hU : Canon.DecoratedCobordism.IsDisjointUnion (Translation.state F M)
      (Translation.state F M') U) :
    (Translation.state F X).IsDiffeomorphic
      ((U.changeEmptyIn (B := Canon.DecoratedSurface.empty r)).relabel
        (S.toOtherSum T).symm) := by
  have : IsEmpty (E.sum E').surface.carrier :=
    inferInstanceAs (IsEmpty (E.surface.carrier ⊕ E'.surface.carrier))
  have : IsEmpty (E.toOther.disjointUnion E'.toOther).surface.carrier :=
    inferInstanceAs (IsEmpty (E.surface.carrier ⊕ E'.surface.carrier))
  let L₀ := (E.sum E').toOtherEmpty.symm
  let L₁ := E.toOtherEmpty.symm
  let L₂ := E'.toOtherEmpty.symm
  let D : Relabelling (Canon.DecoratedSurface.empty r)
      ((Canon.DecoratedSurface.empty r).disjointUnion (Canon.DecoratedSurface.empty r)) :=
    Relabelling.ofIsEmpty Canon.emptySplit Canon.isOrientationPreserving_emptySplit
  have e₁ : ((Translation.state F X).relabel (S.toOtherSum T)).IsDiffeomorphic
      (((F M).disjointSum (F M')).relabelIn (L₀.trans (E.toOtherSum E'))) :=
    (((isDiffeomorphic_relabelIn_changeEmptyIn (F X) L₀).symm.relabel _).trans
      (isDiffeomorphic_relabelIn_relabel (F X) L₀ (S.toOtherSum T))).trans
      (((hF.union hX).relabelIn L₀).trans (isDiffeomorphic_relabelIn_relabelIn _ _ _))
  have e₂ : U.IsDiffeomorphic (((F M).disjointSum (F M')).relabelIn (L₁.sum L₂)) :=
    (hU.isDiffeomorphic_disjointSum.trans
      (((isDiffeomorphic_relabelIn_changeEmptyIn (F M) L₁).symm).disjointSum
        (isDiffeomorphic_relabelIn_changeEmptyIn (F M') L₂).symm)).trans
      (isDiffeomorphic_disjointSum_relabelIn _ _ _ _)
  have e₃ : (U.changeEmptyIn (B := Canon.DecoratedSurface.empty r)).IsDiffeomorphic
      (((F M).disjointSum (F M')).relabelIn (L₀.trans (E.toOtherSum E'))) :=
    ((isDiffeomorphic_relabelIn_changeEmptyIn U D).symm.trans (e₂.relabelIn D)).trans
      ((isDiffeomorphic_relabelIn_relabelIn _ _ _).trans
        (isDiffeomorphic_relabelIn_congr _ fun x => isEmptyElim x))
  exact (isDiffeomorphic_relabel_symm _ (S.toOtherSum T)).trans
    ((e₁.trans e₃.symm).relabel _)

end CGP.IsMonoidalTranslation

end
