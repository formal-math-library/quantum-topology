import Canon.HigherFusion.Condensation.Proofs.Fibration.InnerPowers
import Canon.HigherFusion.Condensation.Proofs.Fibration.RelativeExponential
import Canon.HigherFusion.Condensation.Proofs.Presheaves.EnrichmentSegal

/-!
# The morphisms of a family over a base are injectively fibrant

The morphisms from `x` to `y` are the fibre, over the projection of `x`, of composition with the
structure map of `y` on the values with first index the point of exponentials. These values are a
right adjoint whose left adjoint keeps monomorphisms and weak equivalences, so they keep injective
fibrations.

## Main results

* `HigherFusion.Condensation.isInjectivelyFibrant_morphisms`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits

attribute [local instance] Functor.functorCategoryMonoidalClosed

universe u

namespace HigherFusion.Condensation

open Canon Canon.MultiSimplicialSpace

variable {n : ℕ} {B : MultiSimplicialSpace.{u} (n + 1)} {x y : Over B}

/-- **The morphisms into an injective fibration are injectively fibrant.** -/
theorem isInjectivelyFibrant_morphisms (hy : IsInjectiveFibration y.hom) :
    IsInjectivelyFibrant (mapsAlongLevels x y) := by
  let slice : MultiSimplicialSpace.{u} (n + 1) ⥤ MultiSimplicialSpace.{u} n :=
    (Functor.whiskeringLeft _ _ _).obj (zeroFirst n).op
  let e : vertexIndex n ≅ zeroFirst n := NatIso.ofComponents
    (fun _ => Pi.isoMk fun i => eqToIso (by induction i using Fin.cases <;> rfl))
    fun {v v'} f => funext fun i => by
      induction i using Fin.cases with
      | zero => exact (Category.comp_id (𝟙 ⦋0⦌)).trans (Category.id_comp (𝟙 ⦋0⦌)).symm
      | succ j => exact (Category.comp_id (f j)).trans (Category.id_comp (f j)).symm
  let adj : innerConst.{u} n ⊣ slice :=
    ((innerIndexAdjunction n).ofNatIsoRight e).op.whiskerLeft SSet.{u}
  have h : IsPullback (mapsAlongToRow x y)
      (mapsAlongUnit x y : mapsAlongLevels x y ⟶ pointDiagram n)
      (slice.map ((ihom x.left).map y.hom) :
        slice.obj (diagramExp x.left y.left) ⟶ slice.obj (diagramExp x.left B))
      (mapsAlongPoint x) :=
    IsPullback.of_forall_isPullback_app fun k => isPullback_mapsAlongToRow x y k
  exact (((isInjectiveFibration_ihom_map y.hom hy x.left).map_of_adjunction adj).of_isPullback
    h).isInjectivelyFibrant isInjectivelyFibrant_pointDiagram

end HigherFusion.Condensation
