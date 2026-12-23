import Canon.Lemmas.DerivedGeometry.DGModule.TensorFamily
import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.LinePairs
import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.PlanePairs

/-!
# The members of a pair of lines and its product

The lines of the first and of the second coordinate of the plane, and those of the sum of the
coordinates, are the products of the pairs of lines along the two projections of positions and along
their fold.

## Main results

* `LanglandsStatement.PlanePoint.toLines_rho_zero`, `toLines_rho_one`, `toLines_fold`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory SSet
open DerivedGeometry CommDGAlgCat CoherentNerve InfinityCat

namespace LanglandsStatement.PlanePoint

variable {k : Type u} [CommRing k]

/-- The first lines of the pairs. -/
theorem toLines_rho_zero : toLines (k := k) (FinPtd.rho.{u} 2 0) =
    (toLeft k).comp SSet ((CyclePoint.toFrames k).comp SSet (Frame.inclusion k PUnit.{u + 1})) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun X Y => (Category.comp_id _).trans ?_
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun q => ?_)
  refine Eq.trans ?_ (CyclePoint.inclusion_frameSimplex q.1.1).symm
  refine lineSimplex_congr rfl rfl (funext fun l => ?_)
  exact (congrArg (fun s => ∏ j ∈ s, values q j) (fibre_rho.{u} 2 0 l)).trans
    (Finset.prod_singleton _ _)

/-- The second lines of the pairs. -/
theorem toLines_rho_one : toLines (k := k) (FinPtd.rho.{u} 2 1) =
    (toRight k).comp SSet ((CyclePoint.toFrames k).comp SSet (Frame.inclusion k PUnit.{u + 1})) :=
      by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun X Y => (Category.comp_id _).trans ?_
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun q => ?_)
  refine Eq.trans ?_ (CyclePoint.inclusion_frameSimplex q.1.2).symm
  refine lineSimplex_congr (Subtype.ext (congrArg Subtype.val q.2)) rfl (funext fun l => ?_)
  exact (congrArg (fun s => ∏ j ∈ s, values q j) (fibre_rho.{u} 2 1 l)).trans
    (Finset.prod_singleton _ _)

/-- The products of the pairs of lines. -/
theorem toLines_fold : toLines (k := k) (FinPtd.fold.{u} 2) =
    (toSum k).comp SSet ((CyclePoint.toFrames k).comp SSet (Frame.inclusion k PUnit.{u + 1})) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun X Y => (Category.comp_id _).trans ?_
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun q => ?_)
  refine Eq.trans ?_ (CyclePoint.inclusion_frameSimplex (sumPath q)).symm
  refine lineSimplex_congr rfl rfl (funext fun l => ?_)
  refine (congrArg (fun s => ∏ j ∈ s, values q j) (fibre_fold.{u} 2 l)).trans
    ((Fin.prod_univ_two _).trans (Subtype.ext ?_))
  exact (Polynomial.eval₂_mul_noncomm _ _ fun _ => Commute.one_right _).symm

end LanglandsStatement.PlanePoint
