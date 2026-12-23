/-
The truncated lines and units of the functor of an injectively fibrant diagram are fibrant.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.NaturalJoins
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubLegs

/-!
# Fibrancy of truncated slices

An injectively fibrant diagram on `Γ` times three copies of the simplices restricts to injectively
fibrant diagrams in its middle direction, one for each label and outer length.  So, truncated, its
lines with ends at units and their units are fibrant, and the ends of values of the lines are a Kan
fibration.

## Main results

* `FusionFieldTheory.CosliceTwo.isInjectivelyFibrant_truncatedSlice`: **the slices.**
* `FusionFieldTheory.CosliceTwo.isInjectivelyFibrant_truncatedLines`: the lines.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The indices with a middle entry, the outer ones first. -/
def middleEquivalence :
    (SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) × SimplexCategoryᵒᵖ ≌
      CobordismLow.Powers.Index 3 :=
  CategoryTheory.Equivalence.mk
    { obj := fun p ↦ (p.1.1, op fun i : Fin 3 ↦ match i with
        | 0 => p.1.2.1.unop
        | 1 => p.2.unop
        | 2 => p.1.2.2.unop)
      map := fun u ↦ (u.1.1, Quiver.Hom.op (show _ ⟶ _ from fun i ↦ match i with
        | 0 => u.1.2.1.unop
        | 1 => u.2.unop
        | 2 => u.1.2.2.unop))
      map_id := fun p ↦
        Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl))
      map_comp := fun u v ↦
        Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl)) }
    { obj := fun d ↦ ((d.1, op (d.2.unop 0), op (d.2.unop 2)), op (d.2.unop 1))
      map := fun v ↦ ((v.1, (v.2.unop 0).op, (v.2.unop 2).op), (v.2.unop 1).op)
      map_id := fun d ↦ rfl
      map_comp := fun v w ↦ rfl }
    (NatIso.ofComponents (fun p ↦ Iso.refl _) fun u ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)
    (NatIso.ofComponents (fun d ↦ Iso.prod (Iso.refl _) (Iso.op (Pi.isoMk fun i ↦ match i with
      | 0 => Iso.refl _
      | 1 => Iso.refl _
      | 2 => Iso.refl _))) fun v ↦ Prod.ext ((Category.comp_id _).trans
        (Category.id_comp _).symm) (Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl)))

variable {Z : Canon.GammaSpace.{0} 3} (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ' in
theorem isInjectivelyFibrant_truncatedSlice (m : SegalGamma) (a : SimplexCategory) :
    Canon.IsInjectivelyFibrant (lineLevelFunctor.op ⋙
      (truncated ((HigherCat.Bridge.ofGammaSpace Z).obj m)).curry.obj (op a)) := by
  refine ((((hZ'.comp_equivalence (CobordismLow.Powers.indexEquivalence 3)).comp_equivalence
    middleEquivalence)).sectR (m, op a, op ⦋0⦌)).of_diagramIso ?_
  let e : ∀ n : SimplexCategoryᵒᵖ, (Prod.sectR (m, op a, op ⦋0⦌) SimplexCategoryᵒᵖ ⋙
      middleEquivalence.functor ⋙ (CobordismLow.Powers.indexEquivalence 3).functor).obj n ≅
      (HigherCat.Bridge.toCanonGamma.obj m, op ((appendZeroFunctor 2 1).obj
        ((consFunctor 1).obj (a, lineLevelFunctor.obj n.unop)))) := fun n ↦
    Iso.prod (Iso.refl _) (Iso.op (Pi.isoMk fun i ↦ match i with
      | 0 => Iso.refl _
      | 1 => Iso.refl _
      | 2 => Iso.refl _))
  refine NatIso.ofComponents (fun n ↦ Z.mapIso (e n)) fun {n n'} u ↦ ?_
  refine (Z.map_comp _ _).symm.trans ((congrArg Z.map ?_).trans (Z.map_comp _ _))
  refine Prod.ext ((Category.comp_id _).trans ?_) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  · exact (Category.id_comp _).symm.trans rfl
  · fin_cases i <;> rfl

include hZ' in
/-- The truncated units of lines are fibrant. -/
theorem isInjectivelyFibrant_truncatedUnits (m : SegalGamma) :
    Canon.IsInjectivelyFibrant
      (unitLineDiagram (truncated ((HigherCat.Bridge.ofGammaSpace Z).obj m))) :=
  isInjectivelyFibrant_truncatedSlice hZ' m ⦋1⦌

include hZ' in
/-- The truncated lines with ends at units are fibrant. -/
theorem isInjectivelyFibrant_truncatedLines :
    Canon.IsInjectivelyFibrant (lineDiagram (truncatedMap
      ((HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (1 : ℕ))))) :=
  isInjectivelyFibrant_whiskered_hoPullback lineLevelFunctor.op _ _
    (isInjectivelyFibrant_truncatedSlice hZ' _ ⦋1⦌)
    (isInjectivelyFibrant_whiskered_tensor _ (isInjectivelyFibrant_truncatedSlice hZ' _ ⦋0⦌)
      (isInjectivelyFibrant_truncatedSlice hZ' _ ⦋0⦌))
    (isInjectivelyFibrant_whiskered_tensor _ (isInjectivelyFibrant_truncatedSlice hZ' _ ⦋0⦌)
      (isInjectivelyFibrant_truncatedSlice hZ' _ ⦋0⦌))

include hZ' in
/-- The ends of values of the truncated lines are a Kan fibration. -/
theorem fibration_valueEnds_truncatedLines :
    Fibration (valueEnds (lineDiagram (truncatedMap
      ((HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (1 : ℕ)))))) :=
  fibration_valueEnds (isInjectivelyFibrant_truncatedLines hZ')

end FusionFieldTheory.CosliceTwo
