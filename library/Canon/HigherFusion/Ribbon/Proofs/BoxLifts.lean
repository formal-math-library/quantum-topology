import Canon.HigherFusion.Ribbon.Proofs.BoxDetection
import Canon.Lemmas.HigherFusion.Ribbon.BoxParam

/-!
# Parameters on boxes

Restricted cells are lifts of operators on the parameters among the operators of cells.  So for a
space `Y` indexed by numbers of intervals the pictures into a cell, restricted to boxes, may be
replaced by their singular presheaf: the pictures over families of parameters.

## Main results

* `HigherFusion.hasInvariantLifts_boxParam`
* `HigherFusion.isWeakEquivalence_precomp_boxSingularUnit`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

/-- The inclusion of a restricted cell is a lift among the operators of cells. -/
theorem isParameterLift_restrictOperator (J : BoxCell) {m : SimplexCategory}
    (α : m ⟶ boxParam.obj J) :
    IsParameterLift boxParam α (restrictOperator J.cell α.toOrderHom) (𝟙 m) := by
  refine ⟨Category.id_comp α, fun K f r hr => ?_⟩
  have hp : f.1.1 = α.toOrderHom.comp r.toOrderHom :=
    (congrArg SimplexCategory.Hom.toOrderHom hr).symm
  let g : @Quiver.Hom BoxCell _ K (J.cell.restrictParam α.toOrderHom) :=
    ⟨(r.toOrderHom, f.1.2), fun i j s => by
      have h := f.2 i j s
      have e : ExtSimplex.map f.1.1 s =
          ExtSimplex.map α.toOrderHom (ExtSimplex.map r.toOrderHom s) := by
        rw [hp]
        exact ExtSimplex.map_comp (r.toOrderHom : _ → _) (α.toOrderHom : _ → _) s
      rw [e] at h
      exact h⟩
  refine ⟨g, ⟨Subtype.ext (Prod.ext hp.symm (funext fun i => OrderHom.ext _ _ rfl)),
    (Category.comp_id _).trans (SimplexCategory.Hom.ext _ _ rfl)⟩, ?_⟩
  rintro g' ⟨hg, hr'⟩
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact congrArg SimplexCategory.Hom.toOrderHom ((Category.comp_id _).symm.trans hr')
  · exact funext fun i =>
      OrderHom.ext _ _ (funext fun j => congrArg (fun e => e.1.2 i j) hg)

/-- A space indexed by numbers of intervals, read on boxes, has invariant lifts. -/
theorem hasInvariantLifts_boxParam (Y : NUpleSimplicialSpace.{0} 3) :
    HasInvariantLifts boxParam (BoxCell.toIndex.op ⋙ Y) := fun J m α => by
  refine ⟨J.cell.restrictParam α.toOrderHom, restrictOperator J.cell α.toOrderHom, 𝟙 m,
    isParameterLift_restrictOperator J α, ?_⟩
  refine (Bridge.isWeakEquivalence_iff _).2 ?_
  change HigherCat.IsWeakEquivalence
    (Y.map (𝟙 (op fun i => (⦋J.cell.len i⦌ : SimplexCategory))))
  rw [Y.map_id]
  exact HigherCat.isWeakEquivalence_id _

/-- **On boxes the constant families are inverted by every space indexed by numbers of
intervals.** -/
theorem isWeakEquivalence_precomp_boxSingularUnit {Y : NUpleSimplicialSpace.{0} 3}
    (hY : ∀ k, SSet.KanComplex (Y.obj k)) (F : BoxCellᵒᵖ ⥤ SSet.{0}) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp (singularUnit boxParam F)
      (BoxCell.toIndex.op ⋙ Y)) :=
  isWeakEquivalence_coherentNat_precomp_singularUnit (G := BoxCell.toIndex.op ⋙ Y) (fun _ => hY _)
    (hasInvariantLifts_boxParam Y) F

end HigherFusion

end
