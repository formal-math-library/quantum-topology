/-
Components of objects with a last index.
-/
import Canon.FusionFieldTheory.Proofs.Extension.CyclicLabels
import Canon.HigherCat.NFold.Witnesses.CompleteObjects

/-!
# Components of objects with a last index

The last index put in at `⦋0⦌` does not change the components of objects.

* `FusionFieldTheory.Extension.π₀_mk_appendObj_eq_iff`: the criterion.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory.Extension

universe w

/-- The last index put in at `⦋0⦌` does not change the components of objects. -/
theorem π₀_mk_appendObj_eq_iff {W : NUpleSimplicialSpace.{w} 1} (P Q : W.Obj) :
    SSet.π₀.mk (X := (pointsAt ⦋0⦌ W).core) (appendObj ⦋0⦌ W P) =
        SSet.π₀.mk (appendObj ⦋0⦌ W Q) ↔
      SSet.π₀.mk (X := W.core) P = SSet.π₀.mk Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ π₀_mk_app_eq _ h⟩
  let ι : zeroIndex 1 ⟶ (appendIndex (n := 0) ⦋0⦌).obj (zeroIndex 0) :=
    fun j ↦ SimplexCategory.const (zeroIndex 1 j) _ 0
  have e : ∀ R : W.Obj, (W.map ι.op).app (op ⦋0⦌) (appendObj ⦋0⦌ W R) = R := fun R ↦ by
    refine (NatTrans.comp_app_apply _ _ _ _).symm.trans ?_
    rw [← W.map_comp, ← op_comp]
    refine (congrArg (fun t ↦ (W.map t.op).app (op ⦋0⦌) R) (hom_zeroIndex_ext _ (𝟙 _))).trans ?_
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  exact (congrArg SSet.π₀.mk (e P)).symm.trans
    ((π₀_mk_app_eq (W.map ι.op) h).trans (congrArg SSet.π₀.mk (e Q)))

end FusionFieldTheory.Extension
