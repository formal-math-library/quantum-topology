/-
Oriented bordisms as members, along maps of labels.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.ExchangeFaces
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedMembers
import Canon.FusionFieldTheory.Proofs.Extension.TransportLabel

/-!
# Oriented bordisms along maps of labels

The curves of the rows of oriented bordisms and their values commute with maps of labels, so the
oriented members over two sets of labels are compared along every map of labels.

## Main definitions

* `FusionFieldTheory.Extension.orientedLabelMap`: the comparison of oriented members.

## Main results

* `FusionFieldTheory.Extension.levelCurves_label`, `rowCurves_label`: curves of images.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart (cellIndex labelCells)
open CobordismLow.Sites.Exchange (labelIndex)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast appendLast appendLastAdjunction)
open FusionFieldTheory.Codiagonal (lineIndex lineMap)
open HigherBord Canon.Bordism
open FusionFieldTheory.CircleValue (cellMap)

noncomputable section

namespace FusionFieldTheory.Extension

variable {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m')

/-- Maps of labels commute with operators of cuts. -/
theorem labelIndex_cellMap {a b a' b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) :
    cellMap m θ θ' ≫ labelIndex g (cellIndex a' b') =
      labelIndex g (cellIndex a b) ≫ cellMap m' θ θ' :=
  Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Maps of labels commute with the lines of cuts. -/
theorem labelLine_lineCell (a b : ℕ) :
    lineCell m a b ≫ forgetLast.map (labelIndex g (cellIndex a b)) =
      labelLine g ⦋a⦌ ≫ lineCell m' a b := by
  refine Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  fin_cases i
  rfl

/-- The curves at the cuts commute with maps of labels. -/
theorem levelCurves_label {R : Local.Diagram 2} {F : Local.Diagram 1}
    (sl : appendLast ⋙ R ⟶ F) (a : ℕ) :
    R.map (labelIndex g (cellIndex a 0)) ≫ levelCurves sl m' a =
      levelCurves sl m a ≫ F.map (labelLine g ⦋a⦌) := by
  simp only [levelCurves, Category.assoc]
  have hl : F.map (inv (lineCell m a 0)) ≫ F.map (labelLine g ⦋a⦌) =
      F.map (forgetLast.map (labelIndex g (cellIndex a 0))) ≫ F.map (inv (lineCell m' a 0)) := by
    rw [← F.map_comp, ← F.map_comp]
    refine congrArg F.map ?_
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact (labelLine_lineCell g a 0).symm
  rw [hl, ← Category.assoc (sl.app _)]
  erw [← sl.naturality (forgetLast.map (labelIndex g (cellIndex a 0)))]
  simp only [Functor.comp_map, Category.assoc]
  rw [← R.map_comp_assoc, ← R.map_comp_assoc]
  refine congrArg (R.map · ≫ _) ?_
  rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
  exact (appendLastAdjunction.counit.naturality (labelIndex g (cellIndex a 0))).symm

/-- The curves of oriented bordisms commute with maps of labels. -/
theorem rowCurves_label (a : ℕ) :
    (fieldBord (structureClassType 2 (Signs 2))).map (labelIndex g (cellIndex a 0)) ≫
        rowCurves m' a =
      rowCurves m a ≫ (fieldBord (frameType 1 1)).map (labelLine g ⦋a⦌) := by
  have h : (fieldBord (structureClassType 2 (Signs 2))).map (labelIndex g (cellIndex a 0)) ≫
      regularRow m' a =
      regularRow m a ≫ orientedRegular.toDiagram.map (labelIndex g (cellIndex a 0)) :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl
  rw [rowCurves, rowCurves, ← Category.assoc, h, Category.assoc, levelCurves_label,
    Category.assoc]

variable {M : Local.Diagram 2} {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ M}
  {φ : forgetLast ⋙ fieldBord (frameType 1 1) ⟶ M}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ φ)

/-- **The oriented members along a map of labels.** -/
def orientedLabelMap : RowMembers.LabelMap g (orientedMembers h m) (orientedMembers h m') where
  app a b := (fieldBord (structureClassType 2 (Signs 2))).map (labelIndex g (cellIndex a b))
  app_map θ θ' :=
    ((fieldBord (structureClassType 2 (Signs 2))).map_comp _ _).symm.trans ((congrArg
      (fieldBord (structureClassType 2 (Signs 2))).map (labelIndex_cellMap g θ θ')).trans
        ((fieldBord (structureClassType 2 (Signs 2))).map_comp _ _))
  app_value a b := G.naturality (labelIndex g (cellIndex a b))
  app_slice a := rowCurves_label g a

end FusionFieldTheory.Extension
