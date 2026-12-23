/-
Rows of pinned sides with idle columns.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SideCurves

/-!
# Rows of pinned squares with idle columns

Let a theory of oriented surfaces be a point on the bordisms without points. The pinned edges on
the rows of pinned squares with idle columns at one point are fixed by the members: rows without
points are idle and members with a common row have a common edge.

## Main results

* `FusionFieldTheory.Extension.rowAt_eq_idle_of_mem`: **the rows without points.**
* `FusionFieldTheory.Extension.rowAt_eq_of_members`: **the common rows.**
-/

open CategoryTheory Simplicial Opposite Limits HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.CircleValue (cellMap curves)
open FusionFieldTheory.TwoDim

noncomputable section

namespace FusionFieldTheory.Extension

variable {Z : Local.Diagram 2}
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Z} {φ : forgetLast ⋙ curves ⟶ Z}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ φ)
  {π : pointDiagram ⟶ Z} (hG : orientedEmpty.ι ≫ G = toPoint orientedEmpty.toDiagram ≫ π)
  {p : levelPoint (pinned (diagramCells Z)) 0}
  (hp : imageAt (pinnedι _) p =
    (π.app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) HigherCat.pointVertex)
  {z : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
  (hz : ∀ v : Fin 2, columnAt v
    ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = idleColumn p)

include hz in
/-- The ends of the rows of a square with idle columns are the point of the columns. -/
theorem startOf_rowAt_of_idleColumns (j : Fin 2) :
    startOf (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z)) = p ∧
      endOf (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z)) = p := by
  have key : ∀ v : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
      (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z)) = p := fun v ↦ by
    change faceAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (rowAt _ _) = p
    rw [← rowAt_faceAt]
    exact (congrArg (rowAt _) (hz v)).trans (map_idleColumn p j)
  exact ⟨(congrArg (levelMap · _) (by decide)).trans (key 0),
    (congrArg (levelMap · _) (by decide)).trans (key 1)⟩

include hG hp hz in
/-- **A row without points** of a square with idle columns is idle at their point. -/
theorem rowAt_eq_idle_of_mem (j : Fin 2)
    (hm : orientedEmpty.Mem (((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j))).app (op ⦋0⦌)
      ((pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z))) :
    rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) =
      levelMap (SimplexCategory.σ (0 : Fin 1)) p := by
  let x := ((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j))).app (op ⦋0⦌)
      ((pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z)
  have hx : imageAt (pinnedι _) (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z)) =
      (G.app (Local.Index.mk 1 (cellIndex 1 0))).app (op ⦋0⦌) x := by
    refine (congrArg (imageAt (pinnedι _)) ?_).trans
      ((congrArg (fun k ↦ k.app (op ⦋0⦌)
        (((orientedMembers h 1).pinMap (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).app (op ⦋0⦌) z))
        (pullback.condition (f := _) (g := (orientedMembers h 1).value.app _))).trans
      (congrArg ((G.app _).app (op ⦋0⦌)) ((orientedMembers h 1).snd_pinMap_app _ _ z)))
    exact (((orientedMembers h 1).fst_pinMap_app _ _ z).trans
      (congrArg (rowAt _) (faceAt_id _))).symm
  refine pinned_edge_ext ?_ ?_ ?_
  · refine hx.trans ((congrArg (fun k ↦ (k.app (Local.Index.mk 1 (cellIndex 1 0))).app (op ⦋0⦌)
      (⟨x, hm⟩ : (orientedEmpty.toDiagram.obj (Local.Index.mk 1 (cellIndex 1 0))) _⦋0⦌))
      hG).trans ?_)
    refine (congrArg ((π.app _).app (op ⦋0⦌)) (SSet.stdSimplex.objEquiv.injective
      (Subsingleton.elim _ (SSet.stdSimplex.objEquiv HigherCat.pointVertex)))).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (π.naturality
      (cellMap 1 (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌))) (op ⦋0⦌)) HigherCat.pointVertex).trans ?_
    exact ((levelMap_mapPoint (pinnedι (diagramCells Z)) (SimplexCategory.σ (0 : Fin 1))
      p).symm.trans
      (congrArg (levelMap (SimplexCategory.σ (0 : Fin 1))) hp)).symm
  · exact (startOf_rowAt_of_idleColumns h hz j).1.trans
      ((IsPinned.levelMap_levelMap (by decide) p).trans (levelMap_const_self p)).symm
  · exact (startOf_rowAt_of_idleColumns h hz j).2.trans
      ((IsPinned.levelMap_levelMap (by decide) p).trans (levelMap_const_self p)).symm

include hz in
/-- **A shared row.** Squares with idle columns at one point whose members share a row share its
pinned edge. -/
theorem rowAt_eq_of_members {z' : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
    (hz' : ∀ v : Fin 2, columnAt v
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z') = idleColumn p)
    {j j' : Fin 2}
    (he : ((fieldBord (structureClassType 2 (Signs 2))).map
        (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j))).app (op ⦋0⦌)
        ((pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) =
      ((fieldBord (structureClassType 2 (Signs 2))).map
        (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j'))).app (op ⦋0⦌)
        ((pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z')) :
    rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) =
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j')
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z') := by
  let D := orientedMembers h 1
  have hv : ∀ (c : (D.Pins 1 1) _⦋0⦌) (i : Fin 2),
      imageAt (pinnedι _) (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
        ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c)) =
      (D.value.app _).app (op ⦋0⦌) (((fieldBord (structureClassType 2 (Signs 2))).map
        (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).app (op ⦋0⦌)
        ((pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c)) := fun c i ↦ by
    refine (congrArg (imageAt (pinnedι _)) ?_).trans
      ((congrArg (fun k ↦ k.app (op ⦋0⦌)
        ((D.pinMap (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).app (op ⦋0⦌) c))
        (pullback.condition (f := _) (g := D.value.app _))).trans
      (congrArg ((D.value.app _).app (op ⦋0⦌)) (D.snd_pinMap_app _ _ c)))
    exact ((D.fst_pinMap_app _ _ c).trans (congrArg (rowAt _) (faceAt_id _))).symm
  exact pinned_edge_ext ((hv z j).trans ((congrArg _ he).trans (hv z' j').symm))
    ((startOf_rowAt_of_idleColumns h hz j).1.trans (startOf_rowAt_of_idleColumns h hz' j').1.symm)
    ((startOf_rowAt_of_idleColumns h hz j).2.trans (startOf_rowAt_of_idleColumns h hz' j').2.symm)

end FusionFieldTheory.Extension

