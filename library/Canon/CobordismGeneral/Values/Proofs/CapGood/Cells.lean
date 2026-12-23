import Canon.CobordismGeneral.Values.Proofs.CapGood.Reading
import Canon.CobordismGeneral.Values.Proofs.Classes.Families

/-!
# The cells of caps read in three directions

The squares and tops of a cap of one dimension less, and the short edges on the top of a cap, are
values of the maps at elements of their cubes.  So when maps of a cap, of a lower and of a reversed
upper cap agree at these elements, their readings in three directions share these cells.

## Main definitions

* `CobordismGeneral.Values.truncatedElement`, `reversedElement`: the elements at which the
  readings take their values.

## Main results

* `CobordismGeneral.Values.readTruncated_ofHom_app`, `readReversed_ofHom_app`,
  `readEdge_ofHom_app`: the values of the readings.
* `CobordismGeneral.Values.planeEdge_edgeOf_zero_one_eq_cornerBox`,
  `planeEdge_edgeOf_one_two_eq_cornerBox`, `cornerTop_readReversed_eq`: **the shared cells.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

variable {j : ℕ} {s : LowerSet (Local.Face 1 Local.pairIndex)} {Z : Local.Diagram (j + 3)}

/-- The reading of equal indices moves values along the equality. -/
theorem eqToHom_mapSpace_app {m : ℕ} {Z : Local.Diagram m} {W : Local.Diagram 2}
    {G G' : Local.Index 2 ⥤ Local.Index m} (e : G = G') (u : (mapSpace W (G ⋙ Z)) _⦋0⦌)
    (d : Local.Index 2) (x : (W.obj d) _⦋0⦌) :
    ((((eqToHom (congrArg (fun F ↦ mapSpace W (F ⋙ Z)) e)).app (op ⦋0⦌)) u).app d).app (op ⦋0⦌)
        (x, mapSpace.idSimplex (op ⦋0⦌)) =
      (Z.map (eqToHom (Functor.congr_obj e d))).app (op ⦋0⦌)
        ((u.app d).app (op ⦋0⦌) (x, mapSpace.idSimplex (op ⦋0⦌))) := by
  subst e
  simp

/-- The element of the cube at which a map in one direction more is read. -/
def truncatedElement (d : Local.Index 2) (x : ((Local.part s).toDiagram.obj d) _⦋0⦌) :
    ((Slices.forgetLast (j + 2) ⋙ cubePart j s).obj
      ((Slices.appendLast (j + 2)).obj ((lastTwo j).obj d))) _⦋0⦌ :=
  ((cubePart j s).map ((Slices.appendLastAdjunction (j + 2)).unit.app ((lastTwo j).obj d))).app
    (op ⦋0⦌) (((cubeUnit j (Local.part s).toDiagram).app d).app (op ⦋0⦌) x)

/-- The element of the reversed cube at which a map in one direction more is read. -/
def reversedElement (d : Local.Index 2) (x : ((Local.part s).toDiagram.obj d) _⦋0⦌) :
    ((Slices.forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙ cubePart j s).obj
      ((Slices.appendLast (j + 2)).obj ((lastTwo j).obj d))) _⦋0⦌ :=
  ((revIndex (Fin.last (j + 1)) ⋙ cubePart j s).map
    ((Slices.appendLastAdjunction (j + 2)).unit.app ((lastTwo j).obj d))).app
      (op ⦋0⦌) (((cubeUnit j (Local.part s).toDiagram).app d).app (op ⦋0⦌) x)

/-- The unit of the reversal of a direction is the identity. -/
theorem revAdjunction_unit_app {n : ℕ} (i : Fin n) (d : Local.Index n) :
    (revAdjunction i).unit.app d = 𝟙 d := by
  simp [revAdjunction, CategoryTheory.Equivalence.mk, CategoryTheory.Equivalence.adjointifyη,
    revIndexInvolution, CategoryTheory.Equivalence.unit]
  erw [(revIndex i).map_id, (revIndex i ⋙ revIndex i).map_id]
  exact Category.comp_id _

/-- The index of a value over an edge of the first of the last three directions. -/
theorem sliceIndex (d : Local.Index 2) :
    (lastTwo (j + 1)).obj d = (fixIndex (.mk 1) 2 ⋙ lastThree j).obj d :=
  Functor.congr_obj (fixIndex_comp_lastThree j).symm d

/-- The index of a value in the first two of the last three directions. -/
theorem truncatedIndex (d : Local.Index 2) :
    (Slices.appendLast (j + 2)).obj ((lastTwo j).obj d) =
      (Slices.appendLast 2 ⋙ lastThree j).obj d :=
  Functor.congr_obj (lastTwo_comp_appendLast j) d

/-- The reversed reading indices. -/
theorem lastTwo_revIndex_appendLast_index (j : ℕ) :
    lastTwo j ⋙ revIndex (Fin.last (j + 1)) ⋙ Slices.appendLast (j + 2) =
      revIndex (1 : Fin 2) ⋙ Slices.appendLast 2 ⋙ lastThree j := by
  rw [← Functor.assoc, lastTwo_comp_revIndex, Functor.assoc, lastTwo_comp_appendLast]

/-- **The values of a map read in one direction more.** -/
theorem readTruncated_ofHom_app (g : Slices.forgetLast (j + 2) ⋙ cubePart j s ⟶ Z)
    (d : Local.Index 2) (x : ((Local.part s).toDiagram.obj d) _⦋0⦌) :
    (((readTruncated j s Z).app (op ⦋0⦌) (mapSpace.ofHom g)).app d).app (op ⦋0⦌)
        (x, mapSpace.idSimplex (op ⦋0⦌)) =
      (Z.map (eqToHom (truncatedIndex d))).app (op ⦋0⦌)
        ((g.app _).app (op ⦋0⦌) (truncatedElement d x)) := by
  simp only [readTruncated, truncatedMaps, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
    NatTrans.comp_app_apply]
  refine (eqToHom_mapSpace_app (lastTwo_comp_appendLast j) _ d x).trans (congrArg _ ?_)
  have h : (Canon.mapSpace.adjointIso
        ((Slices.appendLastAdjunction (j + 2)).whiskerLeft SSet.{0}) (cubePart j s) Z).inv.app
          (op ⦋0⦌) (mapSpace.ofHom g) =
      mapSpace.ofHom
        (((Slices.appendLastAdjunction (j + 2)).whiskerLeft SSet.{0}).homEquiv _ _ g) :=
    NatTrans.ext (funext fun _ ↦ rfl)
  rw [h, cubeTwoMaps_ofHom]
  rfl

/-- **The values of a reversed map read in one direction more.** -/
theorem readReversed_ofHom_app
    (g : Slices.forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙ cubePart j s ⟶ Z)
    (d : Local.Index 2) (x : ((Local.part s).toDiagram.obj d) _⦋0⦌) :
    (((readReversed j s Z).app (op ⦋0⦌) (mapSpace.ofHom g)).app d).app (op ⦋0⦌)
        (x, mapSpace.idSimplex (op ⦋0⦌)) =
      (Z.map (eqToHom (truncatedIndex d))).app (op ⦋0⦌)
        ((g.app _).app (op ⦋0⦌) (reversedElement d x)) := by
  simp only [readReversed, reversedMaps, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
    NatTrans.comp_app_apply]
  refine (eqToHom_mapSpace_app (lastTwo_revIndex_appendLast_index j) _ d x).trans (congrArg _ ?_)
  let a := (Slices.appendLastAdjunction (j + 2)).whiskerLeft SSet.{0}
  let b := (revAdjunction (Fin.last (j + 1))).whiskerLeft SSet.{0}
  have h : (Canon.mapSpace.adjointIso a (revIndex (Fin.last (j + 1)) ⋙ cubePart j s) Z).inv.app
        (op ⦋0⦌) (mapSpace.ofHom g) = mapSpace.ofHom (a.homEquiv _ _ g) :=
    NatTrans.ext (funext fun _ ↦ rfl)
  have h' : ∀ f, (Canon.mapSpace.adjointIso b (cubePart j s)
        (Slices.appendLast (j + 2) ⋙ Z)).inv.app (op ⦋0⦌) (mapSpace.ofHom f) =
      mapSpace.ofHom (b.homEquiv _ _ f) :=
    fun f ↦ NatTrans.ext (funext fun _ ↦ rfl)
  rw [h, h', cubeTwoMaps_ofHom]
  refine congrArg (fun y ↦ (g.app _).app (op ⦋0⦌)
    (((revIndex (Fin.last (j + 1)) ⋙ cubePart j s).map
      ((Slices.appendLastAdjunction (j + 2)).unit.app ((lastTwo j).obj d))).app (op ⦋0⦌) y)) ?_
  change ((cubePart j s).map ((revAdjunction (Fin.last (j + 1))).unit.app ((lastTwo j).obj d))).app
    (op ⦋0⦌) (((cubeUnit j (Local.part s).toDiagram).app d).app (op ⦋0⦌) x) = _
  rw [revAdjunction_unit_app]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((cubePart j s).map_id _) (op ⦋0⦌)) _

/-- **The values of a map read over an edge of the first direction.** -/
theorem readEdge_ofHom_app (f : cubePart (j + 1) s ⟶ Z)
    (d : Local.Index 2) (x : ((Local.part s).toDiagram.obj d) _⦋0⦌) :
    (((readEdge j s Z).app (op ⦋0⦌) (mapSpace.ofHom f)).app d).app (op ⦋0⦌)
        (x, mapSpace.idSimplex (op ⦋0⦌)) =
      (Z.map (eqToHom (sliceIndex d))).app (op ⦋0⦌)
        ((f.app _).app (op ⦋0⦌)
          (((cubeUnit (j + 1) (Local.part s).toDiagram).app d).app (op ⦋0⦌) x)) := by
  simp only [readEdge, NatTrans.comp_app_apply]
  refine (eqToHom_mapSpace_app (fixIndex_comp_lastThree j).symm _ d x).trans (congrArg _ ?_)
  rw [cubeTwoMaps_ofHom]
  rfl

/-- The index of a short edge on the top of a cap is that of a square in one dimension less. -/
theorem planarIndex (j : ℕ) :
    (lastTwo (j + 1)).obj (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0)) =
      (Slices.appendLast (j + 2)).obj ((lastTwo j).obj
        (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 1))) :=
  ((sliceIndex _).trans (congrArg (lastThree j).obj planeEdgeIndex)).trans (truncatedIndex _).symm

/-- The square of a corner. -/
def boxElement : ((Local.part Local.pairCorner).toDiagram.obj
    (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 1))) _⦋0⦌ :=
  ⟨pairFace (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.δ (2 : Fin 3)),
    pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide))⟩

/-- The triangle on the top of a corner. -/
def topElement : ((Local.part Local.pairCorner).toDiagram.obj
    (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 2 0))) _⦋0⦌ :=
  ⟨pairFace (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1),
    pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide))⟩

/-- The first short edge on the top of a corner. -/
def firstEdgeElement : ((Local.part Local.pairCorner).toDiagram.obj
    (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))) _⦋0⦌ :=
  ⟨pairFace (SimplexCategory.mkOfLe (n := 3) 1 2 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1),
    pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide))⟩

/-- The second short edge on the top of a corner. -/
def secondEdgeElement : ((Local.part Local.pairCorner).toDiagram.obj
    (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))) _⦋0⦌ :=
  ⟨pairFace (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1),
    pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide))⟩

/-- Edges of the top of a corner are values at their faces. -/
theorem edgeOf_cornerTop_eq_cellValue {Z : Local.Diagram 2}
    (y : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌) :
    edgeOf (diagramCells Z) (cornerTop y) 0 1 =
        (y.app _).app (op ⦋0⦌) (firstEdgeElement, mapSpace.idSimplex (op ⦋0⦌)) ∧
      edgeOf (diagramCells Z) (cornerTop y) 1 2 =
        (y.app _).app (op ⦋0⦌) (secondEdgeElement, mapSpace.idSimplex (op ⦋0⦌)) :=
  ⟨(map_fst_cellValue y _
      (h' := pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide)))).trans
    (cellValue_congr y (α' := SimplexCategory.mkOfLe (n := 3) 1 2 (by decide)) (by decide) rfl
      (h' := firstEdgeElement.2)),
  (map_fst_cellValue y _
      (h' := pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide)))).trans
    (cellValue_congr y (α' := SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (by decide) rfl
      (h' := secondEdgeElement.2))⟩

/-- A value moved to the plane is the value moved to the square. -/
theorem planeEdge_map_eqToHom
    (e : (Z.obj ((lastTwo (j + 1)).obj
      (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0)))) _⦋0⦌) :
    planeEdge (Z := lastThree j ⋙ Z) ((Z.map (eqToHom (sliceIndex _))).app (op ⦋0⦌) e) =
      (Z.map (eqToHom (truncatedIndex _))).app (op ⦋0⦌)
        ((Z.map (eqToHom (planarIndex j))).app (op ⦋0⦌) e) := by
  refine (NatTrans.comp_app_apply (Z.map (eqToHom (sliceIndex _)))
    (Z.map ((lastThree j).map (eqToHom planeEdgeIndex))) _ _).symm.trans
      (Eq.trans ?_ (NatTrans.comp_app_apply (Z.map (eqToHom (planarIndex j)))
        (Z.map (eqToHom (truncatedIndex _))) (op ⦋0⦌) e))
  rw [← Z.map_comp, ← Z.map_comp, eqToHom_map (lastThree j), eqToHom_trans, eqToHom_trans]

/-- **The first short edge of a cap is the square of a lower cap** when the two maps agree
there. -/
theorem planeEdge_edgeOf_zero_one_eq_cornerBox (f : cubePart (j + 1) Local.pairCorner ⟶ Z)
    (g : Slices.forgetLast (j + 2) ⋙ cubePart j Local.pairCorner ⟶ Z)
    (h : (Z.map (eqToHom (planarIndex j))).app (op ⦋0⦌) ((f.app _).app (op ⦋0⦌)
        (((cubeUnit (j + 1) (Local.part Local.pairCorner).toDiagram).app _).app (op ⦋0⦌)
          firstEdgeElement)) =
      (g.app _).app (op ⦋0⦌) (truncatedElement _ boxElement)) :
    planeEdge (edgeOf _
        (cornerTop ((readEdge j Local.pairCorner Z).app (op ⦋0⦌) (mapSpace.ofHom f))) 0 1) =
      cornerBox ((readTruncated j Local.pairCorner Z).app (op ⦋0⦌) (mapSpace.ofHom g)) := by
  refine (congrArg planeEdge ((edgeOf_cornerTop_eq_cellValue _).1.trans
    (readEdge_ofHom_app f _ _))).trans ((planeEdge_map_eqToHom _).trans ?_)
  rw [h]
  exact (readTruncated_ofHom_app g _ boxElement).symm

/-- **The second short edge of a cap is the square of a reversed cap** when the two maps agree
there. -/
theorem planeEdge_edgeOf_one_two_eq_cornerBox (f : cubePart (j + 1) Local.pairCorner ⟶ Z)
    (g : Slices.forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙
      cubePart j Local.pairCorner ⟶ Z)
    (h : (Z.map (eqToHom (planarIndex j))).app (op ⦋0⦌) ((f.app _).app (op ⦋0⦌)
        (((cubeUnit (j + 1) (Local.part Local.pairCorner).toDiagram).app _).app (op ⦋0⦌)
          secondEdgeElement)) =
      (g.app _).app (op ⦋0⦌) (reversedElement _ boxElement)) :
    planeEdge (edgeOf _
        (cornerTop ((readEdge j Local.pairCorner Z).app (op ⦋0⦌) (mapSpace.ofHom f))) 1 2) =
      cornerBox ((readReversed j Local.pairCorner Z).app (op ⦋0⦌) (mapSpace.ofHom g)) := by
  refine (congrArg planeEdge ((edgeOf_cornerTop_eq_cellValue _).2.trans
    (readEdge_ofHom_app f _ _))).trans ((planeEdge_map_eqToHom _).trans ?_)
  rw [h]
  exact (readReversed_ofHom_app g _ boxElement).symm

/-- **A lower and a reversed upper cap have one top** when the two maps agree there. -/
theorem cornerTop_readReversed_eq (g : Slices.forgetLast (j + 2) ⋙ cubePart j Local.pairCorner ⟶ Z)
    (g' : Slices.forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙
      cubePart j Local.pairCorner ⟶ Z)
    (h : (g'.app _).app (op ⦋0⦌) (reversedElement _ topElement) =
      (g.app _).app (op ⦋0⦌) (truncatedElement _ topElement)) :
    cornerTop ((readReversed j Local.pairCorner Z).app (op ⦋0⦌) (mapSpace.ofHom g')) =
      cornerTop ((readTruncated j Local.pairCorner Z).app (op ⦋0⦌) (mapSpace.ofHom g)) :=
  (readReversed_ofHom_app g' _ topElement).trans
    ((congrArg _ h).trans (readTruncated_ofHom_app g _ topElement).symm)

end CobordismGeneral.Values
