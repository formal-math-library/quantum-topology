/-
The pinned squares of the two sides of an oriented boundary.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.EdgeArrows
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ModelSquares
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SideCurves
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.EdgeSquares
import Canon.FusionFieldTheory.Proofs.Extension.LiftPins
import Canon.FusionFieldTheory.Proofs.Caps.IdleCorner
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedCorner

/-!
# The pinned squares of the two sides

Let an oriented theory of surfaces with values in the truncation of a target be the point on the
bordisms without points. The short edges on the top of its boundary lift to arrows of one object
`o` along one path, so their squares are pinned squares with idle columns at one pinned point over
the point, which go both ways between two edges; their arrows are those of the labels of two
2-morphisms, conjugate along one pair of isomorphisms.

* `FusionFieldTheory.Extension.exists_sidePins`: **the pinned squares of the sides.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherBord
  Canon.Bordism
open HigherCat hiding cellIndex mapSpace pinned
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Values
open FusionFieldTheory.TwoDim (orientedEmpty pointDiagram pointCell)
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Columns

variable {M : NUpleSimplicialSpace.{0} 3} {x x' : M.Obj} (γ : SSet.Edge x x')

/-- A lift in the column of index zero is the lift at the last index zero. -/
theorem exists_lastLevels_degenerateLift {m : SimplexCategoryᵒᵖ}
    {a : ((M.curry.obj (op ⦋1⦌)).obj (op ((cellIndexFunctor 1 2).obj (m.unop, ⦋0⦌)))) _⦋0⦌}
    (h : HasDegenerateEnds x x _ a) :
    ∃ (a' : ((M.curry.obj (op ⦋1⦌)).obj
        (op ((appendIndex (n := 1) ⦋0⦌).obj ((onePlace 0).obj m.unop)))) _⦋0⦌)
      (h' : HasDegenerateEnds x x _ a'),
      ((inv (zeroToColumn (M.homSpace x' x')) ≫ lastLevels (M.homSpace x' x')).app m).app (op ⦋0⦌)
          (degenerateLift γ γ h) = degenerateLift γ γ h' := by
  let φ : op ((cellIndexFunctor 1 2).obj (m.unop, ⦋0⦌)) ⟶
      op ((consFunctor 1).obj (m.unop, zeroIndex 1)) := (eqToHom (zeroColumnIndex m.unop).symm).op
  have hz : ((zeroToColumn (M.homSpace x' x')).app m).app (op ⦋0⦌)
      (degenerateLift γ γ (h.map φ)) = degenerateLift γ γ h := by
    refine map_degenerateLift γ γ (h.map φ) (zeroColumnIndexHom m.unop).op h ?_
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp]
    refine Eq.trans (congrArg (fun t ↦ ((M.curry.obj (op ⦋1⦌)).map t).app (op ⦋0⦌) a)
      (?_ : φ ≫ (zeroColumnIndexHom m.unop).op = 𝟙 _)) ?_
    · rw [zeroColumnIndexHom_eq, ← op_comp, eqToHom_trans, eqToHom_refl, op_id]
    · rw [CategoryTheory.Functor.map_id]
      rfl
  let f₁ : op ((consFunctor 1).obj (m.unop, zeroIndex 1)) ⟶
      op ((consFunctor 1).obj (m.unop, (appendIndex (n := 0) ⦋0⦌).obj (zeroIndex 0))) :=
    ((consFunctor 1).map (Prod.mkHom (𝟙 m.unop)
      (toZero ((appendIndex (n := 0) ⦋0⦌).obj (zeroIndex 0))))).op
  let f₂ : op ((consFunctor 1).obj (m.unop, (appendIndex (n := 0) ⦋0⦌).obj (zeroIndex 0))) ⟶
      op ((appendIndex (n := 1) ⦋0⦌).obj ((onePlace 0).obj m.unop)) :=
    ((appendConsHom (n := 0) ⦋0⦌).app (m.unop, zeroIndex 0)).op
  refine ⟨_, ((h.map φ).map f₁).map f₂, ?_⟩
  have hi : ((inv (zeroToColumn (M.homSpace x' x'))).app m).app (op ⦋0⦌)
      (degenerateLift γ γ h) = degenerateLift γ γ (h.map φ) := by
    rw [← hz]
    exact congrArg (fun t : (M.homSpace x' x').zeroSlice ⟶ _ ↦
      (t.app m).app (op ⦋0⦌) (degenerateLift γ γ (h.map φ)))
        (IsIso.hom_inv_id (zeroToColumn (M.homSpace x' x')))
  refine (congrArg (((lastLevels (M.homSpace x' x')).app m).app (op ⦋0⦌)) hi).trans ?_
  exact (congrArg (((M.homSpace x' x').map f₂).app (op ⦋0⦌))
      (map_degenerateLift γ γ (h.map φ) f₁ ((h.map φ).map f₁) rfl)).trans
    (map_degenerateLift γ γ ((h.map φ).map f₁) f₂ (((h.map φ).map f₁).map f₂) rfl)

/-- The pinned edges of a column are those of its cells at last index zero. -/
theorem columnPins_app {M : NUpleSimplicialSpace.{0} 3} (x y : M.Obj) {m : SimplexCategoryᵒᵖ}
    (z : ((zeroColumn ((M.homSpace x y).cells 1)).obj m) _⦋0⦌) :
    ((columnPins x y).app m).app (op ⦋0⦌) z = ((cellPins ⦋0⦌ x y).app m).app (op ⦋0⦌)
      (((inv (zeroToColumn (M.homSpace x y)) ≫ lastLevels (M.homSpace x y)).app m).app
        (op ⦋0⦌) z) :=
  rfl

/-- **The columns of lifts**, as pinned edges at last index zero, are one. -/
theorem vertexApp_columnPins_degenerateLift {m : SimplexCategoryᵒᵖ}
    {a b : ((M.curry.obj (op ⦋1⦌)).obj (op ((cellIndexFunctor 1 2).obj (m.unop, ⦋0⦌)))) _⦋0⦌}
    (h : HasDegenerateEnds x x _ a) (h' : HasDegenerateEnds x x _ b) (v w : Fin 2) :
    (vertexApp (Bridge.pinned ((atLast ⦋0⦌ M).cells 1)) (op ⦋1⦌) m v).app (op ⦋0⦌)
        (((columnPins x' x').app m).app (op ⦋0⦌) (degenerateLift γ γ h)) =
      (vertexApp (Bridge.pinned ((atLast ⦋0⦌ M).cells 1)) (op ⦋1⦌) m w).app (op ⦋0⦌)
        (((columnPins x' x').app m).app (op ⦋0⦌) (degenerateLift γ γ h')) := by
  obtain ⟨a', ha, e⟩ := exists_lastLevels_degenerateLift γ h
  obtain ⟨b', hb, e'⟩ := exists_lastLevels_degenerateLift γ h'
  refine Eq.trans ?_ ((vertexApp_cellPins_degenerateLift γ ha hb v w).trans ?_)
  · exact (congrArg _ ((columnPins_app x' x' _).trans (congrArg _ e)))
  · exact (congrArg _ ((columnPins_app x' x' _).trans (congrArg _ e'))).symm

end Columns

section Arrows

variable {H : SimplicialObject (SimplicialObject SSet.{0})}
  {hr : ∀ a, IsSegalSpace (H.obj a)} {hc : ∀ b, IsSegalSpace (H ⋙ (evaluation _ _).obj b)}
  (hcomp : ∀ m, IsCompleteSegalSpace (H.obj m)) {Z : SimplicialObject SSet.{0}}
  (hS : IsSegalSpace Z) (P : zeroColumn H ⟶ Z) {p q : levelPoint H 0}
  {a a' : MarkedBicat (isMarked_pinned hr hc)} {e e' : levelPoint H 1}
  {hp : startOf e = p} {hq : endOf e = q} {hp' : startOf e' = q} {hq' : endOf e' = p}

include hcomp in
/-- Two edges conjugate to two 1-morphisms along one pair of equivalences go to arrows conjugate
along one pair of isomorphisms. -/
theorem exists_isos_map_conjugate (E : valueObj hr hc p ≌ a) (E' : valueObj hr hc q ≌ a')
    {g : a ⟶ a'} {g' : a' ⟶ a} (i : valueArr hr hc e hp hq ≅ E.hom ≫ g ≫ E'.inv)
    (i' : valueArr hr hc e' hp' hq' ≅ E'.hom ≫ g' ≫ E.inv) :
    ∃ (U V U' V' : HoPoint hS) (iu : U ≅ U') (iv : V ≅ V') (f : U' ⟶ V') (f' : V' ⟶ U')
      (kd : U ⟶ V) (ku : V ⟶ U),
      HoPoint.arrow f = (HoPoint.arrow (edgeClass hr hc g)).map P ∧
      HoPoint.arrow f' = (HoPoint.arrow (edgeClass hr hc g')).map P ∧
      HoPoint.arrow kd = HoArrow.ofEdge ((P.app (op ⦋1⦌)).app (op ⦋0⦌) e) ∧
      HoPoint.arrow ku = HoArrow.ofEdge ((P.app (op ⦋1⦌)).app (op ⦋0⦌) e') ∧
      kd = iu.hom ≫ f ≫ iv.inv ∧ ku = iv.hom ≫ f' ≫ iu.inv := by
  let T := HoPoint.map (hZ := hc (op ⦋0⦌)) (hZ' := hS) P
  let iu : T.obj (edgeHoPoint hc p) ≅ T.obj (edgeHoPoint hc a.mark) := T.mapIso
    ⟨edgeClass hr hc E.hom, edgeClass hr hc E.inv, edgeClass_hom_comp_inv hcomp E,
      edgeClass_inv_comp_hom hcomp E⟩
  let iv : T.obj (edgeHoPoint hc q) ≅ T.obj (edgeHoPoint hc a'.mark) := T.mapIso
    ⟨edgeClass hr hc E'.hom, edgeClass hr hc E'.inv, edgeClass_hom_comp_inv hcomp E',
      edgeClass_inv_comp_hom hcomp E'⟩
  refine ⟨_, _, _, _, iu, iv, T.map (edgeClass hr hc g), T.map (edgeClass hr hc g'),
    T.map (edgeClass hr hc (valueArr hr hc e hp hq)),
    T.map (edgeClass hr hc (valueArr hr hc e' hp' hq')), HoPoint.arrow_map _ _,
    HoPoint.arrow_map _ _, ?_, ?_, ?_, ?_⟩
  · exact (HoPoint.arrow_map _ _).trans
      ((congrArg (HoArrow.map P) (arrow_edgeClass_valueArr _ _ _ _ _)).trans
        (HoArrow.map_ofEdge _ _))
  · exact (HoPoint.arrow_map _ _).trans
      ((congrArg (HoArrow.map P) (arrow_edgeClass_valueArr _ _ _ _ _)).trans
        (HoArrow.map_ofEdge _ _))
  · rw [edgeClass_eq_comp_of_iso hcomp E E' i, T.map_comp, T.map_comp]
    rfl
  · rw [edgeClass_eq_comp_of_iso hcomp E' E i', T.map_comp, T.map_comp]
    rfl

end Arrows

section Idle

variable {S : SimplicialObject SSet.{0}} {Y Y' : SimplicialObject (SimplicialObject SSet.{0})}

/-- An edge with the column of a degenerate one gives, read anywhere, an idle column. -/
theorem columnAt_eq_idleColumn (C : S ⟶ (Bridge.pinned Y).obj (op ⦋1⦌)) (φ : Y ⟶ Y')
    {v : Fin 2} {z z₁ : (S _⦋1⦌) _⦋0⦌} {z₀ : (S _⦋0⦌) _⦋0⦌}
    (hz : columnAt v ((C.app (op ⦋1⦌)).app (op ⦋0⦌) z) =
      columnAt (0 : Fin 2) ((C.app (op ⦋1⦌)).app (op ⦋0⦌) z₁))
    (hz₁ : (S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) z₀ = z₁) :
    columnAt v (((C ≫ (Bridge.pinnedMap φ).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) z) =
      rowAt (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (columnAt (0 : Fin 2)
        (((C ≫ (Bridge.pinnedMap φ).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) z₀)) := by
  subst hz₁
  let Ψ := Bridge.pinnedMap φ
  refine ((columnAt_imageAt Ψ v _).trans ((congrArg (imageAt Ψ) hz).trans
    (columnAt_imageAt Ψ (0 : Fin 2) _).symm)).trans ?_
  have e₃ := congrArg (fun t ↦ t.app (op ⦋0⦌) z₀)
    ((C ≫ Ψ.app (op ⦋1⦌)).naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)
  have e₄ := congrArg (fun t ↦ (t.app (op ⦋0⦌))
      (((C ≫ Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) z₀))
    (((Bridge.pinned Y').map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op).naturality
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)
  exact (congrArg (columnAt (0 : Fin 2)) e₃).trans e₄

end Idle

/-- The pinned point of an idle column over the lower side lies over the point. -/
theorem imageAt_pinnedι_of_lowerMember {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Local.model C}
    {π : pointDiagram ⟶ Local.model C}
    (hG : orientedEmpty.ι ≫ G = toPoint orientedEmpty.toDiagram ≫ π)
    {p : levelPoint (Bridge.pinned (diagramCells (Local.model C))) 0}
    {k : ((Bridge.pinned (diagramCells (Local.model C)) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk : imageAt (Bridge.pinnedι _) k = (G.app _).app (op ⦋0⦌) lowerMember)
    (hp : columnAt (0 : Fin 2) k = idleColumn p) :
    imageAt (Bridge.pinnedι _) p = pointCell π 0 0 := by
  let c₁ := CircleValue.cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) (𝟙 ⦋1⦌)
  let c₂ := CircleValue.cellMap 1 (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  let z := ((fieldBord (structureClassType 2 (Signs 2))).map c₁).app (op ⦋0⦌) lowerMember
  let z' : (orientedEmpty.toDiagram.obj (Local.Index.mk 1 (cellIndex 0 0))) _⦋0⦌ :=
    ⟨((fieldBord (structureClassType 2 (Signs 2))).map c₂).app (op ⦋0⦌) z,
      orientedEmpty.mem_app c₂ (column_lowerMember_mem 0)⟩
  have h₁ : (G.app _).app (op ⦋0⦌) z'.1 = pointCell π 0 0 :=
    (congrArg (fun t ↦ (t.app _).app (op ⦋0⦌) z') hG).trans
      (congrArg ((π.app _).app (op ⦋0⦌))
        (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)))
  refine Eq.trans ?_ h₁
  rw [← map_idleColumn p 0, ← hp]
  refine (rowAt_imageAt (Bridge.pinnedι _) _ _).symm.trans ?_
  rw [← columnAt_imageAt, hk]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (G.naturality c₂) (op ⦋0⦌)) z).symm
  refine Eq.trans ?_ (congrArg (((Local.model C).map c₂).app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (G.naturality c₁) (op ⦋0⦌)) lowerMember).symm)
  rfl

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

variable (D) in
/-- Labels of the truncation read in its model. -/
abbrev modelLabels :
    (Bridge.pinned (((D ⋙ NUpleSimplicialSpace.truncation 2 1).obj oneLabel).cells 1)).obj
        (op ⦋1⦌) ⟶
      (Bridge.pinned (diagramCells
        (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1)))).obj (op ⦋1⦌) :=
  (Bridge.pinnedMap (Bridge.cellsMap 1
    ((toModel (D ⋙ NUpleSimplicialSpace.truncation 2 1)).app oneLabel))).app (op ⦋1⦌)

section Images

variable {Z : Local.Diagram 3} {X X' : NUpleSimplicialSpace.{0} 2} (hX : IsCompleteNFoldSegal X)
  (ψ : X.cells 1 ⟶ X'.cells 1)
  (φ : X'.cells 1 ⟶ diagramCells (fixIndex (.mk 1) 2 ⋙ Z))
  (hZs : IsSymmetricMonoidalComplete (Functor.curry.obj (fixIndex (.mk 1) 2 ⋙ Z)))

/-- Edges conjugate to images give images conjugate to images of arrows, with named ends. -/
theorem exists_images {hr : ∀ a, IsSegalSpace ((X'.cells 1).obj a)}
    {hc : ∀ b, IsSegalSpace (X'.cells 1 ⋙ (evaluation _ _).obj b)} {u v : X.Obj}
    {e e' : levelPoint (X'.cells 1) 1}
    (E : valueObj hr hc (startOf e) ≌ (pinnedMarkMap ψ
      (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
      (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b) hr hc).obj
        (Dualizable.pt (n := 0) hX u))
    (E' : valueObj hr hc (endOf e) ≌ (pinnedMarkMap ψ
      (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
      (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b) hr hc).obj
        (Dualizable.pt (n := 0) hX v))
    {hs : startOf e' = endOf e} {ht : endOf e' = startOf e}
    {d : (X.homSpace u v).Obj} {b : (X.homSpace v u).Obj}
    (hd : Nonempty (valueArr hr hc e rfl rfl ≅
      E.hom ≫ (pinnedMarkMap ψ (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
        (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b) hr hc).mapHom
          (Dualizable.arr (n := 0) hX d) ≫ E'.inv))
    (hb : Nonempty (valueArr hr hc e' hs ht ≅
      E'.hom ≫ (pinnedMarkMap ψ (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
        (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b) hr hc).mapHom
          (Dualizable.arr (n := 0) hX b) ≫ E.inv))
    {a a' : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ Z)) 1}
    {p q : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ Z)) 0}
    {χ : X.cells 1 ⟶ diagramCells (fixIndex (.mk 1) 2 ⋙ Z)} (h₁ : ψ ≫ φ = χ)
    (h₂ : mapPoint φ e = a) (h₃ : mapPoint φ e' = a') (h₄ : mapPoint φ (startOf e) = p)
    (h₅ : mapPoint φ (endOf e) = q)
    (ha : startOf a = p) (ha' : endOf a = q) (hb' : startOf a' = q) (hb'' : endOf a' = p) :
    ∃ (eu : valueObj (edgeRows hZs) (edgeColumns hZs) p ≌
        (arrowMarkMap hX χ hZs).obj (Dualizable.pt (n := 0) hX u))
      (ev : valueObj (edgeRows hZs) (edgeColumns hZs) q ≌
        (arrowMarkMap hX χ hZs).obj (Dualizable.pt (n := 0) hX v)),
      Nonempty (valueArr (edgeRows hZs) (edgeColumns hZs) a ha ha' ≅
        eu.hom ≫ arrowImage hX χ hZs d ≫ ev.inv) ∧
      Nonempty (valueArr (edgeRows hZs) (edgeColumns hZs) a' hb' hb'' ≅
        ev.hom ≫ arrowImage hX χ hZs b ≫ eu.inv) := by
  subst h₁ h₂ h₃ h₄ h₅
  obtain ⟨eu, ev, hl', hu'⟩ := exists_equivalence_iso_arrowImage hX ψ φ hZs E E'
  exact ⟨eu, ev, hl' e rfl rfl ha ha' d hd, hu' e' hs ht hb' hb'' b hb⟩

end Images

variable {x x' : (threeFold D).Obj} (γ : SSet.Edge x x')

/-- The index of the degenerate edge over a level of the cells. -/
abbrev idleIndexHom : op ((cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌)) ⟶
    op ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)) :=
  ((cellIndexFunctor 1 2).map (Prod.mkHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌))).op

/-- The pinned point of a lift at a vertex. -/
abbrev liftPin {c : (((threeFold D).curry.obj (op ⦋1⦌)).obj
      (op ((cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌)))) _⦋0⦌}
    (h₀ : HasDegenerateEnds x x _ c) :
    levelPoint (Bridge.pinned (diagramCells
      (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1)))) 0 :=
  columnAt (0 : Fin 2) (((modelSquares D x' x').app (op ⦋0⦌)).app (op ⦋0⦌) (degenerateLift γ γ h₀))

/-- The mark of the pinned point of a lift is the mark of the last object. -/
theorem markOf_liftPin
    {c : (((threeFold D).curry.obj (op ⦋1⦌)).obj
      (op ((cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌)))) _⦋0⦌}
    (h₀ : HasDegenerateEnds x x _ c) :
    markOf (Bridge.pinnedMark _) (liftPin γ h₀) =
      mapPoint (Bridge.cellsMap 1 (readLast D))
        (Dualizable.objMark (n := 0) (atLast ⦋0⦌ (threeFold D))
          (appendObj ⦋0⦌ (threeFold D) x')) := by
  let y := ((columnPins x' x').app (op ⦋0⦌)).app (op ⦋0⦌) (degenerateLift γ γ h₀)
  let t := ((Dualizable.levelsMap (homSpaceAppend ⦋0⦌ (threeFold D) x' x')).app (op ⦋0⦌)).app
    (op ⦋0⦌)
    (((inv (zeroToColumn ((threeFold D).homSpace x' x')) ≫
      lastLevels ((threeFold D).homSpace x' x')).app (op ⦋0⦌)).app (op ⦋0⦌)
        (degenerateLift γ γ h₀))
  have hy : marksOf y 0 = Dualizable.objMark (n := 0) (atLast ⦋0⦌ (threeFold D))
      (appendObj ⦋0⦌ (threeFold D) x') :=
    congrFun (Dualizable.marksLeg_pairPins (n := 0) (atLast ⦋0⦌ (threeFold D))
      (appendObj ⦋0⦌ (threeFold D) x') (appendObj ⦋0⦌ (threeFold D) x') (op ⦋0⦌) t) 0
  refine (marksOf_levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2))
    (mapPoint (Bridge.pinnedMap (Bridge.cellsMap 1 (readLast D))) y) 0).trans ?_
  exact (marksOf_mapPoint (ψ := Bridge.cellsMap 1 (readLast D)) y 0).trans
    (congrArg (mapPoint (Bridge.cellsMap 1 (readLast D))) hy)

/-- The marks of an object of the target and of its image in the model agree. -/
theorem mapPoint_readLast_objMark (o : (D.obj oneLabel).Obj) :
    mapPoint (Bridge.cellsMap 1 (readLast D))
        (Dualizable.objMark (n := 0) (atLast ⦋0⦌ (threeFold D))
          (appendObj ⦋0⦌ (threeFold D)
            (NUpleSimplicialSpace.objMap ((spaceUnit D).app oneLabel) o))) =
      mapPoint (Bridge.cellsMap 1
        ((toModel (D ⋙ NUpleSimplicialSpace.truncation 2 1)).app oneLabel)) (labelMark o) := by
  let F : D.obj oneLabel ⟶ threeFold D := (spaceUnit D).app oneLabel
  let F₀ := Functor.whiskerLeft (appendIndex (n := 2) ⦋0⦌).op F
  have h₁ : appendObj ⦋0⦌ (threeFold D) (NUpleSimplicialSpace.objMap F o) =
      NUpleSimplicialSpace.objMap F₀ (appendObj ⦋0⦌ (D.obj oneLabel) o) :=
    (objMap_appendObj_map ⦋0⦌ F o).symm
  rw [h₁, ← Dualizable.mapPoint_objMark F₀]
  refine (mapPoint_comp _ _ _).symm.trans (Eq.trans ?_ (mapPoint_comp _ _ _))
  refine congrArg (fun t ↦ mapPoint t (Dualizable.objMark (n := 0) (atLast ⦋0⦌ (D.obj oneLabel))
    (appendObj ⦋0⦌ (D.obj oneLabel) o))) ?_
  have hc : ∀ {A B C : NUpleSimplicialSpace.{0} 2} (φ : A ⟶ B) (ψ : B ⟶ C),
      Bridge.cellsMap 1 φ ≫ Bridge.cellsMap 1 ψ = Bridge.cellsMap 1 (φ ≫ ψ) :=
    fun φ ψ ↦ (Functor.map_comp _ _ _).symm
  exact (hc _ _).trans
    ((congrArg (Bridge.cellsMap 1) (whiskerLeft_spaceUnit_readLast D)).trans (hc _ _).symm)

/-- **The columns of the squares of lifts are idle at one point.** -/
theorem squareColumns_modelSquares_degenerateLift
    {a : (((threeFold D).curry.obj (op ⦋1⦌)).obj
      (op ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌}
    {c : (((threeFold D).curry.obj (op ⦋1⦌)).obj
      (op ((cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌)))) _⦋0⦌}
    (h : HasDegenerateEnds x x _ a) (h₀ : HasDegenerateEnds x x _ c) (v : Fin 2) :
    columnAt v (((modelSquares D x' x').app (op ⦋1⦌)).app (op ⦋0⦌) (degenerateLift γ γ h)) =
      idleColumn (liftPin γ h₀) := by
  let h₁ := h₀.map idleIndexHom
  exact columnAt_eq_idleColumn (columnPins (M := threeFold D) x' x')
    (Bridge.cellsMap 1 (readLast D))
    (vertexApp_columnPins_degenerateLift (M := threeFold D) γ h h₁ v 0)
    (map_degenerateLift γ γ h₀ idleIndexHom h₁ rfl)

/-- **The pinned squares of the sides.** -/
theorem exists_sidePins (hD : IsSymmetricMonoidalComplete D)
    (hZ : IsSymmetricMonoidalComplete
      (Functor.curry.obj (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1))))
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
    {π : pointDiagram ⟶ Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1)}
    (hempty : (mapSpace.precomp orientedEmpty.ι _).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
      (mapSpace.precomp (toPoint orientedEmpty.toDiagram) _).app (op ⦋0⦌) (mapSpace.ofHom π))
    (hend : Bridge.endOf (upperEdge (boundarySlices W)) =
      Bridge.startOf (lowerEdge (boundarySlices W))) :
    ∃ (o : (D.obj oneLabel).Obj) (u v : ((D.obj oneLabel).homSpace o o).Obj)
      (d : (((D.obj oneLabel).homSpace o o).homSpace u v).Obj)
      (b : (((D.obj oneLabel).homSpace o o).homSpace v u).Obj)
      (eu : valueObj (edgeRows (isSymmetricMonoidalComplete_edge_model hD))
          (edgeColumns (isSymmetricMonoidalComplete_edge_model hD))
          (Bridge.startOf (lowerEdge (boundarySlices W))) ≌
        (arrowMarkMap (isCompleteNFoldSegal_homSpace (hD.2 oneLabel) o o)
          (forgetCells (Z := lastThree 0 ⋙ Local.model D) (spaceUnit D) o o)
          (isSymmetricMonoidalComplete_edge_model hD)).obj
            (Dualizable.pt (n := 0) (isCompleteNFoldSegal_homSpace (hD.2 oneLabel) o o) u))
      (ev : valueObj (edgeRows (isSymmetricMonoidalComplete_edge_model hD))
          (edgeColumns (isSymmetricMonoidalComplete_edge_model hD))
          (Bridge.endOf (lowerEdge (boundarySlices W))) ≌
        (arrowMarkMap (isCompleteNFoldSegal_homSpace (hD.2 oneLabel) o o)
          (forgetCells (Z := lastThree 0 ⋙ Local.model D) (spaceUnit D) o o)
          (isSymmetricMonoidalComplete_edge_model hD)).obj
            (Dualizable.pt (n := 0) (isCompleteNFoldSegal_homSpace (hD.2 oneLabel) o o) v))
      (p₀ : levelPoint (Bridge.pinned (diagramCells
        (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1)))) 0)
      (kl kb : ((Bridge.pinned (diagramCells
        (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌),
      Nonempty (valueArr (edgeRows (isSymmetricMonoidalComplete_edge_model hD))
          (edgeColumns (isSymmetricMonoidalComplete_edge_model hD))
          (lowerEdge (boundarySlices W)) rfl rfl ≅
        eu.hom ≫ arrowImage (isCompleteNFoldSegal_homSpace (hD.2 oneLabel) o o)
          (forgetCells (Z := lastThree 0 ⋙ Local.model D) (spaceUnit D) o o)
          (isSymmetricMonoidalComplete_edge_model hD) d ≫ ev.inv) ∧
      Nonempty (valueArr (edgeRows (isSymmetricMonoidalComplete_edge_model hD))
          (edgeColumns (isSymmetricMonoidalComplete_edge_model hD))
          (upperEdge (boundarySlices W)) (startOf_upperEdge (boundarySlices W)) hend ≅
        ev.hom ≫ arrowImage (isCompleteNFoldSegal_homSpace (hD.2 oneLabel) o o)
          (forgetCells (Z := lastThree 0 ⋙ Local.model D) (spaceUnit D) o o)
          (isSymmetricMonoidalComplete_edge_model hD) b ≫ eu.inv) ∧
      imageAt (Bridge.pinnedι _) kl = ((strictHom W).app _).app (op ⦋0⦌) lowerMember ∧
      imageAt (Bridge.pinnedι _) kb = ((strictHom W).app _).app (op ⦋0⦌) upperMember ∧
      imageAt (Bridge.pinnedι _) p₀ = pointCell π 0 0 ∧
      markOf (Bridge.pinnedMark _) p₀ = mapPoint (Bridge.cellsMap 1
        ((toModel (D ⋙ NUpleSimplicialSpace.truncation 2 1)).app oneLabel)) (labelMark o) ∧
      (squareColumns (Bridge.pinned (diagramCells
          (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1)))) (op ⦋1⦌)).app (op ⦋0⦌) kl =
        (idleColumn p₀, idleColumn p₀) ∧
      (squareColumns (Bridge.pinned (diagramCells
          (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1)))) (op ⦋1⦌)).app (op ⦋0⦌) kb =
        (idleColumn p₀, idleColumn p₀) ∧
      ∃ (U V U' V' : HoPoint ((isMarked_label hZ oneLabel).isPinned.segal 1))
        (iu : U ≅ U') (iv : V ≅ V') (f : U' ⟶ V') (g : V' ⟶ U') (kd : U ⟶ V) (ku : V ⟶ U),
        HoPoint.arrow f = (labelArrow D (appendObj ⦋0⦌ _ d)).map (modelLabels D) ∧
        HoPoint.arrow g = (labelArrow D (appendObj ⦋0⦌ _ b)).map (modelLabels D) ∧
        HoPoint.arrow kd = HoArrow.ofEdge kl ∧ HoPoint.arrow ku = HoArrow.ofEdge kb ∧
        kd = iu.hom ≫ f ≫ iv.inv ∧ ku = iv.hom ≫ g ≫ iu.inv := by
  refine Exists.elim (exists_edgeLifts_boundarySlices hD W hempty hend) fun o key ↦ ?_
  refine Exists.elim key fun x key ↦ Exists.elim key fun γ key ↦ ?_
  refine Exists.elim key fun hl key ↦ Exists.elim key fun hu key ↦ ?_
  let oF := modelObj D o
  let X := (D.obj oneLabel).homSpace o o
  let X' := (threeFold D).homSpace oF oF
  have hX : IsCompleteNFoldSegal X := isCompleteNFoldSegal_homSpace (hD.2 oneLabel) o o
  have hX' : IsCompleteNFoldSegal X' := isCompleteNFoldSegal_modelObj hD o
  let ψ : X.cells 1 ⟶ X'.cells 1 := modelCellsMap D o
  have hψ : ∀ a b, IsWeakEquivalence ((ψ.app a).app b) := isWeakEquivalence_modelCellsMap hD o
  let φ := forgetCells (𝟙 (Functor.curry.obj (lastThree 0 ⋙ Local.model D))) oF oF
  have hφ : ψ ≫ φ = forgetCells (Z := lastThree 0 ⋙ Local.model D) (spaceUnit D) o o :=
    modelCellsMap_comp_forgetCells o
  let e : levelPoint (X'.cells 1) 1 := degenerateLift γ γ hl
  let e' : levelPoint (X'.cells 1) 1 := degenerateLift γ γ hu
  have he : ∀ {z} (h : HasDegenerateEnds x x (op (cellIndex 1 0)) z),
      mapPoint φ (degenerateLift γ γ h : levelPoint (X'.cells 1) 1) = z :=
    fun h ↦ fst_degenerateLift γ γ h
  let f₀ : ∀ _ : ⦋0⦌ ⟶ ⦋1⦌, op (cellIndex 1 0) ⟶ op (cellIndex 0 0) := fun θ ↦
    ((cellIndexFunctor 1 2).map (Prod.mkHom θ (𝟙 (⦋0⦌ : SimplexCategory)))).op
  have hs : startOf e' = endOf e := key.1
  have ht : endOf e' = startOf e := key.2
  have hr' := fun a => hX'.1.1.isSegalSpace_cells_row (j := 1) (by omega) a
  have hc' := fun b => hX'.1.1.isSegalSpace_cells_column one_pos (by omega : 1 < 2) b
  refine Exists.elim (exists_iso_image_arr hX ψ hψ hr' hc' hs ht) fun u key ↦ ?_
  refine Exists.elim key fun v key ↦ Exists.elim key fun E key ↦ Exists.elim key fun E' key ↦ ?_
  refine Exists.elim key.1 fun d hd ↦ Exists.elim key.2 fun b hb ↦ ?_
  refine Exists.elim (exists_images hX ψ φ (isSymmetricMonoidalComplete_edge_model hD)
    E E' hd hb hφ (he hl) (he hu)
    ((levelMap_mapPoint φ _ e).symm.trans (congrArg _ (he hl)))
    ((levelMap_mapPoint φ _ e).symm.trans (congrArg _ (he hl)))
    (rfl : Bridge.startOf (lowerEdge (boundarySlices W)) = _) rfl
    (startOf_upperEdge (boundarySlices W)) hend) fun eu key' ↦ ?_
  refine Exists.elim key' fun ev key' ↦ ?_
  -- the pinned point and the pinned squares
  let P := modelSquares D oF oF
  let h₀ := hl.map (f₀ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
  let kl := (P.app (op ⦋1⦌)).app (op ⦋0⦌) e
  let kb := (P.app (op ⦋1⦌)).app (op ⦋0⦌) e'
  let p₀ := liftPin γ h₀
  have hcol : ∀ v : Fin 2, columnAt v kl = idleColumn p₀ := fun v ↦
    squareColumns_modelSquares_degenerateLift γ hl h₀ v
  have hcol' : ∀ v : Fin 2, columnAt v kb = idleColumn p₀ := fun v ↦
    squareColumns_modelSquares_degenerateLift γ hu h₀ v
  have hkl : imageAt (Bridge.pinnedι _) kl = ((strictHom W).app _).app (op ⦋0⦌) lowerMember :=
    (imageAt_modelSquares D oF oF e).trans ((congrArg (fun z ↦ (squareReading D).app (op ⦋0⦌)
      (planeEdge z)) (he hl)).trans (squareReading_planeEdge_lowerEdge W))
  have hkb : imageAt (Bridge.pinnedι _) kb = ((strictHom W).app _).app (op ⦋0⦌) upperMember :=
    (imageAt_modelSquares D oF oF e').trans ((congrArg (fun z ↦ (squareReading D).app (op ⦋0⦌)
      (planeEdge z)) (he hu)).trans (squareReading_planeEdge_upperEdge W))
  have hG : orientedEmpty.ι ≫ strictHom W = toPoint orientedEmpty.toDiagram ≫ π := by
    have e := hempty
    rw [← ofHom_strictHom, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom] at e
    exact mapSpace.ofHom_injective e
  refine ⟨o, u, v, d, b, eu, ev, p₀, kl, kb, key'.1, key'.2, hkl, hkb, ?_, ?_,
    Prod.ext (hcol 0) (hcol 1), Prod.ext (hcol' 0) (hcol' 1), ?_⟩
  · exact imageAt_pinnedι_of_lowerMember hG hkl (hcol 0)
  · exact (markOf_liftPin γ h₀).trans (mapPoint_readLast_objMark o)
  · refine Nonempty.elim hd fun i ↦ Nonempty.elim hb fun i' ↦ ?_
    have hcomp : ∀ m, IsCompleteSegalSpace ((X'.cells 1).obj m) := fun m ↦
      CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row one_lt_two
        (hX'.2.2 ⟨1, one_lt_two⟩) m
    refine Exists.elim (exists_isos_map_conjugate hcomp
      ((isMarked_label hZ oneLabel).isPinned.segal 1) P E E' i i') fun U k ↦ ?_
    refine Exists.elim k fun V k ↦ Exists.elim k fun U' k ↦ Exists.elim k fun V' k ↦ ?_
    refine Exists.elim k fun iu k ↦ Exists.elim k fun iv k ↦ Exists.elim k fun f k ↦ ?_
    refine Exists.elim k fun f' k ↦ Exists.elim k fun kd k ↦ Exists.elim k fun ku k ↦ ?_
    obtain ⟨hf, hf', hkd, hku, h₁, h₂⟩ := k
    exact ⟨U, V, U', V', iu, iv, f, f', kd, ku,
      hf.trans ((congrArg (HoArrow.map P) (arrow_edgeClass_image_arr hX ψ d rfl rfl rfl)).trans
        (zeroArrow_map_modelSquares d)),
      hf'.trans ((congrArg (HoArrow.map P) (arrow_edgeClass_image_arr hX ψ b rfl rfl rfl)).trans
        (zeroArrow_map_modelSquares b)), hkd, hku, h₁, h₂⟩

end FusionFieldTheory.Extension
