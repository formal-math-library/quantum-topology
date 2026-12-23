/-
The curves of the sides of an oriented boundary.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.EdgeArrows
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.MinimumSelection

/-!
# The curves of the sides

The squares of the two sides of an oriented boundary are read from the sheared sides over the two
short edges of the top. These edges share their middle vertex, and their outer vertices and every
face over an end of the first direction are at an end, where the sheared sides have no point. So
the two squares share a row, and their outer rows and their columns have no point.

## Main results

* `FusionFieldTheory.Extension.upperRow_lowerMember`: **the shared row.**
* `FusionFieldTheory.Extension.lowerRow_lowerMember_mem`, `upperRow_upperMember_mem`: **the outer
  rows have no point.**
* `FusionFieldTheory.Extension.column_lowerMember_mem`, `column_upperMember_mem`: nor have the
  columns.
* `FusionFieldTheory.Extension.sideCurves_middle`, `sideCurves_lower`, `sideCurves_upper`: **the
  curves at pinned squares over the sides.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open CobordismLow
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Local (part cornerSides cornerSides_le cornerBoundary_le)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Generation (cubeWith cubePairIndex)
open CobordismGeneral.Slices (appendLast appendLastAdjunction)
open CobordismGeneral.Values
open FusionFieldTheory.Codiagonal (lineIndex)
open FusionFieldTheory.CircleValue (cellMap curves pointLines emptyLines toPointLines)
open FusionFieldTheory.TwoDim (orientedEmpty)

noncomputable section

namespace FusionFieldTheory.Extension

/-- The index of the square of the plane over a short edge of the top. -/
theorem sideIndex (a : ℕ) :
    (lastTwo 1 ⋙ CobordismGeneral.Slices.forgetLast 2).obj (Local.Index.mk 1 (cellIndex a 0)) =
      Local.Index.mk 1 (cellIndex 1 a) :=
  Prod.ext rfl (congrArg op (funext fun i ↦ by fin_cases i <;> rfl))

/-- The oriented bordisms on the sheared sides over the edges of the top. -/
abbrev sideSigns : (part cornerSides).toDiagram ⟶
    lastTwo 1 ⋙ CobordismGeneral.Slices.forgetLast 2 ⋙
      fieldBord (structureClassType 2 (Signs 2)) :=
  toLastTwo 1 (cubeSide (cornerSides_le.trans cornerBoundary_le) 1 ≫ shearedSides 0 ≫
    Functor.whiskerLeft (CobordismGeneral.Slices.forgetLast 2) (signMap 1))

/-- The square over a short edge of the top. -/
abbrev sideSquare
    (z : ((part cornerSides).toDiagram.obj (Local.Index.mk 1 (cellIndex 1 0))) _⦋0⦌) :
    ((fieldBord (structureClassType 2 (Signs 2))).obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌ :=
  ((fieldBord (structureClassType 2 (Signs 2))).map (eqToHom (sideIndex 1))).app (op ⦋0⦌)
    ((sideSigns.app _).app (op ⦋0⦌) z)

/-- Moving along two equal indices is moving along their composite. -/
theorem map_eqToHom_eqToHom {T : FieldType 2} {d d' d'' : Local.Index 2} (h : d = d')
    (h' : d' = d'') (x : ((fieldBord T).obj d) _⦋0⦌) :
    ((fieldBord T).map (eqToHom h')).app (op ⦋0⦌) (((fieldBord T).map (eqToHom h)).app (op ⦋0⦌) x) =
      ((fieldBord T).map (eqToHom (h.trans h'))).app (op ⦋0⦌) x := by
  subst h h'
  simp

/-- The map of an element at an equal index is the element moved there. -/
theorem elementMap_app_eqToHom {N : ℕ} {F : Local.Diagram N} {d d' : Local.Index N}
    (x : (F.obj d) _⦋0⦌) (e : d = d') :
    ((CobordismLow.Slices.elementMap x).app d').app (op ⦋0⦌) (eqToHom e) =
      (F.map (eqToHom e)).app (op ⦋0⦌) x := by
  subst e
  rw [eqToHom_refl, F.map_id]
  exact CobordismLow.Slices.elementMap_app_id x

/-- A map commutes with moving along equal indices. -/
theorem app_map_eqToHom {F G : Local.Diagram 2} (φ : F ⟶ G) {d d' : Local.Index 2} (h : d = d')
    (x : (F.obj d) _⦋0⦌) :
    (G.map (eqToHom h)).app (op ⦋0⦌) ((φ.app d).app (op ⦋0⦌) x) =
      (φ.app d').app (op ⦋0⦌) ((F.map (eqToHom h)).app (op ⦋0⦌) x) := by
  subst h
  simp

/-- Moving an element of a subdiagram along an index of one direction more moves the element. -/
theorem val_map_eqToHom {F : Local.Diagram 2} (S : Local.Sub F) {D D' : Local.Index 3}
    (h : D = D') (x : ((CobordismGeneral.Slices.forgetLast 2 ⋙ S.toDiagram).obj D) _⦋0⦌) :
    (F.map (eqToHom (congrArg (CobordismGeneral.Slices.forgetLast 2).obj h))).app (op ⦋0⦌) x.1 =
      (((CobordismGeneral.Slices.forgetLast 2 ⋙ S.toDiagram).map (eqToHom h)).app
        (op ⦋0⦌) x).1 := by
  subst h
  simp

/-- The lifted left part of a map of the sides is the map on the left part. -/
theorem lowerSide_val
    {g : (part (cubeWith 1 Local.pairCorner cornerSides)).toDiagram ⟶
      CobordismGeneral.Slices.forgetLast 2 ⋙ fieldBord (CobordismGeneral.Slices.slicedType 2)}
    (hg : IsLowerLeft g) {D : Local.Index 3}
    (z : ((part (cubeWith 1 Local.pairCorner Local.cornerLeft)).toDiagram.obj D) _⦋0⦌) :
    ((g.app D).app (op ⦋0⦌) (((sidesLeft 0).app D).app (op ⦋0⦌) z)) =
      (((lowerSide hg).app D).app (op ⦋0⦌) z).1 :=
  rfl

/-- The sheared sides over the first short edge are the lower hemisphere. -/
theorem shearedSides_lowerElement :
    ((fieldBord (CobordismGeneral.Slices.slicedType 2)).map (eqToHom (congrArg
      (CobordismGeneral.Slices.forgetLast 2).obj shortEdgeIndex))).app (op ⦋0⦌)
        (((shearedSides 0).app _).app (op ⦋0⦌)
          (((cubeSide (cornerSides_le.trans cornerBoundary_le) 1).app _).app (op ⦋0⦌)
            (((cubeUnit 1 (part cornerSides).toDiagram).app _).app (op ⦋0⦌) lowerElement))) =
      ((fieldBord (CobordismGeneral.Slices.slicedType 2)).map
        (eqToHom cubeCell_eq_forgetLast)).app (op ⦋0⦌) (shearedLower 0).1 :=
  ((congrArg (((fieldBord (CobordismGeneral.Slices.slicedType 2)).map
    (eqToHom (congrArg (CobordismGeneral.Slices.forgetLast 2).obj shortEdgeIndex))).app (op ⦋0⦌))
      ((congrArg (((shearedSides 0).app _).app (op ⦋0⦌)) cubeSide_lowerElement).trans
        (lowerSide_val (isLowerLeft_shearedSides (j := 0)) (leftEdgePoint 1)))).trans
    (val_map_eqToHom (halfSub 1 (-1)) shortEdgeIndex
      (((lowerSide (isLowerLeft_shearedSides (j := 0))).app _).app (op ⦋0⦌)
        (leftEdgePoint 1)))).trans (congrArg Subtype.val
    (lowerSide_shearedSides_leftEdgePoint (j := 0) shortEdgeIndex cubeCell_eq_forgetLast))

/-- The signs over the first short edge are those of the lower hemisphere. -/
theorem sideSigns_lowerElement :
    ((fieldBord (structureClassType 2 (Signs 2))).map (eqToHom (congrArg
      (CobordismGeneral.Slices.forgetLast 2).obj shortEdgeIndex))).app (op ⦋0⦌)
        ((sideSigns.app _).app (op ⦋0⦌) lowerElement) =
      ((fieldBord (structureClassType 2 (Signs 2))).map (eqToHom cubeCell_eq_forgetLast)).app
        (op ⦋0⦌) (((signMap 1).app (cubeCell 1)).app (op ⦋0⦌) (shearedLower 0).1) :=
  (app_map_eqToHom (signMap 1) _ _).trans ((congrArg (((signMap 1).app _).app (op ⦋0⦌))
    shearedSides_lowerElement).trans (app_map_eqToHom (signMap 1) _ _).symm)

/-- **The lower side** is the square over the first short edge. -/
theorem lowerMember_eq : lowerMember = sideSquare lowerElement := by
  let T := fieldBord (structureClassType 2 (Signs 2))
  have key : (T.map (eqToHom (congrArg (CobordismGeneral.Slices.forgetLast 2).obj
      shortEdgeIndex))).app (op ⦋0⦌) ((sideSigns.app _).app (op ⦋0⦌) lowerElement) =
      (T.map (eqToHom cubeCell_eq_forgetLast)).app (op ⦋0⦌)
        (((signMap 1).app (cubeCell 1)).app (op ⦋0⦌) (shearedLower 0).1) :=
    sideSigns_lowerElement
  have := congrArg ((T.map (eqToHom (cubeCell_eq_forgetLast.symm.trans cubeCell_eq_cell))).app
    (op ⦋0⦌)) key
  rw [map_eqToHom_eqToHom, map_eqToHom_eqToHom] at this
  exact this.symm

/-- **The upper side** is the square over the second short edge. -/
theorem upperMember_eq : upperMember = sideSquare upperElement := by
  obtain ⟨e, he⟩ := exists_rightEdgePoint 1
  let T := fieldBord (structureClassType 2 (Signs 2))
  let ε : Local.Index.mk 1 (CobordismGeneral.Generation.cubeIndex 2) ⟶
      (CobordismGeneral.Slices.forgetLast 2).obj
        ((lastTwo 1).obj (Local.Index.mk 1 (cellIndex 1 0))) := eqToHom e
  have hw : ((cubeEdgeFace 1).app _).app (op ⦋0⦌) ε =
      ((cubeSide (cornerSides_le.trans cornerBoundary_le) 1).app _).app (op ⦋0⦌)
        (((cubeUnit 1 (part cornerSides).toDiagram).app _).app (op ⦋0⦌) upperElement) :=
    Subtype.ext (he.trans (cubeUnit_cubeSide_val _ 1 _ (op ⦋0⦌) upperElement).symm)
  have hup : ((shearedSides 0).app _).app (op ⦋0⦌) (((cubeEdgeFace 1).app _).app (op ⦋0⦌)
      ε) = ((fieldBord (CobordismGeneral.Slices.slicedType 2)).map (eqToHom e)).app
        (op ⦋0⦌) (shearedUpper 0).1 := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app rightSliced_eq
      ((lastTwo 1).obj (Local.Index.mk 1 (cellIndex 1 0)))) (op ⦋0⦌)) ε
    rw [Functor.whiskerLeft_app, elementMap_app_eqToHom] at h
    exact h
  rw [hw] at hup
  have key : (sideSigns.app _).app (op ⦋0⦌) upperElement = (T.map (eqToHom e)).app (op ⦋0⦌)
      (((signMap 1).app (cubeCell 1)).app (op ⦋0⦌) (shearedUpper 0).1) :=
    (congrArg (((signMap 1).app _).app (op ⦋0⦌)) hup).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((signMap 1).naturality (eqToHom e)) (op ⦋0⦌)) (shearedUpper 0).1)
  have := congrArg ((T.map (eqToHom (sideIndex 1))).app (op ⦋0⦌)) key
  rw [map_eqToHom_eqToHom] at this
  exact this.symm

/-- A row of the square over an edge is the square over that end of the edge. -/
theorem sideIndex_map {a a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) :
    eqToHom (sideIndex a) ≫ cellMap 1 (𝟙 ⦋1⦌) θ =
      (lastTwo 1 ⋙ CobordismGeneral.Slices.forgetLast 2).map (cellMap 1 θ (𝟙 ⦋0⦌)) ≫
        eqToHom (sideIndex a') := by
  refine Prod.ext (by simp [CobordismGeneral.Slices.forgetLast]; rfl) ?_
  refine Quiver.Hom.unop_inj (funext fun i ↦ ?_)
  fin_cases i <;> simp <;> exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The bordisms on the sheared sides, with their signs. -/
abbrev signedSides : (part (cubeWith 1 Local.pairCorner cornerSides)).toDiagram ⟶
    CobordismGeneral.Slices.forgetLast 2 ⋙ fieldBord (structureClassType 2 (Signs 2)) :=
  shearedSides 0 ≫ Functor.whiskerLeft (CobordismGeneral.Slices.forgetLast 2) (signMap 1)

/-- An edge of the top times the cube, among the sides of the cube. -/
abbrev sideElement
    (z : ((part cornerSides).toDiagram.obj (Local.Index.mk 1 (cellIndex 1 0))) _⦋0⦌) :
    ((part (cubeWith 1 Local.pairCorner cornerSides)).toDiagram.obj
      ((lastTwo 1).obj (Local.Index.mk 1 (cellIndex 1 0)))) _⦋0⦌ :=
  ((cubeSide (cornerSides_le.trans cornerBoundary_le) 1).app _).app (op ⦋0⦌)
    (((cubeUnit 1 (part cornerSides).toDiagram).app _).app (op ⦋0⦌) z)

/-- The rows of the square over an edge are the squares over its ends. -/
theorem sideSquare_row (θ : ⦋0⦌ ⟶ ⦋1⦌)
    (z : ((part cornerSides).toDiagram.obj (Local.Index.mk 1 (cellIndex 1 0))) _⦋0⦌) :
    ((fieldBord (structureClassType 2 (Signs 2))).map (cellMap 1 (𝟙 ⦋1⦌) θ)).app (op ⦋0⦌)
        (sideSquare z) =
      ((fieldBord (structureClassType 2 (Signs 2))).map (eqToHom (sideIndex 0))).app (op ⦋0⦌)
        ((sideSigns.app _).app (op ⦋0⦌)
          (((part cornerSides).toDiagram.map (cellMap 1 θ (𝟙 ⦋0⦌))).app (op ⦋0⦌) z)) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (sideSigns.naturality (cellMap 1 θ (𝟙 ⦋0⦌))) (op ⦋0⦌)) z
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h
  rw [sideSquare, ← NatTrans.comp_app_apply, ← Functor.map_comp, sideIndex_map, Functor.map_comp,
    NatTrans.comp_app_apply, h]
  rfl

/-- **A face of the square at an end has no point.** -/
theorem sideSquare_face_mem {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋b⦌ ⟶ ⦋1⦌)
    (z : ((part cornerSides).toDiagram.obj (Local.Index.mk 1 (cellIndex 1 0))) _⦋0⦌)
    (hz : IsEndFace 1 (Local.face (((((part (cubeWith 1 Local.pairCorner
      cornerSides)).toDiagram.map (eqToHom shortEdgeIndex ≫ (appendLast 2).map (cellMap 1 α β))).app
        (op ⦋0⦌) (sideElement z))).1 : Local.Index.mk 1 (cubePairIndex 1) ⟶ _))) :
    orientedEmpty.Mem (((fieldBord (structureClassType 2 (Signs 2))).map (cellMap 1 α β)).app
      (op ⦋0⦌) (sideSquare z)) := by
  obtain ⟨h₁, e₁⟩ := CobordismGeneral.Values.appendLastAdjunction_unit_app
    (Local.Index.mk 1 (cellIndex 1 1))
  obtain ⟨h₂, e₂⟩ := CobordismGeneral.Values.appendLastAdjunction_unit_app
    (Local.Index.mk 1 (cellIndex a b))
  have hn := (appendLastAdjunction 2).unit.naturality (cellMap 1 α β)
  rw [Functor.id_map, e₁, e₂, Functor.comp_map] at hn
  have hg : eqToHom (sideIndex 1) ≫ cellMap 1 α β =
      (CobordismGeneral.Slices.forgetLast 2).map
        (eqToHom shortEdgeIndex ≫ (appendLast 2).map (cellMap 1 α β)) ≫ eqToHom h₂.symm := by
    rw [Functor.map_comp, eqToHom_map, Category.assoc, ← eqToHom_trans (sideIndex 1) h₁,
      Category.assoc, ← reassoc_of% hn, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hx := ConcreteCategory.congr_hom (NatTrans.congr_app (signedSides.naturality
    (eqToHom shortEdgeIndex ≫ (appendLast 2).map (cellMap 1 α β))) (op ⦋0⦌)) (sideElement z)
  rw [sideSquare, ← NatTrans.comp_app_apply, ← Functor.map_comp, hg, Functor.map_comp,
    NatTrans.comp_app_apply]
  exact orientedEmpty.mem_app _ (Eq.mp (congrArg orientedEmpty.Mem hx)
    (signMap_shearedSides_mem_orientedEmpty _ hz))

/-- **The columns of the squares of the sides have no point.** -/
theorem sideSquare_column_mem (v : Fin 2)
    (z : ((part cornerSides).toDiagram.obj (Local.Index.mk 1 (cellIndex 1 0))) _⦋0⦌) :
    orientedEmpty.Mem (((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))).app (op ⦋0⦌) (sideSquare z)) :=
  sideSquare_face_mem _ _ z (isEndFace_of_len_eq_zero rfl _)

/-- The faces at the outer vertex of the two short edges are at an end. -/
theorem isEndFace_sideElement {j : Fin 2} {t : Fin 4} (ht : t = 1 ∨ t = 3)
    {z : ((part cornerSides).toDiagram.obj (Local.Index.mk 1 (cellIndex 1 0))) _⦋0⦌}
    (hz : Local.vertexMap z.1 0 j = t) :
    IsEndFace 1 (Local.face (((((part (cubeWith 1 Local.pairCorner
      cornerSides)).toDiagram.map (eqToHom shortEdgeIndex ≫ (appendLast 2).map
        (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)))).app (op ⦋0⦌) (sideElement z))).1 :
          Local.Index.mk 1 (cubePairIndex 1) ⟶ _)) := by
  have h : ((((part (cubeWith 1 Local.pairCorner cornerSides)).toDiagram.map (eqToHom shortEdgeIndex
      ≫ (appendLast 2).map (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)))).app (op ⦋0⦌)
        (sideElement z))).1 = prefixHom 1 z.1 ≫ eqToHom shortEdgeIndex ≫ (appendLast 2).map
          (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) :=
    congrArg (· ≫ _) (cubeUnit_cubeSide_val _ 1 _ (op ⦋0⦌) z)
  rw [h]
  refine isEndFace_of_lastFace (ht.imp (fun e x hx ↦ Finset.mem_singleton.2 ?_)
    (fun e x hx ↦ Finset.mem_singleton.2 ?_))
  all_goals
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    rw [vertexMap_eqToHom_comp, ← e, ← hz]
    fin_cases q
    rfl

/-- **The shared row**: the upper row of the lower side is the lower row of the upper side. -/
theorem upperRow_lowerMember :
    ((fieldBord (structureClassType 2 (Signs 2))).map
        (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).app (op ⦋0⦌) lowerMember =
      ((fieldBord (structureClassType 2 (Signs 2))).map
        (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).app (op ⦋0⦌) upperMember := by
  rw [lowerMember_eq, upperMember_eq, sideSquare_row, sideSquare_row]
  refine congrArg (fun x ↦ ((fieldBord (structureClassType 2 (Signs 2))).map
    (eqToHom (sideIndex 0))).app (op ⦋0⦌) ((sideSigns.app _).app (op ⦋0⦌) x)) (Subtype.ext ?_)
  exact (pairFace_comp _ _ _ _).trans ((congrArg₂ pairFace (by decide) rfl).trans
    (pairFace_comp _ _ _ _).symm)

/-- **The lower row of the lower side has no point.** -/
theorem lowerRow_lowerMember_mem :
    orientedEmpty.Mem (((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).app (op ⦋0⦌) lowerMember) := by
  rw [lowerMember_eq]
  exact sideSquare_face_mem _ _ _ (isEndFace_sideElement (Or.inl rfl) rfl)

/-- **The upper row of the upper side has no point.** -/
theorem upperRow_upperMember_mem :
    orientedEmpty.Mem (((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).app (op ⦋0⦌) upperMember) := by
  rw [upperMember_eq]
  exact sideSquare_face_mem _ _ _ (isEndFace_sideElement (Or.inr rfl) rfl)

/-- **The columns of the lower side have no point.** -/
theorem column_lowerMember_mem (v : Fin 2) :
    orientedEmpty.Mem (((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))).app (op ⦋0⦌) lowerMember) := by
  rw [lowerMember_eq]
  exact sideSquare_column_mem v _

/-- **The columns of the upper side have no point.** -/
theorem column_upperMember_mem (v : Fin 2) :
    orientedEmpty.Mem (((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))).app (op ⦋0⦌) upperMember) := by
  rw [upperMember_eq]
  exact sideSquare_column_mem v _

variable {Z : Local.Diagram 2} {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Z}
  {φ : CobordismLow.Slices.forgetLast ⋙ curves ⟶ Z}
  (h : levelInclusion ≫ G = Functor.whiskerLeft CobordismLow.Slices.forgetLast orientedSlice ≫ φ)
  {z z' : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
  (hz : (Limits.pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z = lowerMember)
  (hz' : (Limits.pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z' =
    upperMember)

include hz hz' in
/-- **The middle rows of pinned sides have the same curves.** -/
theorem sideCurves_middle :
    ((orientedMembers h 1).squareRow 1 ≫ (orientedMembers h 1).curve 1).app (op ⦋0⦌) z =
      ((orientedMembers h 1).squareRow 0 ≫ (orientedMembers h 1).curve 1).app (op ⦋0⦌) z' := by
  refine congrArg ((rowCurves 1 1).app (op ⦋0⦌)) ?_
  exact (((orientedMembers h 1).snd_pinMap_app _ _ _).trans (congrArg _ hz)).trans
    (upperRow_lowerMember.trans
      (((orientedMembers h 1).snd_pinMap_app _ _ _).trans (congrArg _ hz')).symm)

variable {F : Local.Diagram 1} {q : curves ⟶ F} {r : pointLines ⟶ F}
  (hr : (Rotation.emptyPart (frameType 1 1)).ι ≫ q = toPointLines emptyLines ≫ r)

include hr in
/-- **Rows without points go to the point.** -/
theorem rowCurves_of_mem {a : ℕ}
    (x : ((fieldBord (structureClassType 2 (Signs 2))).obj (Local.Index.mk 1 (cellIndex a 0))) _⦋0⦌)
    (hx : orientedEmpty.Mem x) :
    (q.app _).app (op ⦋0⦌) ((rowCurves 1 a).app (op ⦋0⦌) x) =
      (r.app (lineIndex 1 ⦋a⦌)).app (op ⦋0⦌) HigherCat.pointVertex := by
  refine Eq.trans (congrArg (fun k ↦ (k.app (lineIndex 1 ⦋a⦌)).app (op ⦋0⦌)
    (⟨_, rowCurves_mem_emptyPart x hx⟩ : ((emptyLines.obj (lineIndex 1 ⦋a⦌))) _⦋0⦌)) hr) ?_
  exact congrArg ((r.app (lineIndex 1 ⦋a⦌)).app (op ⦋0⦌))
    (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))

include hr in
/-- Rows over one level without points are idle at the point. -/
theorem rowCurves_eq_cutsAt
    (x : ((fieldBord (structureClassType 2 (Signs 2))).obj (Local.Index.mk 1 (cellIndex 1 0))) _⦋0⦌)
    (hx : orientedEmpty.Mem x) :
    (q.app _).app (op ⦋0⦌) ((rowCurves 1 1).app (op ⦋0⦌) x) =
      cutsAt (SimplexCategory.σ (0 : Fin 1))
        ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex) :=
  (rowCurves_of_mem hr x hx).trans (ConcreteCategory.congr_hom (NatTrans.congr_app
    (r.naturality (Codiagonal.lineMap 1 (SimplexCategory.σ (0 : Fin 1)))) (op ⦋0⦌))
      HigherCat.pointVertex)

include hr hz in
/-- **The outer row of the lower side** is idle at the point. -/
theorem sideCurves_lower :
    (q.app _).app (op ⦋0⦌)
        (((orientedMembers h 1).squareRow 0 ≫ (orientedMembers h 1).curve 1).app (op ⦋0⦌) z) =
      cutsAt (SimplexCategory.σ (0 : Fin 1))
        ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex) := by
  refine rowCurves_eq_cutsAt hr _ ?_
  exact (congrArg orientedEmpty.Mem (((orientedMembers h 1).snd_pinMap_app _ _ _).trans
    (congrArg _ hz))).mpr lowerRow_lowerMember_mem

include hr hz' in
/-- **The outer row of the upper side** is idle at the point. -/
theorem sideCurves_upper :
    (q.app _).app (op ⦋0⦌)
        (((orientedMembers h 1).squareRow 1 ≫ (orientedMembers h 1).curve 1).app (op ⦋0⦌) z') =
      cutsAt (SimplexCategory.σ (0 : Fin 1))
        ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex) := by
  refine rowCurves_eq_cutsAt hr _ ?_
  exact (congrArg orientedEmpty.Mem (((orientedMembers h 1).snd_pinMap_app _ _ _).trans
    (congrArg _ hz'))).mpr upperRow_upperMember_mem

end FusionFieldTheory.Extension
