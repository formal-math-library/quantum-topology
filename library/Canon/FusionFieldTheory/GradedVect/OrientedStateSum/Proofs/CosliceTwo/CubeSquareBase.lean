import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.CubeSquare

/-!
# Squares from slabs over the base

Over the base taken in two stages the square of a slab is the image of the face of the slab
without its new first vertex.

## Main results

* `FusionFieldTheory.CosliceTwo.cubeSquare_forget`: **the square of a slab lies over its outer
  face.**
-/

open CategoryTheory Simplicial Opposite HigherCat
open FusionFieldTheory.Codiagonal (CubeCells pairIndex pairHom total edgeOfSides lineFunctor
  lineIndex diagramMap colCollapse colLevels constantColumns constantColumnsFunctor totalFunctor
  rowCellsFunctor planeHom rowsUnit constantRows)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

section Generic

variable {m : ℕ} {K : SSet.{0}}

/-- A map of families takes squares to squares. -/
theorem familySquare_map {T T' : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
    (α : T ⟶ T') (y : K ⟶ ((T.obj (op ⦋1⦌)).obj (m : SegalGamma)).obj (op vertGrid)) :
    familySquare y ≫ ((Functor.curry.map (Functor.whiskerLeft entries
        (Functor.uncurry.map (Functor.whiskerRight α diagramFunctor))) :
          familyObj T ⟶ familyObj T').app (m : SegalGamma)).app (op (pairIndex ⦋1⦌ ⦋1⦌)) =
      familySquare (y ≫ ((α.app (op ⦋1⦌)).app (m : SegalGamma)).app (op vertGrid)) := by
  let a := α.app (op ⦋1⦌)
  let y' := y ≫ (a.app (m : SegalGamma)).app (op vertGrid)
  have hh : (y ≫ ((T.obj (op ⦋1⦌)).obj (m : SegalGamma)).map gridBottom.op) ≫
      (a.app (m : SegalGamma)).app (op (pairIndex ⦋1⦌ ⦋0⦌)) =
      y' ≫ ((T'.obj (op ⦋1⦌)).obj (m : SegalGamma)).map gridBottom.op :=
    (Category.assoc _ _ _).trans ((congrArg (y ≫ ·)
      ((a.app (m : SegalGamma)).naturality gridBottom.op)).trans (Category.assoc _ _ _).symm)
  delta familySquare verticalEdge
  refine (Codiagonal.edgeOfSides_diagramMap m _ _ (verticalEdge_meet y) a
    ((congrArg (· ≫ _) hh).trans (verticalEdge_meet y'))).trans ?_
  exact Codiagonal.eq_edgeOfSides m _ _ (verticalEdge_meet y')
    ((Codiagonal.edgeOfSides_horEdge m _ _ _).trans (congrArg (· ≫ _) hh))
    (Codiagonal.edgeOfSides_verEdge m _ _ _)

/-- A family of extensions by a constant first direction: its squares are units. -/
theorem familySquare_rowsFunctor
    (A : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1))
    (w : K ⟶ ((A.obj (op ⦋1⦌)).obj (m : SegalGamma)).obj (op (lineFunctor.obj ⦋1⦌))) :
    familySquare (T := A ⋙ rowsFunctor) w =
      w ≫ ((rowsUnit (A.obj (op ⦋1⦌))).app (m : SegalGamma)).app (op (lineFunctor.obj ⦋1⦌)) := by
  let B := A.obj (op ⦋1⦌)
  let C := constantRows B
  have h : ∀ {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) (hb : Codiagonal.IsBelow f g)
      (u : pairIndex a b ⟶ vertGrid), u 1 = g →
      (w ≫ ((rowsUnit B).app (m : SegalGamma)).app (op (lineFunctor.obj ⦋1⦌))) ≫
          Codiagonal.restrict C m f g hb =
        (w ≫ (C.obj (m : SegalGamma)).map u.op) ≫ (Codiagonal.toLevels C m).app _ := by
    intro a b f g hb u hu
    refine (congrArg (fun t ↦ (w ≫ t) ≫ _) (rowsUnit_app_line B (m : SegalGamma) ⦋1⦌)).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (w ≫ ·) ((Codiagonal.ofSquares_restrict C m f g hb).trans ?_)
    exact congrArg (fun t ↦ (B.obj (m : SegalGamma)).map t ≫ _)
      (Quiver.Hom.unop_inj (funext fun _ ↦ hu.symm))
  refine (Codiagonal.eq_edgeOfSides (C := C) m _ _ (verticalEdge_meet (C := C) w) ?_ ?_).symm
  · exact h _ _ _ gridBottom rfl
  · exact (h _ _ _ (𝟙 vertGrid) rfl).trans (congrArg (· ≫ _)
      ((congrArg (w ≫ ·) ((C.obj (m : SegalGamma)).map_id _)).trans (Category.comp_id _)))

/-- An edge with the sides of a square of the extension by columns is a unit. -/
theorem edgeOfSides_eq_baseUnit (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)
    (z : K ⟶ (B.obj (m : SegalGamma)).obj (op (lineFunctor.obj ⦋1⦌)))
    {h : K ⟶ ((constantColumns B).obj (m : SegalGamma)).obj (op (pairIndex ⦋1⦌ ⦋0⦌))}
    {v : K ⟶ ((constantColumns B).obj (m : SegalGamma)).obj (op (pairIndex ⦋0⦌ ⦋1⦌))}
    (w : h ≫ ((constantColumns B).obj (m : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op =
      v ≫ ((constantColumns B).obj (m : SegalGamma)).map
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op)
    (hh : h = z ≫ (B.obj (m : SegalGamma)).map ((initFunctor 1).map
      (planeHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).op)
    (hv : v = z ≫ (B.obj (m : SegalGamma)).map ((initFunctor 1).map
      (planeHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌))).op) :
    edgeOfSides m h v w =
      z ≫ ((Codiagonal.baseUnit B).app (m : SegalGamma)).app (op (lineFunctor.obj ⦋1⦌)) := by
  let C := constantColumns B
  have e : ((Codiagonal.baseUnit B).app (m : SegalGamma)).app (op (lineFunctor.obj ⦋1⦌)) =
      ((Codiagonal.ofSquares C).app (m : SegalGamma)).app (op (lineFunctor.obj ⦋1⦌)) :=
    (congrArg (· ≫ ((Codiagonal.ofSquares C).app (m : SegalGamma)).app
      (op (lineFunctor.obj ⦋1⦌))) ((B.obj (m : SegalGamma)).map_id _)).trans (Category.id_comp _)
  subst hh hv
  refine (Codiagonal.eq_edgeOfSides m _ _ w ?_ ?_).symm <;>
    exact (congrArg (fun t ↦ (z ≫ t) ≫ _) e).trans ((Category.assoc _ _ _).trans
      ((congrArg (z ≫ ·) (Codiagonal.ofSquares_restrict C m _ _ _)).trans
        (Category.assoc _ _ _).symm))

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

variable (C) in
/-- The operators of a row are those of the target at the entries. -/
theorem rowsAt_map (s : (Fin 1 → SimplexCategory)ᵒᵖ) (r : SegalGamma)
    {a b : (Fin 1 → SimplexCategory)ᵒᵖ} (u : a ⟶ b) :
    (((rowsAt C).obj s).obj r).map u =
      (Functor.uncurry.obj C).map
        (rowEntries.map (X := (s, (r, a))) (Y := (s, (r, b))) (𝟙 s, (𝟙 r, u))) :=
  rfl

/-- An image of an edge of two sides is the edge of their images. -/
theorem edgeOfSides_comp_diagramMap (α : C ⟶ C')
    {h : K ⟶ (C.obj (m : SegalGamma)).obj (op (pairIndex ⦋1⦌ ⦋0⦌))}
    {v : K ⟶ (C.obj (m : SegalGamma)).obj (op (pairIndex ⦋0⦌ ⦋1⦌))}
    {h' : K ⟶ (C'.obj (m : SegalGamma)).obj (op (pairIndex ⦋1⦌ ⦋0⦌))}
    {v' : K ⟶ (C'.obj (m : SegalGamma)).obj (op (pairIndex ⦋0⦌ ⦋1⦌))}
    (w : h ≫ (C.obj (m : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op =
      v ≫ (C.obj (m : SegalGamma)).map
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op)
    (hh : h ≫ (α.app (m : SegalGamma)).app _ = h') (hv : v ≫ (α.app (m : SegalGamma)).app _ = v') :
    ∃ w', edgeOfSides m h v w ≫ (diagramMap α).app (lineIndex m ⦋1⦌) = edgeOfSides m h' v' w' := by
  subst hh hv
  refine ⟨?_, Codiagonal.edgeOfSides_diagramMap m h v w α _⟩
  exact (Category.assoc _ _ _).trans ((congrArg (h ≫ ·)
    ((α.app (m : SegalGamma)).naturality _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) w).trans ((Category.assoc _ _ _).trans ((congrArg (v ≫ ·)
        ((α.app (m : SegalGamma)).naturality _)).trans (Category.assoc _ _ _).symm)))))

/-- The first component of a cell with given vertices. -/
theorem objectLift_restrictObjectsι (S : SimplicialObject (NUpleSimplicialSpace.{0} 2))
    {a : SimplexCategoryᵒᵖ} {q : (Fin 2 → SimplexCategory)ᵒᵖ} (x : K ⟶ (S.obj a).obj q)
    (o : Fin (a.unop.len + 1) → (K ⟶ (S.obj (op ⦋0⦌)).obj (op (zeroIndex 2))))
    (h : ∀ v, x ≫ (S.map (SimplexCategory.const ⦋0⦌ a.unop v).op).app q =
      o v ≫ (S.obj (op ⦋0⦌)).map (toZero q.unop).op) :
    objectLift S x o h ≫ (((restrictObjectsι 2).app S).app a).app q = x := by
  rw [restrictObjectsι_app_app_app]
  exact hoPullback.lift_fst (objectLift_spec S x o h)

variable (C) in
/-- The square of the unit of a row in the base is the unit of the base. -/
theorem familySquare_doubleUnit
    (θ : K ⟶ (C.obj (m : SegalGamma)).obj (op (pairIndex ⦋1⦌ ⦋1⦌))) :
    familySquare (T := baseFamily C)
        ((θ ≫ ((columnsIso C).hom.app (m : SegalGamma)).app (op (pairIndex ⦋1⦌ ⦋1⦌))) ≫
          ((Codiagonal.baseUnit ((rowsAt C).obj (op (lineFunctor.obj ⦋1⦌)))).app
            (m : SegalGamma)).app (op (lineFunctor.obj ⦋1⦌))) =
      θ ≫ ((doubleUnit C).app (m : SegalGamma)).app (op (pairIndex ⦋1⦌ ⦋1⦌)) :=
  (familySquare_rowsFunctor (baseColumns C) _).trans ((Category.assoc _ _ _).trans
    ((Category.assoc _ _ _).trans (congrArg (θ ≫ ·)
      (doubleUnit_app C m (op (pairIndex ⦋1⦌ ⦋1⦌))).symm)))

end Generic

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {K : SSet.{0}} (c : CubeCells (firstTwo.obj Z) m K)

/-- The vertical grid from the strict one. -/
abbrev vertCollapse : colLevels.obj vertGrid ⟶ vertGrid :=
  have := isIso_colCollapse_vertical ⦋1⦌
  inv (colCollapse.app vertGrid)

/-- The strict vertical grid keeps the height. -/
theorem vertCollapse_one : vertCollapse 1 = 𝟙 (⦋1⦌ : SimplexCategory) := by
  have := isIso_colCollapse_vertical ⦋1⦌
  exact (Category.id_comp _).symm.trans
    (congrFun (IsIso.hom_inv_id (colCollapse.app vertGrid)) (1 : Fin 2))

variable (Z) in
/-- The rows over the vertical grid, evaluated. -/
abbrev vertEval :
    Codiagonal.rowCells ((gridPower Z).obj (op vertGrid)) ⟶
      (rowsAt (firstTwo.obj Z)).obj (op (Codiagonal.lineFunctor.obj ⦋1⦌)) :=
  rowCellsFunctor.map ((gridPower Z).map vertCollapse.op) ≫ (gridEval Z).app (op vertGrid)

/-- The evaluated rows are values. -/
theorem vertEval_app (p : Fin 2 → SimplexCategory) :
    ((constantColumnsFunctor.map (vertEval Z)).app (m : SegalGamma)).app (op p) =
      gridCellValue Z m (evalCollapse vertGrid ((initFunctor 1).obj p))
        (evalGeneric vertGrid ((initFunctor 1).obj p) ≫ gridIndex.map vertCollapse) :=
  gridPower_map_gridCellValue Z m vertCollapse (evalCollapse vertGrid ((initFunctor 1).obj p))
    (evalGeneric vertGrid ((initFunctor 1).obj p))

/-- The section of the pinned base lies over the bases. -/
theorem pinnedUnder_basePinnedBase {n : SimplexCategory} (q : Fin 2 → SimplexCategory)
    [IsIso (colCollapse.app q)] :
    pinnedUnder Z m n q ≫ (((basePinnedBase Z).app (m : SegalGamma)).app (op n)).app (op q) =
      (((gridProj Z).app (op q)).app (m : SegalGamma)).app (op (lineFunctor.obj n)) ≫
        (((gridBase Z).map (inv (colCollapse.app q)).op).app (m : SegalGamma)).app
          (op (lineFunctor.obj n)) := by
  have := isIso_strictBase_app Z ((m : SegalGamma), op n) q
  have e : (((basePinnedBase Z).app (m : SegalGamma)).app (op n)).app (op q) =
      (hoPullbackFunctor.snd ((byLength ⋙ asCells).map (gridProj Z))
        ((byLength ⋙ asCells).map (strictBase Z))).app (((m : SegalGamma), op n), op q) := by
    refine Eq.trans (b := ((hoPullbackFunctor.snd ((byLength ⋙ asCells).map (gridProj Z))
      ((byLength ⋙ asCells).map (strictBase Z))).app
        (((m : SegalGamma), op n), op q) ≫ 𝟙 _) ≫ 𝟙 _)
        rfl ?_
    exact (Category.comp_id _).trans (Category.comp_id _)
  delta pinnedUnder isoSection
  refine (congrArg (_ ≫ ·) e).trans ((hoPullback.lift_snd _).trans (congrArg (_ ≫ ·) ?_))
  refine IsIso.inv_eq_of_hom_inv_id ?_
  refine Eq.trans (congrArg (fun t : (gridBase Z).obj _ ⟶ (gridBase Z).obj _ ↦
    (t.app (m : SegalGamma)).app (op (lineFunctor.obj n)))
      ((gridBase Z).map_comp (colCollapse.app q).op (inv (colCollapse.app q)).op).symm) ?_
  rw [← op_comp, IsIso.inv_hom_id, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The projection of the levels at one cell. -/
theorem levelsBase_app_app (r : SegalGamma) (n : SimplexCategory) (q : Fin 2 → SimplexCategory) :
    (((levelsBase Z).app (op n)).app r).app (op q) =
      (((restrictObjectsι 2).app ((basePinned Z).obj r)).app (op n)).app (op q) ≫
        (((basePinnedBase Z).app r).app (op n)).app (op q) ≫
          (((baseEval Z).app (op q)).app r).app (op (lineFunctor.obj n)) := by
  refine Eq.trans (b := ((((restrictObjectsι 2).app ((basePinned Z).obj r)).app (op n)).app (op q) ≫
    𝟙 _ ≫ (((basePinnedBase Z).app r).app (op n)).app (op q) ≫
      (((baseEval Z).app (op q)).app r).app (op (lineFunctor.obj n))) ≫ 𝟙 _) rfl ?_
  exact (Category.comp_id _).trans (congrArg (_ ≫ ·) (Category.id_comp _))

/-- The outer face of a slab, as a cell of the first stage. -/
abbrev faceColumns :
    K ⟶ (((rowsAt (firstTwo.obj Z)).obj (op (lineFunctor.obj ⦋1⦌))).obj (m : SegalGamma)).obj
      (op (lineFunctor.obj ⦋1⦌)) :=
  (c.cube ≫ ((firstTwo.obj Z).obj (m : SegalGamma)).map
      (Codiagonal.shiftTail.app (pairIndex ⦋1⦌ ⦋1⦌)).op) ≫
    ((columnsIso (firstTwo.obj Z)).hom.app (m : SegalGamma)).app (op (pairIndex ⦋1⦌ ⦋1⦌))

/-- A side of the edge over the grid, evaluated, is a side of the outer face. -/
theorem faceColumns_value {a : Fin 1 → SimplexCategory} (u : a ⟶ lineFunctor.obj ⦋1⦌) :
    faceColumns c ≫ (((rowsAt (firstTwo.obj Z)).obj (op (lineFunctor.obj ⦋1⦌))).obj
        (m : SegalGamma)).map u.op =
      c.cube ≫ Z.map (placeMap m (triple (u 0 ≫ SimplexCategory.δ (n := 1) 0)
        (𝟙 (⦋1⦌ : SimplexCategory)) (𝟙 (⦋0⦌ : SimplexCategory)) :
          evalPlace vertGrid a ⟶ (appendZeroFunctor 2 1).obj
            (Codiagonal.shiftLevels.obj (pairIndex ⦋1⦌ ⦋1⦌)))) := by
  let G := Functor.uncurry.obj (firstTwo.obj Z)
  let s₀ : (Fin 1 → SimplexCategory)ᵒᵖ := op (lineFunctor.obj ⦋1⦌)
  let v := rowEntries.map (X := (s₀, ((m : SegalGamma), op (lineFunctor.obj ⦋1⦌))))
    (Y := (s₀, ((m : SegalGamma), op a)))
    (𝟙 s₀, (CategoryStruct.id (obj := SegalGamma) (m : SegalGamma), u.op))
  have e : (((rowsAt (firstTwo.obj Z)).obj s₀).obj (m : SegalGamma)).map u.op = G.map v :=
    rowsAt_map (firstTwo.obj Z) s₀ (m : SegalGamma) u.op
  refine (congrArg (faceColumns c ≫ ·) (e.trans (uncurry_firstTwo_map Z v))).trans ?_
  refine (congrArg (fun t ↦ (_ ≫ t) ≫ _) (columnsIso_app _ _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (c.cube ≫ ·) ?_))
  refine ((congrArg (_ ≫ ·) (Z.map_comp _ _).symm).trans (Z.map_comp _ _).symm).trans
    (congrArg Z.map (Prod.ext ?_ (Quiver.Hom.unop_inj (funext fun i ↦ ?_))))
  · exact (Category.id_comp _).trans (Category.id_comp _)
  · fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- **The cell of the levels of a slab lies over the unit of its outer face.** -/
theorem cubeLevel_levelsBase :
    cubeLevel c ≫ (((levelsBase Z).app (op ⦋1⦌)).app (m : SegalGamma)).app (op vertGrid) =
      faceColumns c ≫
        ((Codiagonal.baseUnit ((rowsAt (firstTwo.obj Z)).obj (op (lineFunctor.obj ⦋1⦌)))).app
          (m : SegalGamma)).app (op (lineFunctor.obj ⦋1⦌)) := by
  have := isIso_colCollapse_vertical ⦋1⦌
  let X := (gridPower Z).obj (op vertGrid)
  let F := constantColumnsFunctor ⋙ totalFunctor
  rw [levelsBase_app_app]
  delta levels cubeLevel
  dsimp -proj only
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (objectLift_restrictObjectsι _ _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (gridEdge c ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (pinnedUnder_basePinnedBase vertGrid)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (congrArg (fun t : F.obj _ ⟶ F.obj _ ↦
        (t.app (m : SegalGamma)).app (op (lineFunctor.obj ⦋1⦌)))
          (F.map_comp (rowCellsFunctor.map ((gridPower Z).map vertCollapse.op))
            ((gridEval Z).app (op vertGrid))).symm)))))).trans ?_)
  refine (Category.assoc (gridEdge c) ((diagramMap (Codiagonal.decalageProj X)).app
    (lineIndex m ⦋1⦌)) ((diagramMap (constantColumnsFunctor.map (vertEval Z))).app
      (lineIndex m ⦋1⦌))).symm.trans ?_
  obtain ⟨w₁, e₁⟩ := edgeOfSides_comp_diagramMap (Codiagonal.decalageProj X) (grid_meet c)
    (Codiagonal.decalageCell_decalageProj _ _ _ (gridHor_tail c) (gridHor_head c))
    (Codiagonal.decalageCell_decalageProj _ _ _ (gridVer_tail c) (gridVer_head c))
  obtain ⟨w₂, e₂⟩ := edgeOfSides_comp_diagramMap (constantColumnsFunctor.map (vertEval Z)) w₁
    rfl rfl
  delta gridEdge
  refine (congrArg (· ≫ _) e₁).trans (e₂.trans (edgeOfSides_eq_baseUnit _ _ w₂ ?_ ?_))
  · refine (congrArg (gridHorRow c ≫ ·)
      (vertEval_app (Z := Z) (m := m) (pairIndex ⦋1⦌ ⦋0⦌))).trans ?_
    refine Eq.trans ?_ (faceColumns_value c _).symm
    refine (Category.assoc _ _ _).trans (congrArg (c.cube ≫ ·)
      ((gridPull_gridCellValue Z m _ _ _).trans (congrArg Z.map (congrArg (placeMap m)
        (triple_ext ?_ ?_ ?_)))))
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
    · exact (Category.id_comp _).trans vertCollapse_one
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  · refine (congrArg (gridVerRow c ≫ ·)
      (vertEval_app (Z := Z) (m := m) (pairIndex ⦋0⦌ ⦋1⦌))).trans ?_
    refine Eq.trans ?_ (faceColumns_value c _).symm
    refine ((Category.assoc _ _ _).trans (congrArg (c.column ≫ ·)
      (gridConst_gridCellValue Z m _ _))).trans ?_
    let b : evalPlace vertGrid ((initFunctor 1).obj (pairIndex ⦋0⦌ ⦋1⦌)) ⟶
        (appendZeroFunctor 2 1).obj (pairIndex ⦋0⦌ ⦋1⦌) :=
      triple (𝟙 (⦋0⦌ : SimplexCategory)) (𝟙 (⦋1⦌ : SimplexCategory)) (𝟙 (⦋0⦌ : SimplexCategory))
    have key := (comp_map_placeMap c.column _ b).symm.trans
      ((congrArg (· ≫ Z.map (placeMap m b)) c.cube_column.symm).trans
        (comp_map_placeMap c.cube _ b))
    refine Eq.trans ?_ (key.trans ?_)
    · refine congrArg (fun t ↦ c.column ≫ Z.map (placeMap m t)) (funext fun i ↦ ?_)
      fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _
    · refine congrArg (fun t ↦ c.cube ≫ Z.map (placeMap m t)) (funext fun i ↦ ?_)
      fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- **The square of a slab lies over its outer face.** -/
theorem cubeSquare_forget :
    cubeSquare c ≫ ((forget Z).app (m : SegalGamma)).app (op (pairIndex ⦋1⦌ ⦋1⦌)) =
      (c.cube ≫ ((firstTwo.obj Z).obj (m : SegalGamma)).map
        (Codiagonal.shiftTail.app (pairIndex ⦋1⦌ ⦋1⦌)).op) ≫
          ((doubleUnit (firstTwo.obj Z)).app (m : SegalGamma)).app
            (op (pairIndex ⦋1⦌ ⦋1⦌)) := by
  delta cubeSquare forget
  refine (familySquare_map (levelsBase Z) (cubeLevel c)).trans ?_
  exact (congrArg (familySquare (T := baseFamily (firstTwo.obj Z))) (cubeLevel_levelsBase c)).trans
    (familySquare_doubleUnit (firstTwo.obj Z) _)

end FusionFieldTheory.CosliceTwo
