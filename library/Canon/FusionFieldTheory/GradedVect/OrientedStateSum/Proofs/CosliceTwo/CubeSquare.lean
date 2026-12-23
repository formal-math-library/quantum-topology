import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.CubeLevel

/-!
# Squares of the two-level lax coslice from slabs

The cell of the levels of a slab, with a degenerate horizontal side, is a square of the two-level
lax coslice. Its rows are the edges at the two ends of the slab in the first row, and its columns
are degenerate at the ends of these edges.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.cubeSquare`: **the square of a slab.**
* `FusionFieldTheory.CosliceTwo.cubeSquare_row`: its rows.
* `FusionFieldTheory.CosliceTwo.cubeSquare_column`: its columns.
-/

open CategoryTheory Simplicial Opposite HigherCat
open FusionFieldTheory.Codiagonal (CubeCells pairIndex pairHom total pointOfCell edgeOfSides
  lineFunctor lineIndex lineMap diagram diagramMap)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The index of a point as the index without steps. -/
abbrev squarePointGrid : pairIndex ⦋0⦌ ⦋0⦌ ⟶ zeroIndex 2 := fun _ ↦ SimplexCategory.const _ ⦋0⦌ 0

/-- A cell without steps as a point of the total space is its square restricted to the
triangle. -/
theorem map_pointOfCell (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (m : ℕ) :
    (C.obj (m : SegalGamma)).map squarePointGrid.op ≫ pointOfCell C m =
      (Codiagonal.ofSquaresDiagram C).app (pointLine (m : SegalGamma)) := by
  have := Codiagonal.isIso_restrict_zero C m
  refine (cancel_mono (Codiagonal.restrict C m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
    (Codiagonal.isBelow_point _ _))).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (Codiagonal.pointOfCell_restrict C m)).trans (Eq.trans ?_
      (Codiagonal.ofSquares_restrict C m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)).symm))
  refine congrArg (fun t ↦ (C.obj (m : SegalGamma)).map t ≫ _) (Quiver.Hom.unop_inj ?_)
  exact funext fun i ↦ SimplexCategory.isTerminalZero.hom_ext _ _

/-- The maps of the total spaces of a family are those of the family and of the total spaces. -/
theorem familyObj_obj_map (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (r : SegalGamma) {q q' : Fin 2 → SimplexCategory} (u : q' ⟶ q) :
    ((familyObj T).obj r).map u.op =
      (diagramMap (T.map (u 0).op)).app (r, op (lineFunctor.obj (q 1))) ≫
        (diagram (T.obj (op (q' 0)))).map (X := (r, op (lineFunctor.obj (q 1))))
          (Y := (r, op (lineFunctor.obj (q' 1)))) (𝟙 r, (lineFunctor.map (u 1)).op) :=
  rfl

section Objects

variable {K : SSet.{0}} (S : SimplicialObject (NUpleSimplicialSpace.{0} 2))
  {a a' : SimplexCategoryᵒᵖ} {q : (Fin 2 → SimplexCategory)ᵒᵖ}

/-- The levels with pinned objects, along the lengths. -/
theorem restrictObjects_map_app (f : a ⟶ a') :
    (((restrictObjects 2).obj S).map f).app q =
      (hoPullbackFunctor (F := simplicialLevels 2)
        (Functor.uncurry.map (Functor.uncurry.map (vertexMaps 2)))
        (Functor.uncurry.map (Functor.uncurry.map
          (Functor.whiskerLeft ((evaluation SimplexCategoryᵒᵖ _).obj (op ⦋0⦌))
            (Functor.whiskerRight (zeroDegeneracies 2) (vertexPowers 2)))))).map
        (X := ((S, a), q)) (Y := ((S, a'), q)) ((𝟙 S, f), 𝟙 q) :=
  rfl

/-- The cell with given vertices moves with the lengths. -/
theorem objectLift_map_length {x : K ⟶ (S.obj a).obj q}
    {o : Fin (a.unop.len + 1) → (K ⟶ (S.obj (op ⦋0⦌)).obj (op (zeroIndex 2)))}
    (h : ∀ v, x ≫ (S.map (SimplexCategory.const ⦋0⦌ a.unop v).op).app q =
      o v ≫ (S.obj (op ⦋0⦌)).map (toZero q.unop).op) (f : a ⟶ a')
    (h' : ∀ v, (x ≫ (S.map f).app q) ≫
        (S.map (SimplexCategory.const ⦋0⦌ a'.unop v).op).app q =
      o (f.unop.toOrderHom v) ≫ (S.obj (op ⦋0⦌)).map (toZero q.unop).op) :
    objectLift S x o h ≫ (((restrictObjects 2).obj S).map f).app q =
      objectLift S (x ≫ (S.map f).app q) (fun v ↦ o (f.unop.toOrderHom v)) h' := by
  refine (congrArg (objectLift S x o h ≫ ·) (restrictObjects_map_app S f)).trans ?_
  let v : ((S, a), q) ⟶ ((S, a'), q) := ((𝟙 S, f), 𝟙 q)
  refine (hoPullback.lift_map (objectLift_spec S x o h) _ _ _
    ((Functor.uncurry.map (Functor.uncurry.map (vertexMaps 2))).naturality v).symm
    ((Functor.uncurry.map (Functor.uncurry.map (Functor.whiskerLeft
      ((evaluation SimplexCategoryᵒᵖ (NUpleSimplicialSpace.{0} 2)).obj (op ⦋0⦌))
      (Functor.whiskerRight (zeroDegeneracies 2) (vertexPowers 2))))).naturality v).symm).trans
    (hoPullback.lift_congr _ ?_ ?_)
  · exact congrArg (x ≫ ·) (by simp [v])
  · refine vertexPower.hom_ext fun v ↦ ?_
    simp
    rfl

omit S in
/-- The vertices of a cell with given vertices are degenerate sections of the objects. -/
theorem objectLift_vertex (F : SegalGamma ⥤ SimplicialObject (NUpleSimplicialSpace.{0} 2))
    (r : SegalGamma) {n : SimplexCategory} {k : Fin 2 → SimplexCategory}
    {x : K ⟶ ((F.obj r).obj (op n)).obj (op k)}
    {o : Fin (n.len + 1) → (K ⟶ ((F.obj r).obj (op ⦋0⦌)).obj (op (zeroIndex 2)))}
    (h : ∀ v, x ≫ ((F.obj r).map (SimplexCategory.const ⦋0⦌ n v).op).app (op k) =
      o v ≫ ((F.obj r).obj (op ⦋0⦌)).map (toZero k).op) (i : Fin (n.len + 1)) :
    objectLift (F.obj r) (a := op n) (q := op k) x o h ≫
        (((F ⋙ restrictObjects 2).flip.map (SimplexCategory.const ⦋0⦌ n i).op).app r).app (op k) =
      (o i ≫ (pinObjects.app (F.obj r)).app (op ⦋0⦌)) ≫
        (((F ⋙ restrictObjects 2).flip.obj (op ⦋0⦌)).obj r).map (toZero k).op := by
  have h₀ : ∀ v : Fin ((⦋0⦌ : SimplexCategory).len + 1), o i ≫
      ((F.obj r).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ v).op).app (op (zeroIndex 2)) =
        o i ≫ ((F.obj r).obj (op ⦋0⦌)).map (toZero (zeroIndex 2)).op := fun v ↦ by
    rw [SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const ⦋0⦌ ⦋0⦌ v) (𝟙 _),
      hom_zeroIndex_ext (toZero (zeroIndex 2)) (𝟙 _), op_id, op_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl
  refine (objectLift_map_length (F.obj r) h (SimplexCategory.const ⦋0⦌ n i).op
    (fun v ↦ (congrArg (· ≫ _) (h i)).trans
      (objectLift_vertices_map (F.obj r) h₀ (toZero k).op v))).trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ _) (comp_pinObjects_eq_objectLift (F.obj r) (o i)
    (fun _ ↦ o i) h₀)).trans (objectLift_map (F.obj r) h₀ (toZero k).op)).symm
  exact hoPullback.lift_congr _ (h i) rfl

end Objects

section Vertical

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {m : ℕ} {K : SSet.{0}}
  (y : K ⟶ (C.obj (m : SegalGamma)).obj (op vertGrid))

/-- The bottom of the vertical grid. -/
abbrev gridBottom : pairIndex ⦋1⦌ ⦋0⦌ ⟶ vertGrid :=
  pairHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)

/-- The bottom and the cell over the vertical grid meet. -/
theorem verticalEdge_meet :
    (y ≫ (C.obj (m : SegalGamma)).map gridBottom.op) ≫ (C.obj (m : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op =
      y ≫ (C.obj (m : SegalGamma)).map (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op :=
  (Codiagonal.comp_map_map y _ _).trans (congrArg (fun t : pairIndex ⦋0⦌ ⦋0⦌ ⟶ vertGrid ↦
    y ≫ (C.obj (m : SegalGamma)).map t.op) (funext fun i ↦ by
      fin_cases i
      · exact SimplexCategory.isTerminalZero.hom_ext _ _
      · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))))

/-- The edge of a cell over the vertical grid, with a degenerate horizontal side. -/
def verticalEdge : K ⟶ (total C m).obj (op ⦋1⦌) :=
  edgeOfSides m (y ≫ (C.obj (m : SegalGamma)).map gridBottom.op) y (verticalEdge_meet y)

/-- Its vertices are those of the cell. -/
theorem verticalEdge_vertex (j : Fin 2) :
    verticalEdge y ≫ (total C m).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op =
      (y ≫ (C.obj (m : SegalGamma)).map (gridVertex j).op) ≫
        (Codiagonal.ofSquaresDiagram C).app (pointLine (m : SegalGamma)) := by
  have key : ∀ g : pairIndex ⦋0⦌ ⦋0⦌ ⟶ vertGrid, g = squarePointGrid ≫ gridVertex j →
      (y ≫ (C.obj (m : SegalGamma)).map g.op) ≫ pointOfCell C m =
        (y ≫ (C.obj (m : SegalGamma)).map (gridVertex j).op) ≫
          (Codiagonal.ofSquaresDiagram C).app (pointLine (m : SegalGamma)) := by
    rintro g rfl
    refine (congrArg (· ≫ _)
      (Codiagonal.comp_map_map y (gridVertex j) squarePointGrid).symm).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (map_pointOfCell C m))
  fin_cases j
  · refine (Codiagonal.edgeOfSides_start m _ _ (verticalEdge_meet y)).trans
      ((congrArg (· ≫ _) (Codiagonal.comp_map_map y _ _)).trans (key _ (funext fun i ↦ ?_)))
    fin_cases i
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  · refine (Codiagonal.edgeOfSides_end m _ _ (verticalEdge_meet y)).trans
      (key _ (funext fun i ↦ ?_))
    fin_cases i
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- A map which makes the cell degenerate makes the edge degenerate. -/
theorem verticalEdge_degenerate (α : C ⟶ C')
    (e : K ⟶ (C'.obj (m : SegalGamma)).obj (op (zeroIndex 2)))
    (he : y ≫ (α.app (m : SegalGamma)).app (op vertGrid) =
      e ≫ (C'.obj (m : SegalGamma)).map (toZero vertGrid).op) :
    verticalEdge y ≫ (diagramMap α).app (lineIndex m ⦋1⦌) =
      (e ≫ (Codiagonal.ofSquaresDiagram C').app (pointLine (m : SegalGamma))) ≫
        (total C' m).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op := by
  let P := e ≫ (C'.obj (m : SegalGamma)).map squarePointGrid.op
  have hd : ∀ {q : Fin 2 → SimplexCategory} (u : q ⟶ zeroIndex 2) (g : q ⟶ pairIndex ⦋0⦌ ⦋0⦌),
      e ≫ (C'.obj (m : SegalGamma)).map u.op = P ≫ (C'.obj (m : SegalGamma)).map g.op :=
    fun u g ↦ (congrArg (fun t ↦ e ≫ (C'.obj (m : SegalGamma)).map t)
      (congrArg Quiver.Hom.op (hom_zeroIndex_ext u (g ≫ squarePointGrid)))).trans
        (Codiagonal.comp_map_map e squarePointGrid g).symm
  have hv : y ≫ (α.app (m : SegalGamma)).app (op vertGrid) = P ≫ (C'.obj (m : SegalGamma)).map
      (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op :=
    he.trans (hd _ _)
  have hh : (y ≫ (C.obj (m : SegalGamma)).map gridBottom.op) ≫
      (α.app (m : SegalGamma)).app (op (pairIndex ⦋1⦌ ⦋0⦌)) = P ≫ (C'.obj (m : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌)).op :=
    (Category.assoc _ _ _).trans ((congrArg (y ≫ ·)
      ((α.app (m : SegalGamma)).naturality gridBottom.op)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) he).trans ((Codiagonal.comp_map_map e _ _).trans (hd _ _)))))
  refine (Codiagonal.edgeOfSides_diagramMap m _ _ (verticalEdge_meet y) α ?_).trans
    ((Codiagonal.edgeOfSides_degenerate m _ _ _ P hh hv).trans (congrArg (· ≫ _) ?_))
  · rw [hh, hv]
    exact (Codiagonal.comp_map_map P _ _).trans ((congrArg (fun t : pairIndex ⦋0⦌ ⦋0⦌ ⟶
      pairIndex ⦋0⦌ ⦋0⦌ ↦ P ≫ (C'.obj (m : SegalGamma)).map t.op)
        (Codiagonal.hom_pair_zero_ext _ _)).trans (Codiagonal.comp_map_map P _ _).symm)
  · exact (Category.assoc _ _ _).trans (congrArg (e ≫ ·) (map_pointOfCell C' m))

variable (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))

/-- The maps of a family in the second direction are those of one total space. -/
theorem familyObj_map_row {n : SimplexCategory} {k k' : SimplexCategory} (f : k' ⟶ k) :
    ((familyObj T).obj (m : SegalGamma)).map (pairHom (𝟙 n) f).op =
      (total (T.obj (op n)) m).map f.op :=
  (familyObj_obj_map T (m : SegalGamma) (pairHom (𝟙 n) f)).trans ((congrArg (· ≫ _)
    (NatTrans.congr_app ((T ⋙ diagramFunctor).map_id (op n)) (lineIndex m k))).trans
      (Category.id_comp _))

/-- The maps of a family in the first direction are those of the family. -/
theorem familyObj_map_column {n n' : SimplexCategory} {k : SimplexCategory} (f : n' ⟶ n) :
    ((familyObj T).obj (m : SegalGamma)).map (pairHom f (𝟙 k)).op =
      (diagramMap (T.map f.op)).app (lineIndex m k) :=
  (familyObj_obj_map T (m : SegalGamma) (pairHom f (𝟙 k))).trans ((congrArg (_ ≫ ·)
    ((congrArg (diagram (T.obj (op n'))).map
      (show lineMap m (𝟙 k) = 𝟙 (lineIndex m k) from rfl)).trans
      ((diagram (T.obj (op n'))).map_id _))).trans (Category.comp_id _))

end Vertical

section Family

variable (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) (m : ℕ)

/-- A cell without steps of a family, in the first row. -/
def rowCellPoint (n : SimplexCategory) :
    ((T.obj (op n)).obj (m : SegalGamma)).obj (op (zeroIndex 2)) ⟶
      ((familyObj T).obj (m : SegalGamma)).obj (op (pairIndex n ⦋0⦌)) :=
  (Codiagonal.ofSquaresDiagram (T.obj (op n))).app (pointLine (m : SegalGamma))

/-- A map into the first row of a family, at a length. -/
def rowMap {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (η : A ⟶ familyObj T ⋙ (Functor.whiskeringLeft _ _ _).obj Codiagonal.rowPlace.op)
    (n : SimplexCategory) :
    (A.obj (m : SegalGamma)).obj (op (lineFunctor.obj n)) ⟶
      ((familyObj T).obj (m : SegalGamma)).obj (op (pairIndex n ⦋0⦌)) :=
  (η.app (m : SegalGamma)).app (op (lineFunctor.obj n))

/-- A map to the first row through the points, at a length. -/
theorem rowMap_pointUnit {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    {G : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)}
    (φ : A ⟶ G.obj (op (zeroIndex 2))) (p : byLength.obj G ⋙ zeroGrid ⟶ T.flip ⋙ zeroGrid)
    (n : SimplexCategory) :
    rowMap T m (φ ≫ (zeroLengthIso G).hom ≫ Functor.whiskerRight p lineEntry ≫ pointUnit T) n =
      (φ.app (m : SegalGamma)).app (op (lineFunctor.obj n)) ≫
        (p.app (m : SegalGamma)).app (op n) ≫ rowCellPoint T m n := by
  let ι := (Codiagonal.lineIso.app (lineFunctor.obj n)).inv
  let Y := (G.obj (op (zeroIndex 2))).obj (m : SegalGamma)
  let b := (p.app (m : SegalGamma)).app (op n) ≫ rowCellPoint T m n
  have h : ι = 𝟙 (lineFunctor.obj n) :=
    funext fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim _ _; rfl
  refine congrArg (_ ≫ ·) ((congrArg (fun t : lineFunctor.obj n ⟶ lineFunctor.obj n ↦
    Y.map t.op ≫ b) h).trans ?_)
  exact (congrArg (· ≫ b) (Y.map_id _)).trans (Category.id_comp b)

variable {T m} {K : SSet.{0}} (y : K ⟶ ((T.obj (op ⦋1⦌)).obj (m : SegalGamma)).obj (op vertGrid))

/-- The square of a cell of length one over the vertical grid. -/
def familySquare : K ⟶ ((familyObj T).obj (m : SegalGamma)).obj (op (pairIndex ⦋1⦌ ⦋1⦌)) :=
  verticalEdge y

/-- Its rows are the restrictions to the vertices of the grid. -/
theorem familySquare_row (j : Fin 2) :
    familySquare y ≫ ((familyObj T).obj (m : SegalGamma)).map
        (pairHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op =
      (y ≫ ((T.obj (op ⦋1⦌)).obj (m : SegalGamma)).map (gridVertex j).op) ≫
        rowCellPoint T m ⦋1⦌ :=
  (congrArg (_ ≫ ·) (familyObj_map_row T _)).trans (verticalEdge_vertex y j)

/-- Its columns are degenerate where the ends of the cell are. -/
theorem familySquare_column (i : Fin 2)
    (e : K ⟶ ((T.obj (op ⦋0⦌)).obj (m : SegalGamma)).obj (op (zeroIndex 2)))
    (he : y ≫ ((T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (m : SegalGamma)).app
        (op vertGrid) =
      e ≫ ((T.obj (op ⦋0⦌)).obj (m : SegalGamma)).map (toZero vertGrid).op) :
    familySquare y ≫ ((familyObj T).obj (m : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋1⦌)).op =
      (e ≫ rowCellPoint T m ⦋0⦌) ≫ ((familyObj T).obj (m : SegalGamma)).map
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op :=
  (congrArg (_ ≫ ·) (familyObj_map_column T _)).trans ((verticalEdge_degenerate y _ e he).trans
    (congrArg (_ ≫ ·) (familyObj_map_row T _).symm))

end Family

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {K : SSet.{0}} (c : CubeCells (firstTwo.obj Z) m K)

/-- The first row at a length. -/
theorem rowMap_firstRow (n : SimplexCategory) :
    rowMap (levels Z) m (firstRow Z) n =
      ((Codiagonal.underFunctor.map (gridPowerZeroIso Z).hom).app (m : SegalGamma)).app
          (op (lineFunctor.obj n)) ≫
        ((zeroPinned Z).app (m : SegalGamma)).app (op n) ≫ rowCellPoint (levels Z) m n := by
  delta firstRow
  exact rowMap_pointUnit (G := gridUnder Z) (levels Z) m
    (Codiagonal.underFunctor.map (gridPowerZeroIso Z).hom) (zeroPinned Z) n

/-- **The square of a slab**, with a degenerate horizontal side in the total space. -/
def cubeSquare :
    K ⟶ ((familyObj (levels Z)).obj (m : SegalGamma)).obj (op (pairIndex ⦋1⦌ ⦋1⦌)) :=
  familySquare (T := levels Z) (cubeLevel c)

/-- **The rows of the square** are the edges at the ends of the slab in the first row. -/
theorem cubeSquare_row (j : Fin 2) :
    cubeSquare c ≫ ((familyObj (levels Z)).obj (m : SegalGamma)).map
        (pairHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op =
      c.endEdge j ≫ rowMap (levels Z) m (firstRow Z) ⦋1⦌ := by
  delta cubeSquare
  refine (familySquare_row (T := levels Z) (cubeLevel c) j).trans ?_
  refine (congrArg (· ≫ rowCellPoint (levels Z) m ⦋1⦌) (cubeLevel_vertex c j)).trans ?_
  refine Eq.trans ?_ (congrArg (c.endEdge j ≫ ·) (rowMap_firstRow (m := m) ⦋1⦌)).symm
  exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

/-- An end of the slab, with both pins. -/
def cubeEnd (i : Fin 2) :
    K ⟶ (((levels Z).obj (op ⦋0⦌)).obj (m : SegalGamma)).obj (op (zeroIndex 2)) :=
  cubeVertices c i ≫ (pinObjects.app ((basePinned Z).obj (m : SegalGamma))).app (op ⦋0⦌)

/-- The vertex of a length-one cell is degenerate at an end. -/
theorem cubeLevel_end (i : Fin 2) :
    cubeLevel c ≫ (((levels Z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app
        (m : SegalGamma)).app (op vertGrid) =
      cubeEnd c i ≫ (((levels Z).obj (op ⦋0⦌)).obj (m : SegalGamma)).map (toZero vertGrid).op := by
  have := isIso_colCollapse_vertical ⦋1⦌
  delta levels cubeLevel cubeEnd
  dsimp -proj only
  exact objectLift_vertex (basePinned Z) (m : SegalGamma) (cubeLevel_spec c) i

/-- An end of the slab in the first row. -/
theorem cubeEnd_point (i : Fin 2) :
    cubeEnd c i ≫ rowCellPoint (levels Z) m ⦋0⦌ =
      endPoint c i ≫ rowMap (levels Z) m (firstRow Z) ⦋0⦌ := by
  have := isIso_colCollapse_zeroIndex
  have := isIso_strictBase_app Z ((m : SegalGamma), op ⦋0⦌) (zeroIndex 2)
  have e : ((pinBase Z).app (m : SegalGamma)).app (op ⦋0⦌) =
      pinnedUnder Z m ⦋0⦌ (zeroIndex 2) := pinBase_eq_isoSection Z _ (op ⦋0⦌)
  refine Eq.trans ?_ (congrArg (endPoint c i ≫ ·) (rowMap_firstRow (m := m) ⦋0⦌)).symm
  rw [zeroPinned_app_app, e]
  delta cubeEnd cubeVertices
  exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (endPoint c i ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm))))

/-- **The columns of the square** are degenerate at the ends of the edges. -/
theorem cubeSquare_column (i : Fin 2) :
    cubeSquare c ≫ ((familyObj (levels Z)).obj (m : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋1⦌)).op =
      (endPoint c i ≫ rowMap (levels Z) m (firstRow Z) ⦋0⦌) ≫
        ((familyObj (levels Z)).obj (m : SegalGamma)).map
          (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op := by
  delta cubeSquare
  exact (familySquare_column (T := levels Z) (cubeLevel c) i (cubeEnd c i)
    (cubeLevel_end c i)).trans
    (congrArg (· ≫ _) (cubeEnd_point c i))

end FusionFieldTheory.CosliceTwo
