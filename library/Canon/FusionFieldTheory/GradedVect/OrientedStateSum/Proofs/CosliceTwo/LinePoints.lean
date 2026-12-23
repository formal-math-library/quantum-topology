import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.CubeSquare
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Edges
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.StrictSection

/-!
# Simplices of the first row and slabs in the strict line

A simplex of the undercategory of the first two directions is a point of the strict line of the
levels at the grid without steps, and the cell of a slab is a square of it. The total spaces carry
them to the first row and to the square of the slab. Their images in the bases depend on the
projection to the rows alone, and for slabs on the outer face and the column.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.linePoint`: **simplices in the strict line.**
* `FusionFieldTheory.CosliceTwo.cubeLine`: **the square of a slab in the strict line.**
* `FusionFieldTheory.CosliceTwo.linePoint_toBase_congr`, `cubeLine_toBase_congr`: their bases.
-/

open CategoryTheory Simplicial Opposite HigherCat
open FusionFieldTheory.Codiagonal (CubeCells colCollapse pairIndex pairHom total lineFunctor
  lineIndex shiftLevels shiftTail rowLevels diagramMap)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- A grid of the strict line as a vertical grid. -/
def lineGrid : (sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋1⦌ ⟶ vertGrid :=
  Codiagonal.entriesHom (k := (sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋1⦌) (k' := vertGrid)
    (𝟙 _) (𝟙 _)

/-- A vertex of the strict line at a vertex of the vertical grid. -/
theorem lineGrid_vertex (j : Fin 2) :
    (sliceFunctor (1 : Fin 2) (zeroIndex 2)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) ≫ lineGrid =
      toZero pointGridIndex ≫ gridVertex j := by
  refine Codiagonal.entries_ext ?_ ?_
  · exact SimplexCategory.isTerminalZero.hom_ext _ _
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))

/-- The degeneracy of the strict line through the grid without steps. -/
theorem slice_const_toZero :
    (sliceFunctor (1 : Fin 2) (zeroIndex 2)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
        toZero pointGridIndex = lineGrid ≫ toZero vertGrid :=
  hom_zeroIndex_ext _ _

section Family

/-- The strict line of a family into its total spaces, at one level. -/
def lineTotal (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) (m : ℕ)
    (n b : SimplexCategory) :
    ((T.obj (op n)).obj (m : SegalGamma)).obj
        (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj b)) ⟶
      ((familyObj T).obj (m : SegalGamma)).obj (op (pairIndex n b)) :=
  (strictLine (T.obj (op n)) m).app (op b)

variable {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)} {m : ℕ}
  {K : SSet.{0}}

/-- The grid without steps in the strict line is a point of the total space. -/
theorem toZero_strictLine (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    (C.obj (m : SegalGamma)).map (toZero pointGridIndex).op ≫ (strictLine C m).app (op ⦋0⦌) =
      (Codiagonal.ofSquaresDiagram C).app (pointLine (m : SegalGamma)) := by
  have := Codiagonal.isIso_restrict_zero C m
  refine (cancel_mono (Codiagonal.restrict C m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
    (Codiagonal.isBelow_point _ _))).1 ?_
  let X := C.obj (m : SegalGamma)
  have e : Codiagonal.levMap C m (SimplexCategory.isTerminalZero.from ⦋0⦌) (𝟙 ⦋0⦌) = 𝟙 _ := by
    rw [Subsingleton.elim (SimplexCategory.isTerminalZero.from ⦋0⦌) (𝟙 ⦋0⦌), Codiagonal.levMap,
      Codiagonal.pairHom_id, op_id, CategoryTheory.Functor.map_id]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (X.map (verSlice.app ⦋0⦌).op ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg ((Codiagonal.toLevels C m).app _ ≫ ·)
        ((Codiagonal.verticalTotal_restrict _ _ _).trans e)).trans
          (Category.comp_id _)))))).trans ?_)
  refine Eq.trans ?_ (Codiagonal.ofSquares_restrict C m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
    (Codiagonal.isBelow_point _ _)).symm
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (Codiagonal.toLevels C m).app _) ?_)
  refine (X.map_comp (toZero pointGridIndex).op (verSlice.app ⦋0⦌).op).symm.trans
    (congrArg X.map (Quiver.Hom.unop_inj ?_))
  exact hom_zeroIndex_ext _ _

/-- A cell without steps of a family, in the strict line and in the first row. -/
theorem comp_toZero_strictLine (n : SimplexCategory)
    (z : K ⟶ ((T.obj (op n)).obj (m : SegalGamma)).obj (op (zeroIndex 2))) :
    (z ≫ ((T.obj (op n)).obj (m : SegalGamma)).map (toZero pointGridIndex).op) ≫
        lineTotal T m n ⦋0⦌ = z ≫ rowCellPoint T m n := by
  delta rowCellPoint lineTotal
  exact (Category.assoc _ _ _).trans (congrArg (z ≫ ·) (toZero_strictLine _))

/-- Cells without steps in the strict line move with the lengths. -/
theorem comp_toZero_map {n n' : SimplexCategory} (f : n' ⟶ n)
    (z : K ⟶ ((T.obj (op n)).obj (m : SegalGamma)).obj (op (zeroIndex 2))) :
    (z ≫ ((T.obj (op n)).obj (m : SegalGamma)).map (toZero pointGridIndex).op) ≫
        ((T.map f.op).app (m : SegalGamma)).app (op pointGridIndex) =
      (z ≫ ((T.map f.op).app (m : SegalGamma)).app (op (zeroIndex 2))) ≫
        ((T.obj (op n')).obj (m : SegalGamma)).map (toZero pointGridIndex).op :=
  (Category.assoc _ _ _).trans ((congrArg (z ≫ ·)
    (((T.map f.op).app (m : SegalGamma)).naturality (toZero pointGridIndex).op)).trans
      (Category.assoc _ _ _).symm)

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
  {G : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)}
  (φ : A ⟶ G.obj (op (zeroIndex 2))) (p : byLength.obj G ⋙ zeroGrid ⟶ T.flip ⋙ zeroGrid)

/-- A map to the cells without steps, read in the strict line. -/
abbrev inPoint (n : SimplexCategory) : (A.obj (m : SegalGamma)).obj (op (lineFunctor.obj n)) ⟶
    ((T.obj (op n)).obj (m : SegalGamma)).obj (op pointGridIndex) :=
  ((φ.app (m : SegalGamma)).app (op (lineFunctor.obj n)) ≫
      (p.app (m : SegalGamma)).app (op n)) ≫
    ((T.obj (op n)).obj (m : SegalGamma)).map (toZero pointGridIndex).op

/-- Such maps move with the lengths. -/
theorem inPoint_map {n n' : SimplexCategory} (f : n' ⟶ n) :
    inPoint φ p n ≫ ((T.map f.op).app (m : SegalGamma)).app (op pointGridIndex) =
      (A.obj (m : SegalGamma)).map (lineFunctor.map f).op ≫ inPoint (m := m) φ p n' := by
  refine (comp_toZero_map f _).trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ _) ?_
  have h₁ := (φ.app (m : SegalGamma)).naturality (lineFunctor.map f).op
  have h₂ := (p.app (m : SegalGamma)).naturality f.op
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂.symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ _) (Eq.trans ?_ h₁.symm)
  simp [byLength]

/-- The total spaces carry them to the first row. -/
theorem inPoint_strictLine (n : SimplexCategory) :
    inPoint φ p n ≫ lineTotal T m n ⦋0⦌ =
      rowMap T m (φ ≫ (zeroLengthIso G).hom ≫ Functor.whiskerRight p lineEntry ≫ pointUnit T) n :=
  (comp_toZero_strictLine n _).trans ((Category.assoc _ _ _).trans
    (rowMap_pointUnit T m φ p n).symm)

variable (y : K ⟶ ((T.obj (op ⦋1⦌)).obj (m : SegalGamma)).obj (op vertGrid))

/-- A cell over the vertical grid, read in the strict line. -/
abbrev inLine : K ⟶ ((T.obj (op ⦋1⦌)).obj (m : SegalGamma)).obj
    (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋1⦌)) :=
  y ≫ ((T.obj (op ⦋1⦌)).obj (m : SegalGamma)).map lineGrid.op

/-- Its rows are its restrictions to the vertices of the grid. -/
theorem inLine_row (j : Fin 2) :
    inLine y ≫ ((T.obj (op ⦋1⦌)).obj (m : SegalGamma)).map
        ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op =
      (y ≫ ((T.obj (op ⦋1⦌)).obj (m : SegalGamma)).map (gridVertex j).op) ≫
        ((T.obj (op ⦋1⦌)).obj (m : SegalGamma)).map (toZero pointGridIndex).op := by
  let X := (T.obj (op ⦋1⦌)).obj (m : SegalGamma)
  exact (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) ((X.map_comp _ _).symm.trans
    ((congrArg (fun t ↦ X.map (Quiver.Hom.op t)) (lineGrid_vertex j)).trans
      (X.map_comp (gridVertex j).op (toZero pointGridIndex).op)))).trans
        (Category.assoc _ _ _).symm)

/-- Its columns stand still where its ends are. -/
theorem inLine_column (i : Fin 2)
    (e : K ⟶ ((T.obj (op ⦋0⦌)).obj (m : SegalGamma)).obj (op (zeroIndex 2)))
    (he : y ≫ ((T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (m : SegalGamma)).app
        (op vertGrid) = e ≫ ((T.obj (op ⦋0⦌)).obj (m : SegalGamma)).map (toZero vertGrid).op) :
    inLine y ≫ ((T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (m : SegalGamma)).app
        (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋1⦌)) =
      (e ≫ ((T.obj (op ⦋0⦌)).obj (m : SegalGamma)).map (toZero pointGridIndex).op) ≫
        ((T.obj (op ⦋0⦌)).obj (m : SegalGamma)).map
          ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op := by
  let X := (T.obj (op ⦋0⦌)).obj (m : SegalGamma)
  refine (Category.assoc _ _ _).trans ((congrArg (y ≫ ·)
    (((T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (m : SegalGamma)).naturality
      lineGrid.op)).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he).trans ?_)))
  refine (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) ((X.map_comp _ _).symm.trans
    ((congrArg (fun t ↦ X.map (Quiver.Hom.op t)) slice_const_toZero).symm.trans
      (X.map_comp (toZero pointGridIndex).op _)))).trans (Category.assoc _ _ _).symm)

/-- Its images move with maps of families. -/
theorem inLine_natural {T' : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
    (α : T ⟶ T') :
    inLine y ≫ ((α.app (op ⦋1⦌)).app (m : SegalGamma)).app
        (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋1⦌)) =
      inLine (y ≫ ((α.app (op ⦋1⦌)).app (m : SegalGamma)).app (op vertGrid)) :=
  (Category.assoc _ _ _).trans ((congrArg (y ≫ ·)
    (((α.app (op ⦋1⦌)).app (m : SegalGamma)).naturality lineGrid.op)).trans
      (Category.assoc _ _ _).symm)

/-- The total spaces carry it to its square. -/
theorem inLine_strictLine :
    inLine y ≫ lineTotal T m ⦋1⦌ ⦋1⦌ = familySquare y := by
  let C := T.obj (op ⦋1⦌)
  let X := C.obj (m : SegalGamma)
  delta familySquare verticalEdge lineTotal
  refine (Codiagonal.isPullback_edge C m).hom_ext
    (Eq.trans ?_ (Codiagonal.edgeOfSides_horEdge _ _ _ _).symm)
    (Eq.trans ?_ (Codiagonal.edgeOfSides_verEdge _ _ _ _).symm)
  all_goals
    refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (Eq.trans (congrArg (y ≫ ·)
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (Codiagonal.verticalTotal_restrict _ _ _))))))) ?_))
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (y ≫ ·) ?_
    refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      ((Codiagonal.toLevels C m).naturality _).symm)).trans ?_
    change X.map lineGrid.op ≫ X.map (verSlice.app ⦋1⦌).op ≫ X.map (pairHom _ _).op ≫ _ =
      X.map gridBottom.op ≫ _
    refine (congrArg (X.map lineGrid.op ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
    refine (congrArg (_ ≫ ·) (X.map_comp _ _).symm).trans ((X.map_comp _ _).symm.trans
      (congrArg (fun t ↦ X.map t) (Quiver.Hom.unop_inj ?_)))
    exact Codiagonal.entries_ext (SimplexCategory.isTerminalZero.hom_ext _ _)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl)))
  · refine congrArg (y ≫ ·) ?_
    refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      ((Codiagonal.toLevels C m).naturality _).symm)).trans ?_
    change X.map lineGrid.op ≫ X.map (verSlice.app ⦋1⦌).op ≫ X.map (pairHom _ _).op ≫ _ = _
    refine (congrArg (X.map lineGrid.op ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _)))
    refine (congrArg (_ ≫ ·) (X.map_comp _ _).symm).trans ((X.map_comp _ _).symm.trans
      ((congrArg (fun t ↦ X.map t) (Quiver.Hom.unop_inj ?_)).trans (X.map_id _)))
    exact Codiagonal.entries_ext (SimplexCategory.isTerminalZero.hom_ext _ _)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl)))

end Family

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- **A simplex of the undercategory of the first two directions in the strict line.** -/
def linePoint (n : SimplexCategory) :
    (total (Codiagonal.decalage (firstTwo.obj Z)) m).obj (op n) ⟶
      (((levels Z).obj (op n)).obj (m : SegalGamma)).obj (op pointGridIndex) :=
  inPoint (T := levels Z) (Codiagonal.underFunctor.map (gridPowerZeroIso Z).hom) (zeroPinned Z) n

/-- The simplices in the strict line move with the lengths. -/
theorem linePoint_map {n n' : SimplexCategory} (f : n' ⟶ n) :
    linePoint Z m n ≫ (((levels Z).map f.op).app (m : SegalGamma)).app (op pointGridIndex) =
      (total (Codiagonal.decalage (firstTwo.obj Z)) m).map f.op ≫ linePoint Z m n' := by
  delta linePoint
  exact inPoint_map (G := gridUnder Z) (T := levels Z)
    (Codiagonal.underFunctor.map (gridPowerZeroIso Z).hom) (zeroPinned Z) f

set_option maxHeartbeats 400000 in
-- The terms of the levels are large.
/-- **The total spaces carry the simplices in the strict line to the first row.** -/
theorem linePoint_strictLine (n : SimplexCategory) :
    linePoint Z m n ≫ lineTotal (levels Z) m n ⦋0⦌ =
      rowMap (levels Z) m (firstRow Z) n := by
  delta linePoint firstRow
  exact inPoint_strictLine (G := gridUnder Z) (T := levels Z)
    (Codiagonal.underFunctor.map (gridPowerZeroIso Z).hom) (zeroPinned Z) n

/-- The section of the objects keeps the cells. -/
theorem pinObjects_ι (S : SimplicialObject (NUpleSimplicialSpace.{0} 2)) (n : SimplexCategoryᵒᵖ) :
    (pinObjects.app S).app n ≫ (((restrictObjectsι 2).app S).app n).app (op (zeroIndex 2)) =
      𝟙 _ :=
  hoPullback.lift_fst (congrArg (fun t ↦ t.app (S, n)) zeroVertices_spec)

/-- The section of the base has the base as its other projection. -/
theorem pinBase_snd (n : SimplexCategoryᵒᵖ) :
    ((pinBase Z).app (m : SegalGamma)).app n ≫
        hoPullback.snd
          (((byLength ⋙ asCells).map (gridProj Z)).app (((m : SegalGamma), n), op (zeroIndex 2)))
          (((byLength ⋙ asCells).map (strictBase Z)).app
            (((m : SegalGamma), n), op (zeroIndex 2))) =
      (zeroBase Z).app ((m : SegalGamma), n) :=
  hoPullback.lift_snd (congrArg (fun t ↦ t.app ((m : SegalGamma), n)) (zeroBase_spec Z))

/-- The base of the section at the grid without steps. -/
theorem zeroPinned_toBase (n : SimplexCategoryᵒᵖ) :
    ((zeroPinned Z).app (m : SegalGamma)).app n ≫
        (((toBase Z).app n).app (m : SegalGamma)).app (op (zeroIndex 2)) =
      (zeroBase Z).app ((m : SegalGamma), n) := by
  rw [toBase_app_app_app, zeroPinned_app_app]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (pinObjects_ι ((basePinned Z).obj (m : SegalGamma)) n)).trans
      (Category.id_comp _)))).trans (pinBase_snd Z m n))

/-- **The base of a simplex in the strict line depends on its projection to the rows alone.** -/
theorem linePoint_toBase_congr {K : SSet.{0}} {n : SimplexCategory}
    {u u' : K ⟶ (total (Codiagonal.decalage (firstTwo.obj Z)) m).obj (op n)}
    (h : u ≫ (chainProj (firstTwo.obj Z) m).app (op n) =
      u' ≫ (chainProj (firstTwo.obj Z) m).app (op n)) :
    (u ≫ linePoint Z m n) ≫
        (((toBase Z).app (op n)).app (m : SegalGamma)).app (op pointGridIndex) =
      (u' ≫ linePoint Z m n) ≫
        (((toBase Z).app (op n)).app (m : SegalGamma)).app (op pointGridIndex) := by
  have := isIso_strictBase_zeroCells Z
  have : IsIso ((Functor.whiskerLeft zeroCells ((byLength ⋙ asCells).map (strictBase Z))).app
      ((m : SegalGamma), op n)) := NatIso.isIso_app_of_isIso _ _
  let U := Codiagonal.underFunctor.map (gridPowerZeroIso Z).hom
  let B := Codiagonal.baseFunctor.map (gridPowerZeroIso Z).hom
  have hproj : (U.app (m : SegalGamma)).app (op (lineFunctor.obj n)) ≫
      ((byLength ⋙ asCells).map (gridProj Z)).app (((m : SegalGamma), op n), op (zeroIndex 2)) =
        (chainProj (firstTwo.obj Z) m).app (op n) ≫
          (B.app (m : SegalGamma)).app (op (lineFunctor.obj n)) :=
    congrArg (fun t : Codiagonal.underFunctor.obj _ ⟶ Codiagonal.baseFunctor.obj _ ↦
      (t.app (m : SegalGamma)).app (op (lineFunctor.obj n)))
      (Codiagonal.projNat.naturality (gridPowerZeroIso Z).hom)
  have key : linePoint Z m n ≫
      (((toBase Z).app (op n)).app (m : SegalGamma)).app (op pointGridIndex) =
        (chainProj (firstTwo.obj Z) m).app (op n) ≫
          (B.app (m : SegalGamma)).app (op (lineFunctor.obj n)) ≫
            (inv (Functor.whiskerLeft zeroCells ((byLength ⋙ asCells).map (strictBase Z)))).app
              ((m : SegalGamma), op n) ≫
              (((baseLevels Z).obj (op n)).obj (m : SegalGamma)).map
                (toZero pointGridIndex).op := by
    delta linePoint
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((((toBase Z).app (op n)).app (m : SegalGamma)).naturality
        (toZero pointGridIndex).op)).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (zeroPinned_toBase Z m (op n))))))).trans ?_)
    refine Eq.trans ?_ ((congrArg (· ≫ _) hproj).trans (Category.assoc _ _ _))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg ((U.app _).app _ ≫ ·) ?_
    delta zeroBase
    exact Category.assoc _ _ _
  rw [Category.assoc, Category.assoc, key]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))

section Cubes

variable {Z m} {K : SSet.{0}} (c c' : CubeCells (firstTwo.obj Z) m K)

/-- **The square of a slab in the strict line.** -/
def cubeLine :
    K ⟶ (((levels Z).obj (op ⦋1⦌)).obj (m : SegalGamma)).obj
      (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋1⦌)) :=
  inLine (T := levels Z) (cubeLevel c)

set_option maxHeartbeats 1000000 in
-- The terms of the levels are large.
/-- Its rows are the edges at the two ends of the slab. -/
theorem cubeLine_row (j : Fin 2) :
    cubeLine c ≫ (((levels Z).obj (op ⦋1⦌)).obj (m : SegalGamma)).map
        ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op =
      c.endEdge j ≫ linePoint Z m ⦋1⦌ := by
  delta cubeLine
  refine Eq.trans (inLine_row (T := levels Z) (m := m) (K := K) (cubeLevel c) j) ?_
  refine (congrArg (· ≫ _) (cubeLevel_vertex c j)).trans ?_
  delta linePoint
  exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

/-- An end of the slab as a section of the first row. -/
theorem cubeEnd_eq (i : Fin 2) :
    cubeEnd c i = endPoint c i ≫
      ((Codiagonal.underFunctor.map (gridPowerZeroIso Z).hom).app (m : SegalGamma)).app
          (op (lineFunctor.obj ⦋0⦌)) ≫
        ((zeroPinned Z).app (m : SegalGamma)).app (op ⦋0⦌) := by
  have := isIso_colCollapse_zeroIndex
  have := isIso_strictBase_app Z ((m : SegalGamma), op ⦋0⦌) (zeroIndex 2)
  rw [zeroPinned_app_app, show ((pinBase Z).app (m : SegalGamma)).app (op ⦋0⦌) =
    pinnedUnder Z m ⦋0⦌ (zeroIndex 2) from pinBase_eq_isoSection Z _ (op ⦋0⦌)]
  delta cubeEnd cubeVertices
  exact (Category.assoc _ _ _).trans (congrArg (endPoint c i ≫ ·) (Category.assoc _ _ _))

/-- Its columns stand still at the ends of these edges. -/
theorem cubeLine_column (i : Fin 2) :
    cubeLine c ≫ (((levels Z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app
        (m : SegalGamma)).app (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋1⦌)) =
      (endPoint c i ≫ linePoint Z m ⦋0⦌) ≫
        (((levels Z).obj (op ⦋0⦌)).obj (m : SegalGamma)).map
          ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op := by
  delta cubeLine
  refine (inLine_column (T := levels Z) (cubeLevel c) i (cubeEnd c i) (cubeLevel_end c i)).trans ?_
  refine congrArg (· ≫ _) ?_
  rw [cubeEnd_eq]
  delta linePoint
  exact (Category.assoc _ _ _).trans (congrArg (endPoint c i ≫ ·) (Category.assoc _ _ _))

/-- **The total spaces carry the square in the strict line to the square of the slab.** -/
theorem cubeLine_strictLine :
    cubeLine c ≫ lineTotal (levels Z) m ⦋1⦌ ⦋1⦌ = cubeSquare c := by
  delta cubeLine cubeSquare
  exact inLine_strictLine (T := levels Z) (cubeLevel c)

/-- The edges over the grid of slabs with one outer face and one column have one projection. -/
theorem gridEdge_proj_congr
    (hcube : c.cube ≫ ((firstTwo.obj Z).obj (m : SegalGamma)).map
        (shiftTail.app (pairIndex ⦋1⦌ ⦋1⦌)).op =
      c'.cube ≫ ((firstTwo.obj Z).obj (m : SegalGamma)).map
        (shiftTail.app (pairIndex ⦋1⦌ ⦋1⦌)).op)
    (hcolumn : c.column = c'.column) :
    gridEdge c ≫ (chainProj ((gridPower Z).obj (op vertGrid)) m).app (op ⦋1⦌) =
      gridEdge c' ≫ (chainProj ((gridPower Z).obj (op vertGrid)) m).app (op ⦋1⦌) := by
  refine Codiagonal.edgeOfSides_diagramMap_congr (Codiagonal.decalageProj _)
    (Codiagonal.decalageProj _) (grid_meet c) (grid_meet c') ?_ ?_
  · delta gridHor
    rw [Codiagonal.decalageCell_decalageProj, Codiagonal.decalageCell_decalageProj]
    refine gridCell_ext Z m fun l u w ↦ ?_
    let v : l ⟶ (appendZeroFunctor 2 1).obj (pairIndex ⦋1⦌ ⦋1⦌) := triple (u 0) (w 1) (u 2)
    have e : ∀ d : CubeCells (firstTwo.obj Z) m K, gridHorRow d ≫ gridCellValue Z m u w =
        (d.cube ≫ ((firstTwo.obj Z).obj (m : SegalGamma)).map
          (shiftTail.app (pairIndex ⦋1⦌ ⦋1⦌)).op) ≫ Z.map (placeMap m v) := fun d ↦ by
      refine (Category.assoc _ _ _).trans ((congrArg (d.cube ≫ ·)
        (gridPull_gridCellValue Z m _ u w)).trans ?_)
      refine Eq.trans ?_ (comp_map_placeMap d.cube _ v).symm
      exact congrArg (fun t ↦ d.cube ≫ Z.map (placeMap m t))
        (triple_ext rfl (Category.comp_id _).symm (SimplexCategory.isTerminalZero.hom_ext _ _))
    rw [e, e, hcube]
  · delta gridVer
    rw [Codiagonal.decalageCell_decalageProj, Codiagonal.decalageCell_decalageProj]
    exact congrArg (· ≫ _) hcolumn

/-- **Squares of slabs with one outer face and one column have one base.** -/
theorem cubeLine_toBase_congr
    (hcube : c.cube ≫ ((firstTwo.obj Z).obj (m : SegalGamma)).map
        (shiftTail.app (pairIndex ⦋1⦌ ⦋1⦌)).op =
      c'.cube ≫ ((firstTwo.obj Z).obj (m : SegalGamma)).map
        (shiftTail.app (pairIndex ⦋1⦌ ⦋1⦌)).op)
    (hcolumn : c.column = c'.column) :
    cubeLine c ≫ (((toBase Z).app (op ⦋1⦌)).app (m : SegalGamma)).app
        (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋1⦌)) =
      cubeLine c' ≫ (((toBase Z).app (op ⦋1⦌)).app (m : SegalGamma)).app
        (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋1⦌)) := by
  have := isIso_colCollapse_vertical ⦋1⦌
  have := isIso_strictBase_app Z ((m : SegalGamma), op ⦋1⦌) vertGrid
  have e : ∀ d : CubeCells (firstTwo.obj Z) m K, cubeLevel d ≫
      (((toBase Z).app (op ⦋1⦌)).app (m : SegalGamma)).app (op vertGrid) =
        (gridEdge d ≫ (chainProj ((gridPower Z).obj (op vertGrid)) m).app (op ⦋1⦌)) ≫
          @inv _ _ _ _ _ (isIso_strictBase_app Z ((m : SegalGamma), op ⦋1⦌) vertGrid) := fun d ↦ by
    rw [toBase_app_app_app]
    delta cubeLevel objectLift
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (hoPullback.lift_fst (objectLift_spec _ _ _ (cubeLevel_spec d)))).trans ?_)
    delta pinnedUnder isoSection
    exact (Category.assoc _ _ _).trans ((congrArg (gridEdge d ≫ ·) (hoPullback.lift_snd _)).trans
      (Category.assoc _ _ _).symm)
  delta cubeLine
  refine (inLine_natural (T := levels Z) (cubeLevel c) (toBase Z)).trans
    ((congrArg (inLine (T := baseLevels Z)) ?_).trans
      (inLine_natural (T := levels Z) (cubeLevel c') (toBase Z)).symm)
  exact (e c).trans ((congrArg (· ≫ _) (gridEdge_proj_congr c c' hcube hcolumn)).trans (e c').symm)

end Cubes

end FusionFieldTheory.CosliceTwo
