/-
Units at squares of the strict line of a family.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.UnitLevels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LinePoints

/-!
# Units at squares of the strict line

Squares and triangles of the strict line of a family depending on parameters, with one image in a
base, give units in the total spaces at each parameter, by the criterion for composite boxes.

## Main results

* `FusionFieldTheory.Colour.linePointAt_levelMap`, `lineCellAt_row`, `lineCellAt_column`:
  cells at a parameter.
* `FusionFieldTheory.Colour.isUnitSquare_lineTotal`: **the square carries a unit in the total
  spaces.**
-/

open CategoryTheory Simplicial Opposite Bicategory HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.CosliceTwo (lineCells lineMap familyObj lineTotal strictTotal)
open SimplexCategory (σ δ const)

noncomputable section

namespace FusionFieldTheory.Colour

variable {T T' : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)} {r : ℕ}
  {K : SSet.{0}} {n n' b : ℕ}

/-- A family of cells of a line at a parameter. -/
abbrev lineCellAt (y : K ⟶ ((T.obj (op ⦋n⦌)).obj (r : SegalGamma)).obj
      (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋b⦌))) (t : K _⦋0⦌) :
    (((lineCells T (r : SegalGamma) 1) _⦋n⦌) _⦋b⦌) _⦋0⦌ :=
  y.app (op ⦋0⦌) t

/-- A family of points of a line at a parameter. -/
abbrev linePointAt (y : K ⟶ ((T.obj (op ⦋n⦌)).obj (r : SegalGamma)).obj
      (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋0⦌))) (t : K _⦋0⦌) :
    levelPoint (lineCells T (r : SegalGamma) 1) n :=
  lineCellAt y t

/-- A family of cells of the total spaces at a parameter. -/
abbrev totalCellAt (y : K ⟶ ((familyObj T).obj (r : SegalGamma)).obj
      (op (Codiagonal.pairIndex ⦋n⦌ ⦋b⦌))) (t : K _⦋0⦌) :
    ((((familyObj T).obj (r : SegalGamma)).cells 1 _⦋n⦌) _⦋b⦌) _⦋0⦌ :=
  y.app (op ⦋0⦌) t

/-- A family of points of the total spaces at a parameter. -/
abbrev totalPointAt (y : K ⟶ ((familyObj T).obj (r : SegalGamma)).obj
      (op (Codiagonal.pairIndex ⦋n⦌ ⦋0⦌))) (t : K _⦋0⦌) :
    levelPoint (((familyObj T).obj (r : SegalGamma)).cells 1) n :=
  totalCellAt y t

/-- Points of lines move with the operators of the chains. -/
theorem linePointAt_levelMap (f : (⦋n'⦌ : SimplexCategory) ⟶ ⦋n⦌)
    {y : K ⟶ ((T.obj (op ⦋n⦌)).obj (r : SegalGamma)).obj
      (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋0⦌))}
    {y' : K ⟶ ((T.obj (op ⦋n'⦌)).obj (r : SegalGamma)).obj
      (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋0⦌))}
    (h : y ≫ ((T.map f.op).app (r : SegalGamma)).app
        (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋0⦌)) = y') (t : K _⦋0⦌) :
    levelMap f (linePointAt y t) = linePointAt y' t := by
  subst h
  rfl

/-- Rows of squares of lines. -/
theorem lineCellAt_row (j : Fin 2) {y : K ⟶ ((T.obj (op ⦋n⦌)).obj (r : SegalGamma)).obj
      (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋1⦌))}
    {y' : K ⟶ ((T.obj (op ⦋n⦌)).obj (r : SegalGamma)).obj
      (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋0⦌))}
    (h : y ≫ ((T.obj (op ⦋n⦌)).obj (r : SegalGamma)).map
        ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map (const ⦋0⦌ ⦋1⦌ j)).op = y') (t : K _⦋0⦌) :
    rowAt (const ⦋0⦌ ⦋1⦌ j) (lineCellAt y t) = linePointAt y' t := by
  subst h
  rfl

/-- Columns of squares of lines which stand still. -/
theorem lineCellAt_column (i : Fin 2) {y : K ⟶ ((T.obj (op ⦋1⦌)).obj (r : SegalGamma)).obj
      (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋1⦌))}
    {x : K ⟶ ((T.obj (op ⦋0⦌)).obj (r : SegalGamma)).obj
      (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋0⦌))}
    (h : y ≫ ((T.map (const ⦋0⦌ ⦋1⦌ i).op).app (r : SegalGamma)).app
        (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋1⦌)) =
      x ≫ ((T.obj (op ⦋0⦌)).obj (r : SegalGamma)).map
        ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map (const ⦋1⦌ ⦋0⦌ 0)).op) (t : K _⦋0⦌) :
    columnAt i (lineCellAt y t) = Extension.degenerateColumn 1 (linePointAt x t) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) t).trans ?_
  rfl

/-- Cells of lines with one image in another family. -/
theorem imageAt_lineMap_congr (α : T ⟶ T') {Y₁ : SimplicialObject (SimplicialObject SSet.{0})}
    (β : lineCells T' (r : SegalGamma) 1 ⟶ Y₁)
    {y y' : K ⟶ ((T.obj (op ⦋n⦌)).obj (r : SegalGamma)).obj
      (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋b⦌))}
    (h : y ≫ ((α.app (op ⦋n⦌)).app (r : SegalGamma)).app
          (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋b⦌)) =
      y' ≫ ((α.app (op ⦋n⦌)).app (r : SegalGamma)).app
          (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋b⦌))) (t : K _⦋0⦌) :
    imageAt (lineMap α (r : SegalGamma) 1 ≫ β) (lineCellAt y t) =
      imageAt (lineMap α (r : SegalGamma) 1 ≫ β) (lineCellAt y' t) :=
  congrArg (fun z => ((β.app (op ⦋n⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) z)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) t)

/-- An edge of a line at a parameter, as a point of the family. -/
theorem lineEdge_linePointAt (y : K ⟶ ((T.obj (op ⦋1⦌)).obj (r : SegalGamma)).obj
      (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋0⦌))) (t : K _⦋0⦌) :
    CosliceTwo.lineEdge T (r : SegalGamma) 1 (linePointAt y t) = y.app (op ⦋0⦌) t :=
  rfl

/-- An edge of a point of a line. -/
theorem edgeOf_linePointAt {p q : Fin (n + 1)} (f : (⦋1⦌ : SimplexCategory) ⟶ ⦋n⦌)
    (hf : SimplexCategory.mkOfLe p (p ⊔ q) le_sup_left = f)
    {y : K ⟶ ((T.obj (op ⦋n⦌)).obj (r : SegalGamma)).obj
      (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋0⦌))}
    {y' : K ⟶ ((T.obj (op ⦋1⦌)).obj (r : SegalGamma)).obj
      (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋0⦌))}
    (h : y ≫ ((T.map f.op).app (r : SegalGamma)).app
        (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋0⦌)) = y') (t : K _⦋0⦌) :
    edgeOf _ (linePointAt y t) p q = linePointAt y' t := by
  subst hf
  exact linePointAt_levelMap _ h t

variable (α : T ⟶ T') {Y₁ : SimplicialObject (SimplicialObject SSet.{0})}
  (β : lineCells T' ((1 : ℕ) : SegalGamma) 1 ⟶ Y₁)
  (hr : ∀ a, IsSegalSpace ((lineCells T ((1 : ℕ) : SegalGamma) 1).obj a))
  (hc : ∀ b, IsSegalSpace (lineCells T ((1 : ℕ) : SegalGamma) 1 ⋙ (evaluation _ _).obj b))
  (hr₁ : ∀ a, IsSegalSpace (Y₁.obj a)) (hc₁ : ∀ b, IsSegalSpace (Y₁ ⋙ (evaluation _ _).obj b))
  (hr₂ : ∀ a, IsSegalSpace ((((familyObj T).obj ((1 : ℕ) : SegalGamma)).cells 1).obj a))
  (hc₂ : ∀ b, IsSegalSpace (((familyObj T).obj ((1 : ℕ) : SegalGamma)).cells 1 ⋙
    (evaluation _ _).obj b))
  (h₁ : IsHomotopyPullback ((lineCells T ((1 : ℕ) : SegalGamma) 1 _⦋1⦌).δ (n := 0) 0)
    (((lineMap α _ 1 ≫ β).app (op ⦋1⦌)).app (op ⦋1⦌))
    (((lineMap α _ 1 ≫ β).app (op ⦋1⦌)).app (op ⦋0⦌)) ((Y₁ _⦋1⦌).δ (n := 0) 0))
  (h₀ : IsHomotopyPullback ((lineCells T ((1 : ℕ) : SegalGamma) 1 _⦋0⦌).δ (n := 0) 0)
    (((lineMap α _ 1 ≫ β).app (op ⦋0⦌)).app (op ⦋1⦌))
    (((lineMap α _ 1 ≫ β).app (op ⦋0⦌)).app (op ⦋0⦌)) ((Y₁ _⦋0⦌).δ (n := 0) 0))
  (hY₁ : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
    ((Y₁ _⦋0⦌).map (const ⦋0⦌ ⦋1⦌ j).op))
  (hY₁c : ∀ a, IsCompleteSegalSpace (Y₁.obj a))

include h₁ h₀ hY₁ hY₁c in
/-- **The square carries a unit in the total spaces.** The triangle `w` composes the first short
edge of `z` with the first of `v`, whose long edge is the second of `z`. Over the base `w` is `z`,
`v` is degenerate and the squares `k`, `k'` onto the long edges of `z` and `w` are one unit
square. If the source of `k'` is left adjoint in the total spaces to the second short edge of `v`,
then `k` carries a unit there. -/
theorem isUnitSquare_lineTotal {k k' : K ⟶ ((T.obj (op ⦋1⦌)).obj ((1 : ℕ) : SegalGamma)).obj
      (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋1⦌))}
    {z w v : K ⟶ ((T.obj (op ⦋2⦌)).obj ((1 : ℕ) : SegalGamma)).obj
      (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋0⦌))}
    {x₀ y : K ⟶ ((T.obj (op ⦋0⦌)).obj ((1 : ℕ) : SegalGamma)).obj
      (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋0⦌))}
    {e₀ : K ⟶ ((T.obj (op ⦋1⦌)).obj ((1 : ℕ) : SegalGamma)).obj
      (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋0⦌))}
    (hk : ∀ i : Fin 2, k ≫ ((T.map (const ⦋0⦌ ⦋1⦌ i).op).app ((1 : ℕ) : SegalGamma)).app
        (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋1⦌)) =
      x₀ ≫ ((T.obj (op ⦋0⦌)).obj ((1 : ℕ) : SegalGamma)).map
        ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map (const ⦋1⦌ ⦋0⦌ 0)).op)
    (hk' : ∀ i : Fin 2, k' ≫ ((T.map (const ⦋0⦌ ⦋1⦌ i).op).app ((1 : ℕ) : SegalGamma)).app
        (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋1⦌)) =
      ![x₀, y] i ≫ ((T.obj (op ⦋0⦌)).obj ((1 : ℕ) : SegalGamma)).map
        ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map (const ⦋1⦌ ⦋0⦌ 0)).op)
    (hk₀ : k ≫ ((T.obj (op ⦋1⦌)).obj ((1 : ℕ) : SegalGamma)).map
        ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map (const ⦋0⦌ ⦋1⦌ 0)).op =
      x₀ ≫ ((T.map (σ (0 : Fin 1)).op).app ((1 : ℕ) : SegalGamma)).app _)
    (hk₁ : k ≫ ((T.obj (op ⦋1⦌)).obj ((1 : ℕ) : SegalGamma)).map
        ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map (const ⦋0⦌ ⦋1⦌ 1)).op =
      z ≫ ((T.map (δ (1 : Fin 3)).op).app ((1 : ℕ) : SegalGamma)).app _)
    (hk'₀ : k' ≫ ((T.obj (op ⦋1⦌)).obj ((1 : ℕ) : SegalGamma)).map
        ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map (const ⦋0⦌ ⦋1⦌ 0)).op = e₀)
    (hk'₁ : k' ≫ ((T.obj (op ⦋1⦌)).obj ((1 : ℕ) : SegalGamma)).map
        ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map (const ⦋0⦌ ⦋1⦌ 1)).op =
      w ≫ ((T.map (δ (1 : Fin 3)).op).app ((1 : ℕ) : SegalGamma)).app _)
    (hz₀ : z ≫ ((T.map (const ⦋0⦌ ⦋2⦌ 0).op).app ((1 : ℕ) : SegalGamma)).app _ = x₀)
    (hz₂ : z ≫ ((T.map (const ⦋0⦌ ⦋2⦌ 2).op).app ((1 : ℕ) : SegalGamma)).app _ = x₀)
    (hy : v ≫ ((T.map (const ⦋0⦌ ⦋2⦌ 1).op).app ((1 : ℕ) : SegalGamma)).app _ = y)
    (hw₂ : w ≫ ((T.map (δ (2 : Fin 3)).op).app ((1 : ℕ) : SegalGamma)).app _ =
      z ≫ ((T.map (δ (2 : Fin 3)).op).app ((1 : ℕ) : SegalGamma)).app _)
    (hw₀ : w ≫ ((T.map (δ (0 : Fin 3)).op).app ((1 : ℕ) : SegalGamma)).app _ =
      v ≫ ((T.map (δ (2 : Fin 3)).op).app ((1 : ℕ) : SegalGamma)).app _)
    (hv : v ≫ ((T.map (δ (1 : Fin 3)).op).app ((1 : ℕ) : SegalGamma)).app _ =
      z ≫ ((T.map (δ (0 : Fin 3)).op).app ((1 : ℕ) : SegalGamma)).app _)
    (bw : w ≫ ((α.app (op ⦋2⦌)).app ((1 : ℕ) : SegalGamma)).app _ =
      z ≫ ((α.app (op ⦋2⦌)).app ((1 : ℕ) : SegalGamma)).app _)
    (bv : v ≫ ((α.app (op ⦋2⦌)).app ((1 : ℕ) : SegalGamma)).app _ =
      (z ≫ ((T.map (δ (0 : Fin 3)).op).app ((1 : ℕ) : SegalGamma)).app _ ≫
        ((T.map (σ (1 : Fin 2)).op).app ((1 : ℕ) : SegalGamma)).app _) ≫
          ((α.app (op ⦋2⦌)).app ((1 : ℕ) : SegalGamma)).app _)
    (bk : k' ≫ ((α.app (op ⦋1⦌)).app ((1 : ℕ) : SegalGamma)).app _ =
      k ≫ ((α.app (op ⦋1⦌)).app ((1 : ℕ) : SegalGamma)).app _) (t : K _⦋0⦌)
    (hleft : ∀ {a b : MarkedBicat (isMarked_pinned hr hc)} (c : a ⟶ b),
      mapPoint (pinnedι (lineCells T ((1 : ℕ) : SegalGamma) 1)) c.edge =
        edgeOf _ (linePointAt v t) 0 1 → ∃ l, Nonempty (l ⊣ c))
    (hunit : IsUnitSquare hr₁ hc₁ (imageAt (lineMap α _ 1 ≫ β) (lineCellAt k t))
      (mapPoint (lineMap α _ 1 ≫ β) (linePointAt z t)))
    (hadj : IsAdjointable Y₁
      (edgeOf Y₁ (mapPoint (lineMap α _ 1 ≫ β) (linePointAt z t)) 0 1))
    (hA₀ : ∀ (a₀ a : levelPoint (lineCells T ((1 : ℕ) : SegalGamma) 1) 1)
      (j₀ : startOf a = endOf a₀) (j₁ : endOf a = startOf a₀), a₀ = linePointAt e₀ t →
      a = edgeOf _ (linePointAt v t) 1 2 →
      let F := pinnedMarkMap (strictTotal T 1) hr hc hr₂ hc₂
      Nonempty (F.pseudofunctor.map (valueArr hr hc a₀ rfl rfl) ⊣
        F.pseudofunctor.map (valueArr hr hc a j₀ j₁)))
    {k₂ : K ⟶ ((familyObj T).obj ((1 : ℕ) : SegalGamma)).obj (op (Codiagonal.pairIndex ⦋1⦌ ⦋1⦌))}
    {z₂ : K ⟶ ((familyObj T).obj ((1 : ℕ) : SegalGamma)).obj (op (Codiagonal.pairIndex ⦋2⦌ ⦋0⦌))}
    (ek : k ≫ lineTotal T 1 ⦋1⦌ ⦋1⦌ = k₂) (ez : z ≫ lineTotal T 1 ⦋2⦌ ⦋0⦌ = z₂) :
    IsUnitSquare hr₂ hc₂ (totalCellAt k₂ t) (totalPointAt z₂ t) := by
  subst ek ez
  -- the edges and their ends
  have ez₀₁ : edgeOf _ (linePointAt z t) 0 1 = levelMap (δ (2 : Fin 3)) (linePointAt z t) :=
    congrArg (levelMap · (linePointAt z t)) (by decide)
  have ez₁₂ : edgeOf _ (linePointAt z t) 1 2 = levelMap (δ (0 : Fin 3)) (linePointAt z t) :=
    congrArg (levelMap · (linePointAt z t)) (by decide)
  have ev₀₁ : edgeOf _ (linePointAt v t) 0 1 = levelMap (δ (2 : Fin 3)) (linePointAt v t) :=
    congrArg (levelMap · (linePointAt v t)) (by decide)
  have hv₁ : levelMap (const ⦋0⦌ ⦋2⦌ 1) (linePointAt v t) = linePointAt y t :=
    linePointAt_levelMap _ hy t
  have hzs : startOf (edgeOf _ (linePointAt z t) 0 1) = linePointAt x₀ t :=
    (IsPinned.levelMap_edge_vertex _ (by decide : (0 : Fin 3) ≤ 1)).1.trans
      (linePointAt_levelMap _ hz₀ t)
  have hze : endOf (edgeOf _ (linePointAt z t) 1 2) = linePointAt x₀ t :=
    (IsPinned.levelMap_edge_vertex _ (by decide : (1 : Fin 3) ≤ 2)).2.trans
      (linePointAt_levelMap _ hz₂ t)
  have hve : endOf (edgeOf _ (linePointAt v t) 0 1) = linePointAt y t :=
    (IsPinned.levelMap_edge_vertex _ (by decide : (0 : Fin 3) ≤ 1)).2.trans hv₁
  have hvs : startOf (edgeOf _ (linePointAt v t) 1 2) = linePointAt y t :=
    (IsPinned.levelMap_edge_vertex _ (by decide : (1 : Fin 3) ≤ 2)).1.trans hv₁
  have eδ : ∀ (x : K ⟶ ((T.obj (op ⦋2⦌)).obj ((1 : ℕ) : SegalGamma)).obj
      (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋0⦌))) (i : Fin 3) (p q : Fin 3),
      SimplexCategory.mkOfLe p (p ⊔ q) le_sup_left = δ i →
      linePointAt (x ≫ ((T.map (δ i).op).app ((1 : ℕ) : SegalGamma)).app _) t =
        edgeOf _ (linePointAt x t) p q := fun x i p q h ↦
    (edgeOf_linePointAt (δ i) h rfl t).symm
  refine isUnitSquare_of_composite (lineMap α _ 1 ≫ β) (strictTotal T 1) hr hc hr₁ hc₁ hr₂ hc₂
    h₁ h₀ hY₁ hY₁c (T := linePointAt w t) (N := linePointAt v t) (k' := lineCellAt k' t)
    hzs rfl ?_ hze hve hvs ?_ ?_ ?_
    (fun i ↦ lineCellAt_column i (hk i) t)
    (fun i ↦ (lineCellAt_column i (hk' i) t).trans (by fin_cases i <;> rfl))
    ((lineCellAt_row 0 hk₀ t).trans (linePointAt_levelMap _ rfl t).symm)
    ((lineCellAt_row 1 hk₁ t).trans (eδ z 1 0 2 (by decide)))
    ((lineCellAt_row 1 hk'₁ t).trans (eδ w 1 0 2 (by decide)))
    (imageAt_lineMap_congr α β bw t) ?_ (imageAt_lineMap_congr α β bk t) hleft hunit hadj ?_
  · exact (IsPinned.levelMap_edge_vertex _ (by decide : (1 : Fin 3) ≤ 2)).1.trans
      (IsPinned.levelMap_edge_vertex _ (by decide : (0 : Fin 3) ≤ 1)).2.symm
  · exact (eδ w 2 0 1 (by decide)).symm.trans ((congrArg (linePointAt · t) hw₂).trans
      (eδ z 2 0 1 (by decide)))
  · exact (eδ w 0 1 2 (by decide)).symm.trans ((congrArg (linePointAt · t) hw₀).trans
      (eδ v 2 0 1 (by decide)))
  · exact (eδ v 1 0 2 (by decide)).symm.trans ((congrArg (linePointAt · t) hv).trans
      (eδ z 0 1 2 (by decide)))
  · refine (imageAt_lineMap_congr α β bv t).trans ?_
    refine Eq.trans (congrArg (imageAt (lineMap α _ 1 ≫ β)) ?_)
      (levelMap_mapPoint (lineMap α _ 1 ≫ β) (σ (1 : Fin 2)) _).symm
    exact (linePointAt_levelMap _ (Category.assoc _ _ _) t).symm.trans
      (congrArg (levelMap (σ (1 : Fin 2))) (eδ z 0 1 2 (by decide)))
  · intro v₀ v' hv₀ hv'
    have hr₀ : rowAt (const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) (lineCellAt k' t) = linePointAt e₀ t :=
      lineCellAt_row 0 hk'₀ t
    rw [hr₀] at hv₀
    have hs : startOf (linePointAt e₀ t) = linePointAt x₀ t := by
      have h := (columnAt_rowAt (const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) (0 : Fin 2) (lineCellAt k' t)).trans
        ((congrArg (rowAt _) (lineCellAt_column 0 (hk' 0) t)).trans
          ((Extension.rowAt_degenerateColumn _ _).trans (Extension.degenerateColumn_zero _)))
      rw [hr₀] at h
      exact (congrArg (levelMap · (linePointAt e₀ t)) (by decide)).trans h
    have he : endOf (linePointAt e₀ t) = linePointAt y t := by
      have h := (columnAt_rowAt (const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) (1 : Fin 2) (lineCellAt k' t)).trans
        ((congrArg (rowAt _) (lineCellAt_column 1 (hk' 1) t)).trans
          ((Extension.rowAt_degenerateColumn _ _).trans (Extension.degenerateColumn_zero _)))
      rw [hr₀] at h
      exact (congrArg (levelMap · (linePointAt e₀ t)) (by decide)).trans h
    have hj : endOf (edgeOf _ (linePointAt v t) 1 2) = linePointAt x₀ t :=
      (IsPinned.levelMap_edge_vertex _ (by decide : (1 : Fin 3) ≤ 2)).2.trans
        ((IsPinned.levelMap_edge_vertex _ (by decide : (0 : Fin 3) ≤ 2)).2.symm.trans
          ((congrArg endOf ((eδ v 1 0 2 (by decide)).symm.trans ((congrArg (linePointAt · t)
            hv).trans (eδ z 0 1 2 (by decide))))).trans hze))
    have hA := hA₀ (linePointAt e₀ t) (edgeOf _ (linePointAt v t) 1 2)
    clear hA₀
    revert v₀ v' hvs hj
    generalize linePointAt x₀ t = p at hs
    generalize linePointAt y t = q at he
    subst hs he
    intro hvs v₀ v' hv₀ hv' hj
    obtain rfl : v₀ = valueArr hr hc (linePointAt e₀ t) rfl rfl := MarkedArr.ext' (hv₀.trans rfl)
    obtain rfl : v' = valueArr hr hc (edgeOf _ (linePointAt v t) 1 2) hvs hj :=
      MarkedArr.ext' (hv'.trans rfl)
    exact hA hvs hj rfl rfl

end FusionFieldTheory.Colour
