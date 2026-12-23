import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.CartesianReduction
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.EdgesPullback
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.GridLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.GridSquare

/-!
# Squares with a degenerate side in the powers by grids

The cells of the powers by grids, varying in the second entry of the cell and of the grid, are
restrictions of maps out of products of shapes. So a square of them whose side at the end of the
cell is degenerate is the composable pair of its side at the start of the cell and its side at
the end of the grid.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.squareCellsIso`: the cells as spaces of maps out of grids.
* `FusionFieldTheory.CosliceTwo.hasEdgesPullback_gridPower`: squares with a degenerate side in
  the powers by grids are composable pairs.
* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_gridPower_point`: at a point the powers by grids
  are constant along the grid.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open Canon (mapSpace)
open FusionFieldTheory.Codiagonal (pairIndex pairHom)
open Canon.GammaSpace (shape shapeMap homSpaces freeLevel)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- Maps of pairs factor by factor. -/
def mapBoth {x y x' y' : SimplexCategory} (g : x ⟶ x') (h : y ⟶ y') :
    mapPairs x y ⟶ mapPairs x' y' where
  app _ := ↾fun s ↦ (s.1 ≫ g, s.2 ≫ h)
  naturality {_ _} f := by
    ext s
    exact Prod.ext (Category.assoc f.unop s.1 g) (Category.assoc f.unop s.2 h)

/-- A map of triples of indices by its components. -/
def triple {l k : Fin 3 → SimplexCategory} (f₀ : l 0 ⟶ k 0) (f₁ : l 1 ⟶ k 1) (f₂ : l 2 ⟶ k 2) :
    l ⟶ k :=
  Fin.cases (motive := fun i ↦ l i ⟶ k i) f₀
    (Fin.cases (motive := fun i ↦ l i.succ ⟶ k i.succ) f₁
      (Fin.cases (motive := fun i ↦ l i.succ.succ ⟶ k i.succ.succ) f₂ fun i ↦ i.elim0))

/-- Maps of triples of indices agree when their components do. -/
theorem triple_ext {l k : Fin 3 → SimplexCategory} {u u' : l ⟶ k} (h₀ : u 0 = u' 0)
    (h₁ : u 1 = u' 1) (h₂ : u 2 = u' 2) : u = u' :=
  funext fun i ↦ by fin_cases i <;> assumption

variable (m : ℕ) (a r : SimplexCategory)

/-- A grid with the corepresented cell is a product of shapes. -/
def cornerIso (s b : SimplexCategory) :
    grid (freeLevel 3 m) ⦋0⦌ r a ⦋0⦌ s b ≅
      cellCorep m (pairIndex a b) ⊗ shape (gridIndex.obj (pairIndex r s)) :=
  NatIso.ofComponents
    (fun p ↦
      { hom := { app := fun q ↦ ↾fun z ↦
            (((z.1.1, Quiver.Hom.op (triple (z.2 0) (z.2 1) (z.2 2))) :
                ((Bridge.toCanonGamma.obj (m : SegalGamma),
                  op ((appendZeroFunctor 2 1).obj (pairIndex a b))) :
                    Canon.SegalGamma × (Fin 3 → SimplexCategory)ᵒᵖ) ⟶ p),
              triple (z.1.2 0) (z.1.2 1) (z.1.2 2)) }
        inv := { app := fun q ↦ ↾fun z ↦
            ((z.1.1, triple (z.2 0) (z.2 1) (z.2 2)),
              triple (z.1.2.unop 0) (z.1.2.unop 1) (z.1.2.unop 2)) }
        hom_inv_id := by
          refine SSet.hom_ext fun q ↦ ?_
          ext ⟨⟨z, u⟩, v⟩
          exact Prod.ext (Prod.ext rfl (triple_ext rfl rfl rfl)) (triple_ext rfl rfl rfl)
        inv_hom_id := by
          refine SSet.hom_ext fun q ↦ ?_
          ext ⟨⟨z, v⟩, u⟩
          exact Prod.ext (Prod.ext rfl (Quiver.Hom.unop_inj (triple_ext rfl rfl rfl)))
            (triple_ext rfl rfl rfl) })
    fun {p p'} g ↦ by
      refine SSet.hom_ext fun q ↦ ?_
      ext ⟨⟨z, u⟩, v⟩
      exact Prod.ext (Prod.ext rfl (Quiver.Hom.unop_inj (triple_ext rfl rfl rfl)))
        (triple_ext rfl rfl rfl)

variable (Z : Canon.GammaSpace.{0} 3)

/-- The cells at one label over a grid. -/
abbrev gridCells (x q : Fin 2 → SimplexCategory) : SSet.{0} :=
  (((gridPower Z).obj (op q)).obj (m : SegalGamma)).obj (op x)

/-- The map of corepresented diagrams of a map of cells. -/
abbrev cellCorepMap {x x' : Fin 2 → SimplexCategory} (f : x' ⟶ x) :
    cellCorep m x' ⟶ cellCorep m x :=
  mapSpace.corepMap
    ((𝟙 _, ((appendZeroFunctor 2 1).map f).op) :
      ((Bridge.toCanonGamma.obj (m : SegalGamma), op ((appendZeroFunctor 2 1).obj x)) :
        Canon.SegalGamma × (Fin 3 → SimplexCategory)ᵒᵖ) ⟶
      ((Bridge.toCanonGamma.obj (m : SegalGamma), op ((appendZeroFunctor 2 1).obj x')) :
        Canon.SegalGamma × (Fin 3 → SimplexCategory)ᵒᵖ))

/-- The cells over grids as spaces of maps are natural in the cell. -/
theorem gridCellsIso_naturality_cell {x x' : Fin 2 → SimplexCategory} (f : x' ⟶ x)
    (q : Fin 2 → SimplexCategory) :
    mapSpace.precomp (cellCorepMap m f ▷ shape (gridIndex.obj q)) Z ≫
        (gridCellsIso Z m x').hom.app (op q) =
      (gridCellsIso Z m x).hom.app (op q) ≫
        (((gridPower Z).obj (op q)).obj (m : SegalGamma)).map f.op := by
  change mapSpace.precomp (cellCorepMap m f ▷ gridShape.obj q) Z ≫
      mapSpace.precomp (β_ (cellCorep m x') (gridShape.obj q)).inv Z ≫ _ ≫ _ =
    (mapSpace.precomp (β_ (cellCorep m x) (gridShape.obj q)).inv Z ≫ _ ≫ _) ≫ _
  refine ((reassoc_of% (mapSpace.precomp_comp _ _ Z).symm) _).trans ?_
  rw [← BraidedCategory.braiding_inv_naturality_right, mapSpace.precomp_comp]
  simp only [Category.assoc, Iso.symm_hom]
  refine congrArg (_ ≫ ·) ?_
  refine (Iso.eq_inv_comp _).2 ?_
  refine ((reassoc_of% (mapSpace.diagramExpIso_precomp (cellCorepMap m f)
    (gridShape.obj q) Z).symm) _).trans ?_
  rw [Iso.hom_inv_id_assoc]
  exact mapSpace.precomp_corepMap _ _

/-- **The cells over grids as spaces of maps out of products of shapes.** -/
def squareCellsIso (s b : SimplexCategory) :
    mapSpace (grid (freeLevel 3 m) ⦋0⦌ r a ⦋0⦌ s b) Z ≅
      gridCells m Z (pairIndex a b) (pairIndex r s) :=
  mapSpace.isoOfIso (cornerIso m a r s b) Z ≪≫
    (gridCellsIso Z m (pairIndex a b)).app (op (pairIndex r s))

/-- The cells over grids as maps out of products of shapes are natural in the cell. -/
theorem squareCellsIso_cell (s : SimplexCategory) {b b' : SimplexCategory} (g : b' ⟶ b) :
    pre Z (mapBoth (𝟙 s) g) ≫ (squareCellsIso m a r Z s b').hom =
      (squareCellsIso m a r Z s b).hom ≫
        (((gridPower Z).obj (op (pairIndex r s))).obj (m : SegalGamma)).map
          (pairHom (𝟙 a) g).op := by
  change pre Z _ ≫ mapSpace.precomp (cornerIso m a r s b').inv Z ≫ _ =
    (mapSpace.precomp (cornerIso m a r s b).inv Z ≫ _) ≫ _
  refine ((reassoc_of% (mapSpace.precomp_comp _ _ Z).symm) _).trans ?_
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) (gridCellsIso_naturality_cell m Z (pairHom (𝟙 a) g)
    (pairIndex r s))).trans (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ ((reassoc_of% (mapSpace.precomp_comp _ _ Z).symm) _).symm
  refine congrArg (fun φ ↦ mapSpace.precomp φ Z ≫ _) ?_
  refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun q ↦ ?_)
  ext ⟨⟨z, v⟩, u⟩
  refine Prod.ext (Prod.ext rfl (midLine_hom_ext rfl (Category.comp_id (u 1)) rfl)) ?_
  exact midLine_hom_ext (Category.comp_id (v.unop 0)).symm rfl (Category.comp_id (v.unop 2)).symm

/-- The cells over grids as maps out of products of shapes are natural in the grid. -/
theorem squareCellsIso_grid {s s' : SimplexCategory} (g : s' ⟶ s) (b : SimplexCategory) :
    pre Z (mapBoth g (𝟙 b)) ≫ (squareCellsIso m a r Z s' b).hom =
      (squareCellsIso m a r Z s b).hom ≫
        (((gridPower Z).map (pairHom (𝟙 r) g).op).app (m : SegalGamma)).app
          (op (pairIndex a b)) := by
  change pre Z _ ≫ mapSpace.precomp (cornerIso m a r s' b).inv Z ≫ _ =
    (mapSpace.precomp (cornerIso m a r s b).inv Z ≫ _) ≫ _
  refine ((reassoc_of% (mapSpace.precomp_comp _ _ Z).symm) _).trans ?_
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) ((gridCellsIso Z m (pairIndex a b)).hom.naturality
    (pairHom (𝟙 r) g).op)).trans (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ ((reassoc_of% (mapSpace.precomp_comp
    (_ ◁ shapeMap (gridIndex.map (pairHom (𝟙 r) g))) (cornerIso m a r s b).inv Z).symm)
      _).symm
  refine congrArg (fun φ ↦ mapSpace.precomp φ Z ≫ _) ?_
  refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun q ↦ ?_)
  ext ⟨⟨z, v⟩, u⟩
  refine Prod.ext (Prod.ext rfl (midLine_hom_ext ?_ rfl ?_))
    (midLine_hom_ext rfl (Category.comp_id (v.unop 1)) rfl)
  · exact (Category.comp_id (u 0)).symm
  · exact (Category.comp_id (u 2)).symm

/-- A square of maps of pairs sorted into the factors. -/
theorem startSide_eq : startSide = mapBoth (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 2)) := by
  ext l s
  exact Prod.ext (Category.comp_id s.1).symm rfl

/-- The side at the end of the second factor, factor by factor. -/
theorem endSide_eq : endSide = mapBoth (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 2)) := by
  ext l s
  exact Prod.ext (Category.comp_id s.1).symm rfl

/-- The side at the end of the first factor, factor by factor. -/
theorem lastSide_eq : lastSide = mapBoth (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌) := by
  ext l s
  refine Prod.ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ ?_))) rfl
  exact (by decide : ∀ j : Fin 1, (1 : Fin 2) = (0 : Fin 2).succAbove j) _

/-- The vertex at the end of an edge of the first factor. -/
theorem lastVertex_eq :
    shear (SimplexCategory.δ 0) (𝟙 ⦋0⦌) = mapBoth (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) := by
  ext l s
  exact Prod.ext (congrArg (· ≫ _) (hom_zero_ext _ _)) rfl

/-- The vertex at the start of an edge of the second factor. -/
theorem startVertex_eq :
    along (SimplexCategory.δ 1) = mapBoth (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)) := by
  ext l s
  exact Prod.ext (hom_zero_ext _ _) rfl

/-- The degenerate edge of the first factor. -/
theorem degenerate_eq :
    edgeSwap ≫ along (SimplexCategory.σ 0) = mapBoth (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌) := by
  ext l s
  exact Prod.ext (hom_zero_ext _ _) (hom_zero_ext _ _)

variable {m a r Z} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ'

omit hZ hZ' in
/-- A diagram over grids, at one label and one entry of the third direction, read at the cells of a
line. -/
abbrev readGrid (G : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (m : ℕ) (r : SimplexCategory) (L : SimplexCategory ⥤ (Fin 2 → SimplexCategory)) :
    SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  (withFirst r).op ⋙ G ⋙ (evaluation _ _).obj (m : SegalGamma) ⋙
    (Functor.whiskeringLeft _ _ _).obj L.op

/-- The powers by grids read at two indices are Kan complexes. -/
theorem kanComplex_readGrid (L : SimplexCategory ⥤ (Fin 2 → SimplexCategory))
    (s b : SimplexCategoryᵒᵖ) :
    SSet.KanComplex (((readGrid (gridPower Z) m r L).obj s).obj b) :=
  (isTarget_gridPower hZ hZ' _).kan ((m : SegalGamma), op (L.obj b.unop))

/-- Squares with a degenerate side form a homotopy pullback with a Kan corner, on which the powers
by grids are composable pairs. -/
theorem exists_edgesPullback_gridPower :
    HasEdgesPullback (readGrid (gridPower Z) m r (withFirst a)) ∧
    ∃ (T : SSet.{0}) (_ : SSet.KanComplex T)
      (t : T ⟶ gridCells m Z (pairIndex a ⦋1⦌) (pairIndex r ⦋1⦌))
      (p : T ⟶ gridCells m Z (pairIndex a ⦋0⦌) (pairIndex r ⦋0⦌)),
      IsHomotopyPullback t p (secondSide (readGrid (gridPower Z) m r (withFirst a)) ⦋1⦌ 1)
        (firstMap (readGrid (gridPower Z) m r (withFirst a))
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ⦋0⦌) := by
  let e := squareCellsIso m a r Z
  have e₀ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := hom_zero_ext _ _
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by
    ext i : 3; fin_cases i; rfl
  have e₂ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by
    ext i : 3; fin_cases i; rfl
  have h := (isHomotopyPullback_collapse (P := freeLevel 3 m) (a' := ⦋0⦌) (c' := r) (a := a)
    (c := ⦋0⦌) hZ hZ').of_isIso (a' := pre Z collapse ≫ (e ⦋1⦌ ⦋1⦌).hom)
    (b' := pre Z (along (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)) ≫ (e ⦋0⦌ ⦋0⦌).hom)
    (𝟙 _) (e _ _).hom (e _ _).hom (e _ _).hom (Category.id_comp _).symm (Category.id_comp _).symm
    (by rw [endSide_eq]; exact squareCellsIso_cell m a r Z _ _)
    (by rw [degenerate_eq]; exact squareCellsIso_grid m a r Z _ _)
  have hT : IsHomotopyPullback (pre Z collapse ≫ (e ⦋1⦌ ⦋1⦌).hom)
      (pre Z (along (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)) ≫ (e ⦋0⦌ ⦋0⦌).hom)
      (secondSide (readGrid (gridPower Z) m r (withFirst a)) ⦋1⦌ 1)
      (firstMap (readGrid (gridPower Z) m r (withFirst a))
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ⦋0⦌) := by
    rw [secondSide, firstMap, e₁, e₀]
    exact h
  have h₂ := (isHomotopyPullback_collapse_edges (P := freeLevel 3 m) (a' := ⦋0⦌) (c' := r) (a := a)
    (c := ⦋0⦌) hZ hZ').of_isIso
    (a' := (pre Z collapse ≫ (e ⦋1⦌ ⦋1⦌).hom) ≫
      (((gridPower Z).obj (op (pairIndex r ⦋1⦌))).obj (m : SegalGamma)).map
        (pairHom (𝟙 a) (SimplexCategory.δ (1 : Fin 2))).op)
    (b' := (pre Z collapse ≫ (e ⦋1⦌ ⦋1⦌).hom) ≫
      (((gridPower Z).map (pairHom (𝟙 r) (SimplexCategory.δ (0 : Fin 2))).op).app
        (m : SegalGamma)).app (op (pairIndex a ⦋1⦌)))
    (𝟙 _) (e _ _).hom (e _ _).hom (e _ _).hom
    (by rw [Category.id_comp, Category.assoc, ← squareCellsIso_cell, pre_comp, startSide_eq,
      Category.assoc])
    (by rw [Category.id_comp, Category.assoc, ← squareCellsIso_grid, pre_comp, lastSide_eq,
      Category.assoc])
    (by rw [lastVertex_eq]; exact squareCellsIso_grid m a r Z _ _)
    (by rw [startVertex_eq]; exact squareCellsIso_cell m a r Z _ _)
  refine ⟨(hasEdgesPullback_iff (fun s b ↦ kanComplex_readGrid hZ hZ' _ s b) hT).2 ?_, _,
    Canon.mapSpace.kanComplex hZ', _, _, hT⟩
  rw [secondSide, secondSide, firstMap, firstMap, e₁, e₂]
  exact h₂

/-- **The powers by grids: a square with a degenerate side is a composable pair.** -/
theorem hasEdgesPullback_gridPower :
    HasEdgesPullback (readGrid (gridPower Z) m r (withFirst a)) :=
  (exists_edgesPullback_gridPower hZ hZ').1

omit hZ hZ'

/-- The diagram corepresented by a label and a point is the free diagram of the label. -/
def cellCorepPointIso (m : ℕ) : cellCorep m (pairIndex ⦋0⦌ ⦋0⦌) ≅ freeLevel 3 m :=
  NatIso.ofComponents
    (fun p ↦
      { hom := { app := fun l ↦ ↾fun z ↦ z.1 }
        inv := { app := fun l ↦ ↾fun γ ↦
            ((γ, Quiver.Hom.op (triple (SimplexCategory.const _ _ 0) (SimplexCategory.const _ _ 0)
                (SimplexCategory.const _ _ 0))) :
              ((Bridge.toCanonGamma.obj (m : SegalGamma),
                  op ((appendZeroFunctor 2 1).obj (pairIndex ⦋0⦌ ⦋0⦌))) :
                    Canon.SegalGamma × (Fin 3 → SimplexCategory)ᵒᵖ) ⟶ p) }
        hom_inv_id := by
          refine SSet.hom_ext fun l ↦ ?_
          ext ⟨γ, v⟩
          exact Prod.ext rfl (Quiver.Hom.unop_inj
            (triple_ext (hom_zero_ext _ _) (hom_zero_ext _ _) (hom_zero_ext _ _))) })
    fun {p p'} g ↦ by
      refine SSet.hom_ext fun l ↦ ?_
      ext ⟨γ, v⟩
      rfl

include hZ in
/-- The levels at an index with no steps in the first direction are essentially constant. -/
theorem isWeakEquivalence_level_toZero (m : ℕ) (k : Fin 3 → SimplexCategory) (h : k 0 = ⦋0⦌) :
    IsWeakEquivalence ((Z.level m).map (toZero k).op) := by
  have h₁ := (Bridge.isWeakEquivalence_iff _).1
    (((hZ.isComplete m).toIsNFoldSegalSpace).essentiallyConstant 0 k h)
  have hz : Canon.MultiSimplicialSpace.zeroAbove 0 k = zeroIndex 3 := funext fun j ↦ by
    fin_cases j
    · exact h
    · rfl
    · rfl
  rw [show toZero k = Canon.MultiSimplicialSpace.toZeroAbove 0 k ≫ eqToHom hz from
    hom_zeroIndex_ext _ _, op_comp, Functor.map_comp]
  exact (isWeakEquivalence_of_isIso _).comp h₁

include hZ in
/-- **At a point the powers by grids are constant along the grid.** -/
theorem isWeakEquivalence_gridPower_point (m : ℕ) {q q' : Fin 2 → SimplexCategory} (f : q' ⟶ q) :
    IsWeakEquivalence ((((gridPower Z).map f.op).app (m : SegalGamma)).app
      (op (pairIndex ⦋0⦌ ⦋0⦌))) := by
  let ι (k : (Fin 3 → SimplexCategory)ᵒᵖ) :
      (homSpaces (cellCorep m (pairIndex ⦋0⦌ ⦋0⦌)) Z).obj k ≅ (Z.level m).obj k :=
    mapSpace.isoOfIso (MonoidalCategory.whiskerRightIso (cellCorepPointIso m) (shape k.unop)) Z ≪≫
      (Canon.GammaSpace.homSpacesFreeIso m Z).app k
  have nat {k k' : (Fin 3 → SimplexCategory)ᵒᵖ} (g : k ⟶ k') :
      (homSpaces (cellCorep m (pairIndex ⦋0⦌ ⦋0⦌)) Z).map g ≫ (ι k').hom =
        (ι k).hom ≫ (Z.level m).map g := by
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) ((Canon.GammaSpace.homSpacesFreeIso m Z).hom.naturality
      g)).trans (Category.assoc _ _ _).symm)
    change mapSpace.precomp (_ ◁ shapeMap g.unop) Z ≫ mapSpace.precomp _ Z ≫ _ =
      mapSpace.precomp _ Z ≫ mapSpace.precomp (_ ◁ shapeMap g.unop) Z ≫ _
    refine ((reassoc_of% (mapSpace.precomp_comp _ _ Z).symm) _).trans
      (Eq.trans ?_ ((reassoc_of% (mapSpace.precomp_comp _ _ Z).symm) _).symm)
    exact congrArg (fun φ ↦ mapSpace.precomp φ Z ≫ _) (whisker_exchange _ _).symm
  have hf : IsWeakEquivalence ((Z.level m).map (gridIndex.map f).op) := by
    refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_level_toZero hZ m _ rfl)
      (f := (Z.level m).map (toZero (gridIndex.obj q)).op) ?_
    rw [← Functor.map_comp, ← op_comp,
      show gridIndex.map f ≫ toZero _ = toZero (gridIndex.obj q') from hom_zeroIndex_ext _ _]
    exact isWeakEquivalence_level_toZero hZ m _ rfl
  refine IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_of_isIso ((gridCellsIso Z m (pairIndex ⦋0⦌ ⦋0⦌)).hom.app (op q))) ?_
  refine (congrArg IsWeakEquivalence
    ((gridCellsIso Z m (pairIndex ⦋0⦌ ⦋0⦌)).hom.naturality f.op)).mp ?_
  refine IsWeakEquivalence.comp ?_ (isWeakEquivalence_of_isIso _)
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso (ι _).hom)
    (show IsWeakEquivalence ((homSpaces _ Z).map (gridIndex.map f).op ≫ _) from ?_)
  exact (congrArg IsWeakEquivalence (nat _)).mpr ((isWeakEquivalence_of_isIso _).comp hf)

end FusionFieldTheory.CosliceTwo
