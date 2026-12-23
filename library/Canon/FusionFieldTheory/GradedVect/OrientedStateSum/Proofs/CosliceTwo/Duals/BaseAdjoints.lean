import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapSerre
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Forget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.GridCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.StrictFibration

/-!
# Adjoints in the strict line of the base

A cell of the first two directions of the three-fold target is a chain in the power by a grid
without top direction, and chains map into their total spaces by the unit of the extension by
columns, a weak equivalence. So with adjoints every edge of the strict line of the bases is
adjointable, and every arrow of its homotopy bicategory has a left adjoint.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.cellsToBase`: the cells in the strict line of the bases.
* `FusionFieldTheory.CosliceTwo.exists_leftAdjoint_base`: **left adjoints in the base.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open Canon (mapSpace)
open Canon.GammaSpace (shape shapeMap)
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.CosliceTwo

open Codiagonal (colLevels rowPlace lineFunctor)

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The index of a chain in the first direction. -/
abbrev flatChainPlace (n : SimplexCategory) : Fin 2 → SimplexCategory :=
  rowPlace.obj (lineFunctor.obj n)

/-- The index of a grid without steps in the top direction. -/
abbrev strictPlace (k : SimplexCategory) : Fin 2 → SimplexCategory :=
  colLevels.obj ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj k)

/-- The index of a cell of the first two directions. -/
abbrev flatIndex (n k : SimplexCategory) : Canon.SegalGamma × (Fin 3 → SimplexCategory)ᵒᵖ :=
  (Bridge.toCanonGamma.obj (m : SegalGamma), op ((cellIndexFunctor 1 3).obj (n, k)))

/-- A map of cells of the first two directions. -/
abbrev flatMap {n n' k k' : SimplexCategory} (θ : n' ⟶ n) (ψ : k' ⟶ k) :
    flatIndex m n k ⟶ flatIndex m n' k' :=
  (𝟙 _, ((cellIndexFunctor 1 3).map
    ((θ, ψ) : ((n', k') : SimplexCategory × SimplexCategory) ⟶ (n, k))).op)

/-- A corepresented chain times the shape of a grid without top direction is a corepresented cell
of the first two directions. -/
def flatIso (n k : SimplexCategory) :
    cellCorep m (flatChainPlace n) ⊗ shape (gridIndex.obj (strictPlace k)) ≅
      mapSpace.corep (flatIndex m n k) :=
  NatIso.ofComponents
    (fun p ↦
      { hom := { app := fun q ↦ ↾fun z ↦
            ((z.1.1, Quiver.Hom.op (triple (z.1.2.unop 0) (z.2 1)
              (SimplexCategory.const _ _ 0))) : flatIndex m n k ⟶ p) }
        inv := { app := fun q ↦ ↾fun z ↦
            (((z.1, Quiver.Hom.op (triple (z.2.unop 0) (SimplexCategory.const _ _ 0)
                (SimplexCategory.const _ _ 0))) :
              ((Bridge.toCanonGamma.obj (m : SegalGamma),
                op ((appendZeroFunctor 2 1).obj (flatChainPlace n))) :
                Canon.SegalGamma × (Fin 3 → SimplexCategory)ᵒᵖ) ⟶ p),
              triple (SimplexCategory.const _ _ 0) (z.2.unop 1)
                (SimplexCategory.const _ _ 0)) }
        hom_inv_id := by
          refine SSet.hom_ext fun q ↦ ?_
          ext ⟨⟨g, u⟩, v⟩
          exact Prod.ext (Prod.ext rfl (Quiver.Hom.unop_inj (triple_ext rfl
            (SimplexCategory.isTerminalZero.hom_ext _ _)
            (SimplexCategory.isTerminalZero.hom_ext _ _))))
            (triple_ext (SimplexCategory.isTerminalZero.hom_ext _ _) rfl
              (SimplexCategory.isTerminalZero.hom_ext _ _))
        inv_hom_id := by
          refine SSet.hom_ext fun q ↦ ?_
          ext ⟨g, u⟩
          exact Prod.ext rfl (Quiver.Hom.unop_inj (triple_ext rfl rfl
            (SimplexCategory.isTerminalZero.hom_ext _ _))) })
    fun {p p'} g ↦ by
      refine SSet.hom_ext fun q ↦ ?_
      ext ⟨⟨g', u⟩, v⟩
      exact Prod.ext rfl (Quiver.Hom.unop_inj (triple_ext rfl rfl
        (SimplexCategory.isTerminalZero.hom_ext _ _)))

/-- The identification is natural in the chain. -/
theorem flatIso_chain {n n' : SimplexCategory} (θ : n' ⟶ n) (k : SimplexCategory) :
    cellCorepMap m (rowPlace.map (lineFunctor.map θ)) ▷ shape (gridIndex.obj (strictPlace k)) ≫
        (flatIso m n k).hom =
      (flatIso m n' k).hom ≫ mapSpace.corepMap (flatMap m θ (𝟙 k)) := by
  refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun q ↦ ?_)
  ext ⟨⟨g, u⟩, v⟩
  exact Prod.ext rfl (Quiver.Hom.unop_inj (triple_ext rfl (Category.comp_id _).symm
    (SimplexCategory.isTerminalZero.hom_ext _ _)))

/-- The identification is natural in the grid. -/
theorem flatIso_grid (n : SimplexCategory) {k k' : SimplexCategory} (ψ : k' ⟶ k) :
    cellCorep m (flatChainPlace n) ◁
        gridShape.map (colLevels.map ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map ψ)) ≫
          (flatIso m n k).hom =
      (flatIso m n k').hom ≫ mapSpace.corepMap (flatMap m (𝟙 n) ψ) := by
  refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun q ↦ ?_)
  ext ⟨⟨g, u⟩, v⟩
  exact Prod.ext rfl (Quiver.Hom.unop_inj (triple_ext (Category.comp_id _).symm rfl
    (SimplexCategory.isTerminalZero.hom_ext _ _)))

/-- The cells of the first two directions as chains over grids. -/
def flatToChains (n k : SimplexCategory) :
    Z.obj (flatIndex m n k) ⟶ gridCells m Z (flatChainPlace n) (strictPlace k) :=
  (mapSpace.evalCorep (flatIndex m n k) Z).inv ≫ mapSpace.precomp (flatIso m n k).hom Z ≫
    (gridCellsIso Z m (flatChainPlace n)).hom.app (op (strictPlace k))

instance (n k : SimplexCategory) : IsIso (flatToChains Z m n k) :=
  ((mapSpace.evalCorep (flatIndex m n k) Z).symm ≪≫
    mapSpace.isoOfIso (flatIso m n k).symm Z ≪≫
      (gridCellsIso Z m (flatChainPlace n)).app (op (strictPlace k))).isIso_hom

/-- The identification of cells commutes with the maps of chains. -/
theorem flatToChains_chain {n n' : SimplexCategory} (θ : n' ⟶ n) (k : SimplexCategory) :
    Z.map (flatMap m θ (𝟙 k)) ≫ flatToChains Z m n' k =
      flatToChains Z m n k ≫ (((gridPower Z).obj (op (strictPlace k))).obj (m : SegalGamma)).map
        (rowPlace.map (lineFunctor.map θ)).op := by
  refine map_sq_three (map_cubeMap Z _) ((mapSpace.precomp_comp _ _ Z).symm.trans
    ((congrArg (mapSpace.precomp · Z) (flatIso_chain m θ k).symm).trans
      (mapSpace.precomp_comp _ _ Z))) ?_
  exact gridCellsIso_naturality_cell m Z (rowPlace.map (lineFunctor.map θ)) (strictPlace k)

/-- The identification of cells commutes with the maps of grids. -/
theorem flatToChains_grid (n : SimplexCategory) {k k' : SimplexCategory} (ψ : k' ⟶ k) :
    Z.map (flatMap m (𝟙 n) ψ) ≫ flatToChains Z m n k' =
      flatToChains Z m n k ≫ (((gridPower Z).map
        (colLevels.map ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map ψ)).op).app
          (m : SegalGamma)).app (op (flatChainPlace n)) := by
  refine map_sq_three (map_cubeMap Z _) ((mapSpace.precomp_comp _ _ Z).symm.trans
    ((congrArg (mapSpace.precomp · Z) (flatIso_grid m n ψ).symm).trans
      (mapSpace.precomp_comp _ _ Z))) ?_
  exact (gridCellsIso Z m (flatChainPlace n)).hom.naturality
    (colLevels.map ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map ψ)).op

/-- The chains over the strict grids, as a family. -/
abbrev chainLevels : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :=
  (byLength.obj (gridRows Z)).flip

/-- The cells of the first two directions in the chains over the strict grids. -/
def cellsToChains :
    NUpleSimplicialSpace.cells 1 ((Bridge.ofGammaSpace Z).obj (m : SegalGamma)) ⟶
      lineCells (chainLevels Z) (m : SegalGamma) 1 where
  app n :=
    { app := fun k ↦ flatToChains Z m n.unop k.unop
      naturality := fun _ _ ψ ↦ flatToChains_grid Z m n.unop ψ.unop }
  naturality _ _ θ := NatTrans.ext (funext fun k ↦
    flatToChains_chain Z m θ.unop k.unop)

/-- The chains in their total spaces. -/
def chainUnit : chainLevels Z ⟶ baseLevels Z :=
  (flipFunctor _ _ _).map (byLength.map (Functor.whiskerLeft (gridRows Z) baseUnitTrans))

/-- **The cells of the first two directions in the strict line of the bases.** -/
def cellsToBase :
    NUpleSimplicialSpace.cells 1 ((Bridge.ofGammaSpace Z).obj (m : SegalGamma)) ⟶
      lineCells (baseLevels Z) (m : SegalGamma) 1 :=
  cellsToChains Z m ≫ lineMap (chainUnit Z) (m : SegalGamma) 1

variable {Z} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ'

/-- The cells map to the strict line of the bases by weak equivalences. -/
theorem isWeakEquivalence_cellsToBase (n k : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((cellsToBase Z m).app n).app k) :=
  (isWeakEquivalence_of_isIso (flatToChains Z m n.unop k.unop)).comp
    (Codiagonal.isWeakEquivalence_baseUnit
      (isSymmetricMonoidal_rowCells (isTarget_gridPower hZ hZ' (op (strictPlace k.unop))))
      (m : SegalGamma) (op (lineFunctor.obj n.unop)))

/-- With adjoints for 1-morphisms every edge of the strict line of the bases is adjointable. -/
theorem isAdjointable_baseLine (hd : HasDuals (HigherCat.Bridge.ofGammaSpace Z))
    (f : levelPoint (lineCells (baseLevels Z) ((1 : ℕ) : SegalGamma) 1) 1) :
    IsAdjointable (lineCells (baseLevels Z) ((1 : ℕ) : SegalGamma) 1) f := by
  obtain ⟨u, hu⟩ := (isWeakEquivalence_cellsToBase 1 hZ hZ' (op ⦋1⦌)
    (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk f)
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective u
  rw [SSet.mapπ₀_mk] at hu
  exact ((CobordismGeneral.Values.isAdjointable_cells
    ((Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ).2 ((1 : ℕ) : SegalGamma))
      (by norm_num) (hd.2 1 one_pos (by norm_num)) t).map (cellsToBase Z 1)).congr hu

variable (hd : HasDuals (HigherCat.Bridge.ofGammaSpace Z))
  (hB : ∀ a, IsSegalSpace ((lineCells (baseLevels Z) ((1 : ℕ) : SegalGamma) 1).obj a))
  (hB' : ∀ b, IsSegalSpace (lineCells (baseLevels Z) ((1 : ℕ) : SegalGamma) 1 ⋙
    (evaluation _ _).obj b))

include hd

/-- **Left adjoints in the base**: every arrow of the homotopy bicategory of the strict line of
the bases has a left adjoint. -/
theorem exists_leftAdjoint_base {x y : MarkedBicat (isMarked_pinned hB hB')} (g : x ⟶ y) :
    ∃ l : y ⟶ x, Nonempty (Bicategory.Adjunction l g) :=
  exists_leftAdjoint hB hB' (isCompleteSegalSpace_strictBase hZ hZ' 1 (zeroIndex 2) 1 2) g
    (isAdjointable_baseLine hZ hZ' hd _)

end FusionFieldTheory.CosliceTwo
