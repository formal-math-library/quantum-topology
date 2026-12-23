import Canon.CobordismGeneral.Values.Proofs.Targets.Adjointable
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.GridSquareLevels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Levels

/-!
# The shifted cells of the powers by grids

The cells one step in the first direction and `n` in the second of the powers by the grids
`(k, 0)` are the 2-morphisms and 3-morphisms of the three-fold target: a corepresented cell times
the shape of such a grid is the corepresented cell with `k` steps in the third direction. So with
adjoints for 2-morphisms their edges are adjointable.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.gridColumns`: cells of the powers by the grids `(k, 0)` along the
  vertical line, at moved indices.
* `FusionFieldTheory.CosliceTwo.isAdjointable_gridColumns`: with adjoints their shifted edges are
  adjointable.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open Canon (mapSpace)
open Canon.GammaSpace (shape)
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.CosliceTwo

open Codiagonal (lineAt onLevels shiftLevels cellsAt)

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The cells at moved indices of the powers by the grids `(k, 0)` along the vertical line, the
place on the line first. -/
def gridColumns (K : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory)) :
    SimplicialObject (SimplicialObject SSet.{0}) :=
  ((sliceFunctor (0 : Fin 2) (zeroIndex 2)).op ⋙ gridPower Z ⋙ Functor.uncurry ⋙
    (Functor.whiskeringLeft _ _ _).obj
      (lineAt m (sliceFunctor (1 : Fin 2) (zeroIndex 2)) ⋙ onLevels K)).flip

/-- The index of a cell with one step in the first direction. -/
abbrev shiftedPlace (n : SimplexCategory) : Fin 2 → SimplexCategory :=
  shiftLevels.obj ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj n)

/-- The index of a grid without steps in the strict direction. -/
abbrev topPlace (k : SimplexCategory) : Fin 2 → SimplexCategory :=
  (sliceFunctor (0 : Fin 2) (zeroIndex 2)).obj k

/-- The index of a cell of the last two directions. -/
abbrev cubePlace (n k : SimplexCategory) : Fin 3 → SimplexCategory :=
  (cellIndexFunctor 2 3).obj (n, k)

/-- A corepresented cell times the shape of a grid is a corepresented cube. -/
def cubeIso (n k : SimplexCategory) :
    cellCorep m (shiftedPlace n) ⊗ shape (gridIndex.obj (topPlace k)) ≅
      mapSpace.corep ((Bridge.toCanonGamma.obj (m : SegalGamma), op (cubePlace n k)) :
        Canon.SegalGamma × (Fin 3 → SimplexCategory)ᵒᵖ) :=
  NatIso.ofComponents
    (fun p ↦
      { hom := { app := fun q ↦ ↾fun z ↦
            ((z.1.1, Quiver.Hom.op (triple (z.1.2.unop 0) (z.1.2.unop 1) (z.2 2))) :
              ((Bridge.toCanonGamma.obj (m : SegalGamma), op (cubePlace n k)) :
                Canon.SegalGamma × (Fin 3 → SimplexCategory)ᵒᵖ) ⟶ p) }
        inv := { app := fun q ↦ ↾fun z ↦
            (((z.1, Quiver.Hom.op (triple (z.2.unop 0) (z.2.unop 1)
                (SimplexCategory.const _ _ 0))) :
              ((Bridge.toCanonGamma.obj (m : SegalGamma),
                op ((appendZeroFunctor 2 1).obj (shiftedPlace n))) :
                Canon.SegalGamma × (Fin 3 → SimplexCategory)ᵒᵖ) ⟶ p),
              triple (SimplexCategory.const _ _ 0) (SimplexCategory.const _ _ 0)
                (z.2.unop 2)) }
        hom_inv_id := by
          refine SSet.hom_ext fun q ↦ ?_
          ext ⟨⟨g, u⟩, v⟩
          exact Prod.ext (Prod.ext rfl (Quiver.Hom.unop_inj (triple_ext rfl rfl
            (SimplexCategory.isTerminalZero.hom_ext _ _))))
            (triple_ext (SimplexCategory.isTerminalZero.hom_ext _ _)
              (SimplexCategory.isTerminalZero.hom_ext _ _) rfl)
        inv_hom_id := by
          refine SSet.hom_ext fun q ↦ ?_
          ext ⟨g, u⟩
          exact Prod.ext rfl (Quiver.Hom.unop_inj (triple_ext rfl rfl rfl)) })
    fun {p p'} g ↦ by
      refine SSet.hom_ext fun q ↦ ?_
      ext ⟨⟨g', u⟩, v⟩
      exact Prod.ext rfl (Quiver.Hom.unop_inj (triple_ext rfl rfl rfl))

/-- The index of a cell of the last two directions at one label. -/
abbrev cubeIndex (n k : SimplexCategory) : Canon.SegalGamma × (Fin 3 → SimplexCategory)ᵒᵖ :=
  (Bridge.toCanonGamma.obj (m : SegalGamma), op (cubePlace n k))

/-- A map of cubes. -/
abbrev cubeMap {n n' k k' : SimplexCategory} (θ : n' ⟶ n) (ψ : k' ⟶ k) :
    cubeIndex m n k ⟶ cubeIndex m n' k' :=
  (𝟙 _, ((cellIndexFunctor 2 3).map
    ((θ, ψ) : ((n', k') : SimplexCategory × SimplexCategory) ⟶ (n, k))).op)

/-- The identification is natural in the place on the vertical line. -/
theorem cubeIso_cell {n n' : SimplexCategory} (θ : n' ⟶ n) (k : SimplexCategory) :
    cellCorepMap m (shiftLevels.map ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map θ)) ▷
        shape (gridIndex.obj (topPlace k)) ≫ (cubeIso m n k).hom =
      (cubeIso m n' k).hom ≫ mapSpace.corepMap (cubeMap m θ (𝟙 k)) := by
  refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun q ↦ ?_)
  ext ⟨⟨g, u⟩, v⟩
  exact Prod.ext rfl (Quiver.Hom.unop_inj (triple_ext (congrArg (_ ≫ ·)
    (shiftUp.map_id ⦋0⦌)) rfl (Category.comp_id _).symm))

/-- The identification is natural in the grid. -/
theorem cubeIso_grid (n : SimplexCategory) {k k' : SimplexCategory} (ψ : k' ⟶ k) :
    cellCorep m (shiftedPlace n) ◁
        gridShape.map ((sliceFunctor (0 : Fin 2) (zeroIndex 2)).map ψ) ≫ (cubeIso m n k).hom =
      (cubeIso m n k').hom ≫ mapSpace.corepMap (cubeMap m (𝟙 n) ψ) := by
  refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun q ↦ ?_)
  ext ⟨⟨g, u⟩, v⟩
  exact Prod.ext rfl (Quiver.Hom.unop_inj (triple_ext (Category.comp_id _).symm
    (Category.comp_id _).symm rfl))

/-- The cells of the last two directions as shifted cells over grids. -/
def cubesToGrids (n k : SimplexCategory) :
    Z.obj (cubeIndex m n k) ⟶
      gridCells m Z (shiftedPlace n) (topPlace k) :=
  (mapSpace.evalCorep (cubeIndex m n k) Z).inv ≫ mapSpace.precomp (cubeIso m n k).hom Z ≫
    (gridCellsIso Z m (shiftedPlace n)).hom.app (op (topPlace k))

instance (n k : SimplexCategory) : IsIso (cubesToGrids Z m n k) :=
  ((mapSpace.evalCorep (cubeIndex m n k) Z).symm ≪≫
    mapSpace.isoOfIso (cubeIso m n k).symm Z ≪≫
      (gridCellsIso Z m (shiftedPlace n)).app (op (topPlace k))).isIso_hom

/-- A map of cubes on the spaces of maps out of them. -/
theorem map_cubeMap {j j' : Canon.SegalGamma × (Fin 3 → SimplexCategory)ᵒᵖ} (a : j ⟶ j') :
    Z.map a ≫ (mapSpace.evalCorep j' Z).inv =
      (mapSpace.evalCorep j Z).inv ≫ mapSpace.precomp (mapSpace.corepMap a) Z :=
  (Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (mapSpace.precomp_corepMap a Z).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans
        (Category.comp_id _)))))

/-- Three squares in a row. -/
theorem map_sq_three {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : SSet.{0}} {f₁ : X₁ ⟶ X₂} {f₂ : X₂ ⟶ X₃}
    {f₃ : X₃ ⟶ X₄} {g₁ : Y₁ ⟶ Y₂} {g₂ : Y₂ ⟶ Y₃} {g₃ : Y₃ ⟶ Y₄} {v₁ : X₁ ⟶ Y₁} {v₂ : X₂ ⟶ Y₂}
    {v₃ : X₃ ⟶ Y₃} {v₄ : X₄ ⟶ Y₄} (h₁ : v₁ ≫ g₁ = f₁ ≫ v₂) (h₂ : v₂ ≫ g₂ = f₂ ≫ v₃)
    (h₃ : v₃ ≫ g₃ = f₃ ≫ v₄) : v₁ ≫ g₁ ≫ g₂ ≫ g₃ = (f₁ ≫ f₂ ≫ f₃) ≫ v₄ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, Category.assoc, Category.assoc]

/-- The identification of cells commutes with the maps of the vertical line. -/
theorem cubesToGrids_cell {n n' : SimplexCategory} (θ : n' ⟶ n) (k : SimplexCategory) :
    Z.map (cubeMap m θ (𝟙 k)) ≫ cubesToGrids Z m n' k =
      cubesToGrids Z m n k ≫ (((gridPower Z).obj (op (topPlace k))).obj (m : SegalGamma)).map
        (shiftLevels.map ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map θ)).op := by
  refine map_sq_three (map_cubeMap Z _) ((mapSpace.precomp_comp _ _ Z).symm.trans
    ((congrArg (mapSpace.precomp · Z) (cubeIso_cell m θ k).symm).trans
      (mapSpace.precomp_comp _ _ Z))) ?_
  exact gridCellsIso_naturality_cell m Z
    (shiftLevels.map ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map θ)) (topPlace k)

/-- The identification of cells commutes with the maps of grids. -/
theorem cubesToGrids_grid (n : SimplexCategory) {k k' : SimplexCategory} (ψ : k' ⟶ k) :
    Z.map (cubeMap m (𝟙 n) ψ) ≫ cubesToGrids Z m n k' =
      cubesToGrids Z m n k ≫ (((gridPower Z).map
        ((sliceFunctor (0 : Fin 2) (zeroIndex 2)).map ψ).op).app (m : SegalGamma)).app
          (op (shiftedPlace n)) := by
  refine map_sq_three (map_cubeMap Z _) ((mapSpace.precomp_comp _ _ Z).symm.trans
    ((congrArg (mapSpace.precomp · Z) (cubeIso_grid m n ψ).symm).trans
      (mapSpace.precomp_comp _ _ Z))) ?_
  exact (gridCellsIso Z m (shiftedPlace n)).hom.naturality
    ((sliceFunctor (0 : Fin 2) (zeroIndex 2)).map ψ).op

/-- The 2-morphisms and 3-morphisms in the shifted cells over grids. -/
def cellsToGrids :
    NUpleSimplicialSpace.cells 2 ((Bridge.ofGammaSpace Z).obj (m : SegalGamma)) ⟶
      gridColumns Z m shiftLevels where
  app n :=
    { app := fun k ↦ cubesToGrids Z m n.unop k.unop
      naturality := fun k k' ψ ↦ cubesToGrids_grid Z m n.unop ψ.unop }
  naturality n n' θ := NatTrans.ext (funext fun k ↦ by
    refine (cubesToGrids_cell Z m θ.unop k.unop).trans (congrArg (_ ≫ ·) ?_)
    refine Eq.trans ?_ (congrArg (· ≫ _) (congrArg (fun t ↦ t.app _)
      (((gridPower Z).obj (op (topPlace k.unop))).map_id (m : SegalGamma)))).symm
    exact (Category.id_comp _).symm)

variable {Z}

/-- **With adjoints the shifted edges over grids are adjointable.** -/
theorem isAdjointable_gridColumns (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hd : HasDuals (Bridge.ofGammaSpace Z)) (g : levelPoint (gridColumns Z 1 shiftLevels) 1) :
    IsAdjointable (gridColumns Z 1 shiftLevels) g := by
  have : IsIso (((cellsToGrids Z 1).app (op ⦋1⦌)).app (op ⦋0⦌)) :=
    inferInstanceAs (IsIso (cubesToGrids Z 1 ⦋1⦌ ⦋0⦌))
  have key : ∀ {A B : SSet.{0}} (φ : A ⟶ B) [IsIso φ] (y : B _⦋0⦌),
      ∃ x, φ.app (op ⦋0⦌) x = y := fun φ _ y ↦ ⟨(inv φ).app (op ⦋0⦌) y,
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id φ) (op ⦋0⦌)) y⟩
  obtain ⟨f, hf⟩ : ∃ f, mapPoint (cellsToGrids Z 1) f = g :=
    key (((cellsToGrids Z 1).app (op ⦋1⦌)).app (op ⦋0⦌)) g
  have h := (CobordismGeneral.Values.isAdjointable_cells
    ((Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ).2 ((1 : ℕ) : SegalGamma))
      (by norm_num) (hd.2 2 (by norm_num) (by norm_num)) f).map (cellsToGrids Z 1)
  rwa [hf] at h

end FusionFieldTheory.CosliceTwo
