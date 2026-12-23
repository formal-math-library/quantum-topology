import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.FirstRowForget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.RowEvaluation
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.GridSquareLevels

/-!
# Cells of the powers by grids from cells of the target

A cell of a power by a grid is known by its values at all places over its index and the grid.  So
a natural way to send the pairs of maps into an index and a grid to maps into one place pulls the
cells of the target at that place back to cells of the power, with the values it prescribes.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.gridPull`: **the pullback of the cells of the target.**
* `FusionFieldTheory.CosliceTwo.gridPull_gridCellValue`: its values.
* `FusionFieldTheory.CosliceTwo.gridCell_ext`: a cell is known by its values.
* `FusionFieldTheory.CosliceTwo.gridPull_map`, `gridPull_gridPower_map`: naturality.
* `FusionFieldTheory.CosliceTwo.gridConst`: the cells of the target, constant along a grid.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HigherCat
open Canon (mapSpace)
open Canon.GammaSpace (shape)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ) {p q : Fin 2 → SimplexCategory}
  {l : Fin 3 → SimplexCategory}

/-- Natural ways to send pairs of maps into an index and a grid to maps into a place. -/
structure PairedPlace (p q : Fin 2 → SimplexCategory) (l : Fin 3 → SimplexCategory) where
  /-- The map into the place of a pair. -/
  hom : ∀ k, (k ⟶ (appendZeroFunctor 2 1).obj p) → (k ⟶ gridIndex.obj q) → (k ⟶ l)
  /-- The maps are natural. -/
  comp_hom : ∀ {k k' : Fin 3 → SimplexCategory} (v : k' ⟶ k)
    (u : k ⟶ (appendZeroFunctor 2 1).obj p) (w : k ⟶ gridIndex.obj q),
    v ≫ hom k u w = hom k' (v ≫ u) (v ≫ w)

variable {Z m}

/-- The map of corepresented diagrams of a natural way of pairing. -/
def PairedPlace.pairMap (ψ : PairedPlace p q l) (m : ℕ) :
    cellCorep m p ⊗ shape (gridIndex.obj q) ⟶ mapSpace.corep (placeIndex m l) where
  app d :=
    { app := fun n => ↾fun z => (z.1.1, (ψ.hom _ z.1.2.unop z.2).op)
      naturality := fun _ _ _ => rfl }
  naturality d d' g := by
    refine SSet.hom_ext fun n => ?_
    ext z
    exact Prod.ext rfl (Quiver.Hom.unop_inj (ψ.comp_hom g.2.unop z.1.2.unop z.2).symm)

variable (Z m)

variable (p q) in
/-- The cells over a grid as maps out of products of shapes. -/
def cellsOfMaps :
    mapSpace (cellCorep m p ⊗ shape (gridIndex.obj q)) Z ≅ gridCells m Z p q :=
  (gridCellsIso Z m p).app (op q)

/-- **The pullback of the cells of the target** at a place along a pairing into it. -/
def gridPull (ψ : PairedPlace p q l) :
    Z.obj (placeIndex m l) ⟶ (((gridPower Z).obj (op q)).obj (m : SegalGamma)).obj (op p) :=
  (mapSpace.evalCorep (placeIndex m l) Z).inv ≫ mapSpace.precomp (ψ.pairMap m) Z ≫
    (cellsOfMaps Z m p q).hom

/-- The cone of a place, in the order of the cells over the grids. -/
def cellCone (u : l ⟶ (appendZeroFunctor 2 1).obj p) (w : l ⟶ gridIndex.obj q) :
    mapSpace.corep (placeIndex m l) ⟶ cellCorep m p ⊗ shape (gridIndex.obj q) :=
  coneMap m u w ≫ (β_ (cellCorep m p) (gridShape.obj q)).inv

/-- The values of a cell read as a space of maps. -/
theorem gridCellsIso_gridCellValue (u : l ⟶ (appendZeroFunctor 2 1).obj p)
    (w : l ⟶ gridIndex.obj q) :
    (cellsOfMaps Z m p q).hom ≫ gridCellValue Z m u w =
      mapSpace.precomp (cellCone m u w) Z ≫ (mapSpace.evalCorep (placeIndex m l) Z).hom := by
  let e := mapSpace.evalCorep (placeIndex m ((appendZeroFunctor 2 1).obj p))
    (Canon.diagramExp (gridShape.obj q) Z)
  let d := mapSpace.diagramExpIso (gridShape.obj q) (cellCorep m p) Z
  let b := mapSpace.precomp (β_ (cellCorep m p) (gridShape.obj q)).inv Z
  let c := mapSpace.precomp (coneMap m u w) Z
  let r := (mapSpace.evalCorep (placeIndex m l) Z).hom
  have h : (b ≫ d.inv ≫ e.hom) ≫ (e.inv ≫ d.hom ≫ c ≫ r) = (b ≫ c) ≫ r := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
    exact (Category.assoc _ _ _).symm
  refine (congrArg ((cellsOfMaps Z m p q).hom ≫ ·) (gridCellValue_eq Z m u w)).trans
    (h.trans (congrArg (· ≫ r) ?_))
  exact (mapSpace.precomp_comp _ _ Z).symm

/-- **The values of a pulled back cell.** -/
theorem gridPull_gridCellValue (ψ : PairedPlace p q l) {l' : Fin 3 → SimplexCategory}
    (u : l' ⟶ (appendZeroFunctor 2 1).obj p) (w : l' ⟶ gridIndex.obj q) :
    gridPull Z m ψ ≫ gridCellValue Z m u w = Z.map (placeMap m (ψ.hom l' u w)) := by
  have hc : cellCone m u w ≫ ψ.pairMap m = mapSpace.corepMap (placeMap m (ψ.hom l' u w)) := by
    refine NatTrans.ext (funext fun d => SSet.hom_ext fun n => ?_)
    ext x
    exact Prod.ext (Category.id_comp _).symm
      (Quiver.Hom.unop_inj (ψ.comp_hom x.2.unop u w).symm)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (gridCellsIso_gridCellValue Z m u w)).trans
      (Category.assoc _ _ _).symm))).trans ?_)
  rw [← mapSpace.precomp_comp, hc, mapSpace.precomp_corepMap, Iso.inv_hom_id_assoc]

/-- A map out of products of shapes is known on the cones. -/
theorem mapSpace_cone_ext {K : SSet.{0}}
    {f g : K ⟶ mapSpace (cellCorep m p ⊗ shape (gridIndex.obj q)) Z}
    (h : ∀ (l : Fin 3 → SimplexCategory) (u : l ⟶ (appendZeroFunctor 2 1).obj p)
      (w : l ⟶ gridIndex.obj q),
      f ≫ mapSpace.precomp (cellCone m u w) Z = g ≫ mapSpace.precomp (cellCone m u w) Z) :
    f = g := by
  refine SSet.hom_ext fun n => ?_
  ext y
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun n' => ?_)
  ext x
  obtain ⟨⟨⟨γ, u⟩, w⟩, σ⟩ := x
  have h' := congrArg (fun t => ((t.app n y).app d).app n' (((γ, 𝟙 _) :
    placeIndex m d.2.unop ⟶ d), σ)) (h d.2.unop u.unop w)
  have e : ((cellCone m u.unop w).app d).app n' (γ, 𝟙 _) = ((γ, u), w) :=
    Prod.ext (Prod.ext rfl (Category.comp_id u)) (Category.id_comp w)
  exact (congrArg (fun t => ((f.app n y).app d).app n' (t, σ)) e).symm.trans
    (h'.trans (congrArg (fun t => ((g.app n y).app d).app n' (t, σ)) e))

/-- **A cell of a power by a grid is known by its values.** -/
theorem gridCell_ext {K : SSet.{0}}
    {f g : K ⟶ (((gridPower Z).obj (op q)).obj (m : SegalGamma)).obj (op p)}
    (h : ∀ (l : Fin 3 → SimplexCategory) (u : l ⟶ (appendZeroFunctor 2 1).obj p)
      (w : l ⟶ gridIndex.obj q), f ≫ gridCellValue Z m u w = g ≫ gridCellValue Z m u w) :
    f = g := by
  let I := cellsOfMaps Z m p q
  have key : f ≫ I.inv = g ≫ I.inv := mapSpace_cone_ext Z m fun l u w => by
    refine (cancel_mono (mapSpace.evalCorep (placeIndex m l) Z).hom).1 ?_
    have e : ∀ t : K ⟶ (((gridPower Z).obj (op q)).obj (m : SegalGamma)).obj (op p),
        ((t ≫ I.inv) ≫ mapSpace.precomp (cellCone m u w) Z) ≫
          (mapSpace.evalCorep (placeIndex m l) Z).hom = t ≫ gridCellValue Z m u w := fun t =>
      (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (t ≫ ·)
        ((congrArg (I.inv ≫ ·) (gridCellsIso_gridCellValue Z m u w).symm).trans
          (I.inv_hom_id_assoc _))))
    exact (e f).trans ((h l u w).trans (e g).symm)
  exact (cancel_mono I.inv).1 key

variable {p' q' : Fin 2 → SimplexCategory} {l' : Fin 3 → SimplexCategory}

/-- Pulled back cells move with the operators of the index. -/
theorem gridPull_map (g : p' ⟶ p) (ψ : PairedPlace p q l) (ψ' : PairedPlace p' q l')
    (v : l' ⟶ l) (h : ∀ k u w, ψ'.hom k u w ≫ v = ψ.hom k (u ≫ (appendZeroFunctor 2 1).map g) w) :
    gridPull Z m ψ ≫ (((gridPower Z).obj (op q)).obj (m : SegalGamma)).map g.op =
      Z.map (placeMap m v) ≫ gridPull Z m ψ' := by
  refine gridCell_ext Z m fun k u w => ?_
  rw [Category.assoc, Category.assoc, map_gridCellValue, gridPull_gridCellValue,
    gridPull_gridCellValue, ← Z.map_comp]
  exact congrArg Z.map (Prod.ext (Category.id_comp _).symm (congrArg Quiver.Hom.op (h k u w).symm))

/-- Pulled back cells move with the maps of grids. -/
theorem gridPull_gridPower_map (g : q' ⟶ q) (ψ : PairedPlace p q l) (ψ' : PairedPlace p q' l')
    (v : l' ⟶ l) (h : ∀ k u w, ψ'.hom k u w ≫ v = ψ.hom k u (w ≫ gridIndex.map g)) :
    gridPull Z m ψ ≫ (((gridPower Z).map g.op).app (m : SegalGamma)).app (op p) =
      Z.map (placeMap m v) ≫ gridPull Z m ψ' := by
  refine gridCell_ext Z m fun k u w => ?_
  rw [Category.assoc, Category.assoc, gridPower_map_gridCellValue, gridPull_gridCellValue,
    gridPull_gridCellValue, ← Z.map_comp]
  exact congrArg Z.map (Prod.ext (Category.id_comp _).symm (congrArg Quiver.Hom.op (h k u w).symm))

/-- The cells of the target, constant along a grid. -/
def gridConst (q : Fin 2 → SimplexCategory) : firstTwo.obj Z ⟶ (gridPower Z).obj (op q) :=
  (gridPowerZeroIso Z).hom ≫ (gridPower Z).map (toZero q).op

/-- The values of a constant cell are those of the cell. -/
theorem gridConst_gridCellValue (u : l ⟶ (appendZeroFunctor 2 1).obj p)
    (w : l ⟶ gridIndex.obj q) :
    ((gridConst Z q).app (m : SegalGamma)).app (op p) ≫ gridCellValue Z m u w =
      Z.map (placeMap m u) := by
  let W := representables.obj (gridIndex.obj (zeroIndex 2))
  let κ := CobordismLow.Powers.constPow Z W
  have h : ((gridPowerZeroIso Z).hom.app (m : SegalGamma)).app (op p) =
      κ.app (placeIndex m ((appendZeroFunctor 2 1).obj p)) :=
    congrArg (fun t : Z ⟶ _ ↦ t.app (placeIndex m ((appendZeroFunctor 2 1).obj p)))
      (unit_pre_gridShapeZero Z)
  refine (Category.assoc _ _ _).trans ((congrArg₂ (· ≫ ·) h
    (gridPower_map_gridCellValue Z m (toZero q) u w)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (κ.naturality (placeMap m u)).symm).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (Z.map _ ≫ ·) (CobordismLow.Powers.constPow_app_comp_evalPow Z W _ _)).trans
    (Category.comp_id _)

end FusionFieldTheory.CosliceTwo
