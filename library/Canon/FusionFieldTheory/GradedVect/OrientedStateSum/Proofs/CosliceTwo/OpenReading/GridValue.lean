/-
The cells of the target in a cell of a power by a grid.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Forget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LabelFamilies

/-!
# Values of grids

A cell of the power of the target by a grid gives a cell of the target at every place which maps
into the indices of the cell and into the grid. The values commute with the operators of the
target, of the powers and of the grids.  The cells of the target with a fixed number of steps in
the first direction form a fibrant diagram over pairs of numbers of steps of the third and the
second direction, and jointly a fibrant family over the labels.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.gridCellValue`: the value at a place.
* `FusionFieldTheory.CosliceTwo.stepCells`: the cells with fixed steps in the first direction.
* `FusionFieldTheory.CosliceTwo.stepFamily`: the same over all labels.
* `FusionFieldTheory.CosliceTwo.isFibrantFamily_stepFamily`: **they are fibrant jointly.**
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory.CosliceTwo

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The index of the target at a label and a place. -/
abbrev placeIndex (l : Fin 3 → SimplexCategory) : Canon.SegalGamma × (Canon.MultiSimplex 3)ᵒᵖ :=
  (HigherCat.Bridge.toCanonGamma.obj (m : SegalGamma), op l)

/-- A map of places, at a label. -/
abbrev placeMap {l l' : Fin 3 → SimplexCategory} (v : l ⟶ l') :
    placeIndex m l' ⟶ placeIndex m l :=
  (𝟙 _, v.op)

variable {q q' p p' : Fin 2 → SimplexCategory} {l l' : Fin 3 → SimplexCategory}

/-- **The value of a cell of a power by a grid** at a place over its index and over the grid. -/
def gridCellValue (u : l ⟶ (appendZeroFunctor 2 1).obj p) (w : l ⟶ gridIndex.obj q) :
    (((gridPower Z).obj (op q)).obj (m : SegalGamma)).obj (op p) ⟶ Z.obj (placeIndex m l) :=
  (CobordismLow.Powers.cotensor Z (representables.obj (gridIndex.obj q))).map (placeMap m u) ≫
    CobordismLow.Powers.evalPow Z _ (placeIndex m l) w

/-- Values commute with the operators of the target. -/
theorem gridCellValue_map (u : l ⟶ (appendZeroFunctor 2 1).obj p) (w : l ⟶ gridIndex.obj q)
    (v : l' ⟶ l) :
    gridCellValue Z m u w ≫ Z.map (placeMap m v) = gridCellValue Z m (v ≫ u) (v ≫ w) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (CobordismLow.Powers.map_comp_evalPow Z (W := representables.obj (gridIndex.obj q))
      (placeMap m v) (w := w) (w' := v ≫ w) rfl).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))
  exact ((CobordismLow.Powers.cotensor Z (representables.obj (gridIndex.obj q))).map_comp _
    _).symm.trans (congrArg _ (Prod.ext (Category.comp_id _) rfl))

/-- Values commute with the operators of the powers. -/
theorem map_gridCellValue (g : p ⟶ p') (u : l ⟶ (appendZeroFunctor 2 1).obj p)
    (w : l ⟶ gridIndex.obj q) :
    (((gridPower Z).obj (op q)).obj (m : SegalGamma)).map g.op ≫ gridCellValue Z m u w =
      gridCellValue Z m (u ≫ (appendZeroFunctor 2 1).map g) w := by
  let P := CobordismLow.Powers.cotensor Z (representables.obj (gridIndex.obj q))
  have h : (((gridPower Z).obj (op q)).obj (m : SegalGamma)).map g.op =
      P.map (placeMap m ((appendZeroFunctor 2 1).map g)) := rfl
  refine (congrArg (· ≫ gridCellValue Z m u w) h).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) ((P.map_comp _ _).symm.trans (congrArg P.map ?_))))
  exact Prod.ext (Category.comp_id _) rfl

/-- Values commute with the maps of grids. -/
theorem gridPower_map_gridCellValue (h : q ⟶ q') (u : l ⟶ (appendZeroFunctor 2 1).obj p)
    (w : l ⟶ gridIndex.obj q) :
    (((gridPower Z).map h.op).app (m : SegalGamma)).app (op p) ≫ gridCellValue Z m u w =
      gridCellValue Z m u (w ≫ gridIndex.map h) := by
  let π := (MonoidalClosed.pre (Functor.whiskerLeft (CategoryTheory.Prod.snd _ _)
    (representables.map (gridIndex.map h)) : Canon.GammaSpace.constantLevels
      (representables.obj (gridIndex.obj q)) ⟶ Canon.GammaSpace.constantLevels
        (representables.obj (gridIndex.obj q')))).app Z
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (π.naturality (placeMap m u)).symm).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pre_comp_evalPow Z (representables.map (gridIndex.map h))
        (placeIndex m l) w))))

/-- Values commute with the maps of labels. -/
theorem map_label_gridCellValue {r r' : SegalGamma} (f : r ⟶ r')
    (u : l ⟶ (appendZeroFunctor 2 1).obj p) (w : l ⟶ gridIndex.obj q) :
    (((gridPower Z).obj (op q)).map f).app (op p) ≫ gridCellValue Z r' u w =
      gridCellValue Z r u w ≫ Z.map ((HigherCat.Bridge.toCanonGamma.map f, 𝟙 (op l))) := by
  let P := CobordismLow.Powers.cotensor Z (representables.obj (gridIndex.obj q))
  let v : placeIndex r l ⟶ placeIndex r' l := (HigherCat.Bridge.toCanonGamma.map f, 𝟙 _)
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans
    (Category.assoc _ _ _))).trans ((congrArg (P.map (placeMap r u) ≫ ·)
      (CobordismLow.Powers.map_comp_evalPow Z v (W := representables.obj (gridIndex.obj q))
        (w := w) (w' := w)
        ((Category.id_comp w : 𝟙 _ ≫ w = w)))).trans (Category.assoc _ _ _).symm)
  refine (P.map_comp _ _).symm.trans ((congrArg P.map ?_).trans (P.map_comp _ _))
  exact Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The place with `a` steps in the first direction and `q 1`, `q 0` in the other two. -/
def stepPlace (a : SimplexCategory) : (Fin 2 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory) :=
  Functor.pi' ![(Functor.const _).obj a, Pi.eval _ 1, Pi.eval _ 0]

/-- The cells of the target with `a` steps in the first direction, over pairs of numbers of
steps of the third and the second direction. -/
def stepCells (a : SimplexCategory) : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  (stepPlace a).op ⋙ Prod.sectR (C := Canon.SegalGamma)
    (HigherCat.Bridge.toCanonGamma.obj (m : SegalGamma)) _ ⋙ Z

/-- The cells with fixed steps in the first direction, as a family over the labels. -/
def stepFamily (a : SimplexCategory) :
    SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj r := stepCells Z r a
  map f :=
    { app := fun q ↦ Z.map ((HigherCat.Bridge.toCanonGamma.map f,
        𝟙 (op ((stepPlace a).obj q.unop))))
      naturality := fun q q' u ↦ by
        refine (Z.map_comp _ _).symm.trans ((congrArg Z.map ?_).trans (Z.map_comp _ _))
        exact Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm) }
  map_id r := NatTrans.ext (funext fun q ↦ (congrArg Z.map
    (Prod.ext (HigherCat.Bridge.toCanonGamma.map_id r) rfl)).trans (Z.map_id _))
  map_comp f g := NatTrans.ext (funext fun q ↦ (congrArg Z.map
    (Prod.ext (HigherCat.Bridge.toCanonGamma.map_comp f g) (Category.id_comp _).symm)).trans
      (Z.map_comp _ _))

/-- The indices of the target, the steps in the first direction first. -/
def stepEquivalence :
    SimplexCategoryᵒᵖ × (SegalGamma × (Fin 2 → SimplexCategory)ᵒᵖ) ≌
      CobordismLow.Powers.Index 3 :=
  CategoryTheory.Equivalence.mk
    { obj := fun p ↦ (p.2.1, op ((stepPlace p.1.unop).obj p.2.2.unop))
      map := fun u ↦ (u.2.1, Quiver.Hom.op (show _ ⟶ _ from fun i ↦ match i with
        | 0 => u.1.unop
        | 1 => u.2.2.unop 1
        | 2 => u.2.2.unop 0))
      map_id := fun p ↦ Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl))
      map_comp := fun u v ↦
        Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl)) }
    { obj := fun d ↦ (op (d.2.unop 0), (d.1, op (Codiagonal.pairIndex (d.2.unop 2) (d.2.unop 1))))
      map := fun v ↦ ((v.2.unop 0).op, (v.1, (Codiagonal.pairHom (v.2.unop 2) (v.2.unop 1)).op))
      map_id := fun d ↦ Prod.ext rfl (Prod.ext rfl
        (Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl)))
      map_comp := fun v w ↦ Prod.ext rfl (Prod.ext rfl
        (Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl))) }
    (NatIso.ofComponents (fun p ↦ Iso.prod (Iso.refl _) (Iso.prod (Iso.refl _)
      (Iso.op (Pi.isoMk fun i ↦ match i with
        | 0 => Iso.refl _
        | 1 => Iso.refl _)))) fun u ↦ Prod.ext ((Category.comp_id _).trans
      (Category.id_comp _).symm) (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        (Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl))))
    (NatIso.ofComponents (fun d ↦ Iso.prod (Iso.refl _) (Iso.op (Pi.isoMk fun i ↦ match i with
      | 0 => Iso.refl _
      | 1 => Iso.refl _
      | 2 => Iso.refl _))) fun v ↦ Prod.ext ((Category.comp_id _).trans
        (Category.id_comp _).symm) (Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl)))

variable {Z}

/-- The cells with fixed steps in the first direction of a fibrant target form a fibrant family. -/
theorem isFibrantFamily_stepFamily (hZ' : Canon.IsInjectivelyFibrant Z) (a : SimplexCategory) :
    IsFibrantFamily (stepFamily Z a) := by
  refine (((hZ'.comp_equivalence (CobordismLow.Powers.indexEquivalence 3)).comp_equivalence
    stepEquivalence).sectR (op a)).of_diagramIso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {p p'} u ↦ ?_)
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  refine Eq.trans (congrArg Z.map ?_) (Z.map_comp _ _)
  refine Prod.ext (Category.comp_id _).symm (Eq.trans ?_ (Category.id_comp _).symm)
  exact Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl)

/-- The cells with fixed steps in the first direction of a fibrant target are fibrant. -/
theorem isInjectivelyFibrant_stepCells (hZ' : Canon.IsInjectivelyFibrant Z) (a : SimplexCategory) :
    Canon.IsInjectivelyFibrant (stepCells Z m a) :=
  (isFibrantFamily_stepFamily hZ' a).obj (m : SegalGamma)

end FusionFieldTheory.CosliceTwo
