import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.GridPower
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.BaseTrack
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.DecalageMap
import Canon.HigherCat.UnderlyingSegal

/-!
# The levels of the two-level lax coslice

Over the grids `(r, s)` the undercategories of the powers by grids are a functor. Two pins turn
it into the levels of the two-level lax coslice: the base is pulled back along the collapse of the
top direction, so that only strict cells of the second direction are left below, and the objects
are pulled back from the point, by `restrictObjects`. At fixed chain length `n` the result is a
bisimplicial space in `(r, s)`: its horizontal edges are the top cells between lax triangles, its
vertical edges the strict cells of the second direction.

## Main definitions

* `FusionFieldTheory.Codiagonal.underFunctor`, `baseFunctor`, `projNat`: undercategories and
  bases, functorial in the target.
* `FusionFieldTheory.CosliceTwo.basePinned Z`: the undercategories over grids with the base
  pinned.
* `FusionFieldTheory.CosliceTwo.levels Z`: the levels, functorial in the chain length.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace FusionFieldTheory.Codiagonal

variable {C C' C'' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The identity gives the identity of the décalage. -/
theorem decalageMap_id (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    decalageMap (𝟙 C) = 𝟙 (decalage C) := by
  have h : ∀ K, cellsOf (𝟙 C) K = 𝟙 (cellsAt C K) := fun K ↦ by
    simp only [cellsOf, CategoryTheory.Functor.map_id, Functor.whiskerLeft_id']
  refine (congrArg Functor.curry.map (NatTrans.ext (funext fun d ↦ ?_))).trans
    (Functor.curry.map_id _)
  refine (hoPullback.map_congr (NatTrans.congr_app (decalageLeg_cellsOf (𝟙 C)) d)
    (NatTrans.congr_app (unitLeg_cellsOf (𝟙 C)) d)
    (α' := 𝟙 _) (β' := 𝟙 _) (γ' := 𝟙 _) ?_ ?_ ?_).trans (hoPullback.map_id _ _)
  · exact congrArg (fun t ↦ t.app d) (h shiftLevels)
  · rw [h rowLevels]
    exact id_tensorHom_id _ _
  · rw [h (𝟭 _), h colLevels]
    exact id_tensorHom_id _ _

/-- Maps of décalages compose. -/
theorem decalageMap_comp (F : C ⟶ C') (F' : C' ⟶ C'') :
    decalageMap (F ≫ F') = decalageMap F ≫ decalageMap F' := by
  refine (congrArg Functor.curry.map ?_).trans (Functor.curry.map_comp _ _)
  refine Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm
  have h : ∀ K, cellsOf (F ≫ F') K = cellsOf F K ≫ cellsOf F' K := fun K ↦ by
    simp only [cellsOf, CategoryTheory.Functor.map_comp, Functor.whiskerLeft_comp]
  refine hoPullbackFunctor.map_congr _ _ (h _) ?_ ?_
  · refine NatTrans.ext (funext fun d ↦ ?_)
    rw [pairOf, h rowLevels]
    exact (tensorHom_comp_tensorHom _ _ _ _).symm
  · refine NatTrans.ext (funext fun d ↦ ?_)
    rw [pairOf, h (𝟭 _), h colLevels]
    exact (tensorHom_comp_tensorHom _ _ _ _).symm

/-- A functor to simplicial spaces, constant in a second direction, functorially. -/
def constantColumnsFunctor :
    (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :=
  (Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringLeft _ _ _).obj (initFunctor 1).op)

/-- The first rows, functorially. -/
def rowCellsFunctor :
    (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) :=
  (Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringLeft _ _ _).obj rowPlace.op)

/-- The projections of the décalages to the first rows are natural. -/
theorem decalageMap_decalageProj (F : C ⟶ C') :
    decalageMap F ≫ decalageProj C' =
      decalageProj C ≫ constantColumnsFunctor.map (rowCellsFunctor.map F) := by
  refine NatTrans.ext (funext fun r ↦ NatTrans.ext (funext fun q ↦ ?_))
  change (hoPullbackFunctor.map _ _ _ (decalageLeg_cellsOf F) (unitLeg_cellsOf F)).app (r, q) ≫
      ((hoPullback.snd _ _ ≫ fst _ _) ≫ 𝟙 _) =
    ((hoPullback.snd _ _ ≫ fst _ _) ≫ 𝟙 _) ≫ (F.app r).app (op (rowLevels.obj q.unop))
  refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans (Eq.trans ?_
    (congrArg (· ≫ _) (Category.comp_id _)).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.map_snd _ _ _
    (NatTrans.congr_app (decalageLeg_cellsOf F) (r, q))
    (NatTrans.congr_app (unitLeg_cellsOf F) (r, q)))).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tensorHom_fst _ _)).trans
      (Category.assoc _ _ _).symm)))

/-- The total simplicial space, functorially. -/
def totalFunctor :
    (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) where
  obj := obj
  map := map
  map_id := CircleValue.codiagonalMap_id
  map_comp := CircleValue.codiagonalMap_comp

/-- The undercategory, functorially in the target. -/
def underFunctor :
    (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) where
  obj C := obj (decalage C)
  map F := map (decalageMap F)
  map_id C := by rw [decalageMap_id]; exact CircleValue.codiagonalMap_id _
  map_comp F F' := by rw [decalageMap_comp]; exact CircleValue.codiagonalMap_comp _ _

/-- The base of the undercategory, functorially in the target. -/
def baseFunctor :
    (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) :=
  rowCellsFunctor ⋙ constantColumnsFunctor ⋙ totalFunctor

/-- The projection of the undercategory to the base, naturally in the target. -/
def projNat : underFunctor ⟶ baseFunctor where
  app := proj
  naturality _ _ F :=
    (CircleValue.codiagonalMap_comp _ _).symm.trans
      ((congrArg map (decalageMap_decalageProj F)).trans (CircleValue.codiagonalMap_comp _ _))

/-- The collapse of the rectangle onto its first column. -/
def colCollapse : 𝟭 (Fin 2 → SimplexCategory) ⟶ colLevels where
  app q :=
    Fin.cons (α := fun i : Fin 2 ↦ q i ⟶ colLevels.obj q i)
      (SimplexCategory.const (q 0) ⦋0⦌ 0)
      (Fin.cons (α := fun i : Fin 1 ↦ q i.succ ⟶ colLevels.obj q i.succ) (𝟙 (q 1))
        fun i ↦ i.elim0)
  naturality q q' u := by
    funext i; fin_cases i
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _))
    · exact (Category.comp_id (u 1)).trans (Category.id_comp (u 1)).symm

end FusionFieldTheory.Codiagonal

namespace FusionFieldTheory.CosliceTwo

open Codiagonal (colLevels colCollapse)

/-- Diagrams of simplicial spaces over grids, as simplicial objects in bisimplicial spaces. -/
def byLength :
    ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)) ⥤
      (SegalGamma ⥤ SimplicialObject (NUpleSimplicialSpace.{0} 2)) :=
  flipFunctor _ _ _ ⋙ (Functor.whiskeringRight _ _ _).obj
    ((Functor.whiskeringRight _ _ _).obj
      ((Functor.whiskeringLeft _ _ _).obj Codiagonal.lineFunctor.op) ⋙ flipFunctor _ _ _)

/-- All three arguments at once. -/
def asCells : (SegalGamma ⥤ SimplicialObject (NUpleSimplicialSpace.{0} 2)) ⥤
    ((SegalGamma × SimplexCategoryᵒᵖ) × (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :=
  Functor.uncurry ⋙ Functor.uncurry

variable (Z : Canon.GammaSpace.{0} 3)

/-- The undercategories over grids. -/
abbrev gridUnder : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) :=
  gridPower Z ⋙ Codiagonal.underFunctor

/-- The bases over grids. -/
abbrev gridBase : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) :=
  gridPower Z ⋙ Codiagonal.baseFunctor

/-- The projection over grids. -/
abbrev gridProj : gridUnder Z ⟶ gridBase Z :=
  Functor.whiskerLeft (gridPower Z) Codiagonal.projNat

/-- The bases over the strict grids, into the bases over all grids. -/
abbrev strictBase : colLevels.op ⋙ gridBase Z ⟶ gridBase Z :=
  Functor.whiskerRight (NatTrans.op colCollapse) (gridBase Z)

/-- The undercategories over grids with the base pulled back from the strict grids. -/
def basePinned : SegalGamma ⥤ SimplicialObject (NUpleSimplicialSpace.{0} 2) :=
  Functor.curry.obj (Functor.curry.obj (hoPullbackFunctor
    ((byLength ⋙ asCells).map (gridProj Z)) ((byLength ⋙ asCells).map (strictBase Z))))

/-- **The levels of the two-level lax coslice**: base and objects pinned. -/
def levels : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :=
  (basePinned Z ⋙ restrictObjects 2).flip

end FusionFieldTheory.CosliceTwo
