/-
The values of the squares of the levels in the cells closed in the first direction.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RowPoints
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RelativePaths
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.StartValues
import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.UnderlyingSegalTwo
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointInvariance

/-!
# Squares closed in the first direction

The ends in the first direction of a square of a vertical edge are, by the paths of the décalage,
joined to values which do not see the chain: the start to the unit and the end to the row of the
square. So, on the arrows with both ends at one point, the squares with a point as last side lift
to the cells closed at the ends of that point, the last side to the point with constant paths,
all naturally in the label when the point is the value of an object from the label zero.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.closedSteps`: **the cells closed at the ends of a point.**
* `FusionFieldTheory.CosliceTwo.isChainFree_squareValue`: the ends do not see the chain.
* `FusionFieldTheory.CosliceTwo.MovesAtStart`: first sides move with the grid.
* `FusionFieldTheory.CosliceTwo.closedFamily`: the closed cells over all labels.
* `FusionFieldTheory.CosliceTwo.exists_closedValues`: **the squares in the closed cells.**
* `FusionFieldTheory.CosliceTwo.isSegalSpace_stepSpace_closedSteps`: the rows and the columns.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd toUnit)
open FusionFieldTheory.Codiagonal (colLevels shiftLevels pairIndex pairHom)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

section Cross

variable {A A' B B' Y Y' : SSet.{0}} {W : SSet.{0}}

/-- Two maps on the factors of a product, the second first. -/
def crossPair (a : B ⟶ Y) (b : A ⟶ Y) : A ⊗ B ⟶ Y ⊗ Y :=
  lift (snd A B ≫ a) (fst A B ≫ b)

/-- A pair followed by the crossed pair. -/
theorem lift_crossPair (x : W ⟶ A) (y : W ⟶ B) (a : B ⟶ Y) (b : A ⟶ Y) :
    lift x y ≫ crossPair a b = lift (y ≫ a) (x ≫ b) := by
  simp [crossPair]

/-- Maps of the factors followed by the crossed pair. -/
theorem tensorHom_crossPair (f : A' ⟶ A) (g : B' ⟶ B) (a : B ⟶ Y) (b : A ⟶ Y) :
    (f ⊗ₘ g) ≫ crossPair a b = crossPair (g ≫ a) (f ≫ b) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [crossPair]

/-- The crossed pair followed by one map on both factors. -/
theorem crossPair_tensorHom (a : B ⟶ Y) (b : A ⟶ Y) (h : Y ⟶ Y') :
    crossPair a b ≫ (h ⊗ₘ h) = crossPair (a ≫ h) (b ≫ h) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [crossPair]

end Cross

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- A vertex in the first direction, on places. -/
def endPlace (e : Fin 2) (q : Fin 2 → SimplexCategory) :
    (stepPlace ⦋0⦌).obj q ⟶ (stepPlace ⦋1⦌).obj q := fun i ↦ match i with
  | 0 => SimplexCategory.const ⦋0⦌ ⦋1⦌ e
  | 1 => 𝟙 (q 1)
  | 2 => 𝟙 (q 0)

/-- An end in the first direction of the cells with one step there. -/
def endCells (e : Fin 2) : stepCells Z m ⦋1⦌ ⟶ stepCells Z m ⦋0⦌ where
  app q := Z.map (placeMap m (endPlace e q.unop))
  naturality q q' u := by
    refine (Z.map_comp _ _).symm.trans ((congrArg Z.map ?_).trans (Z.map_comp _ _))
    refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- Both ends in the first direction. -/
def stepEnds : stepCells Z m ⦋1⦌ ⟶ stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌ :=
  lift (endCells Z m 0) (endCells Z m 1)

/-- The place of a side at a chain. -/
def sideChain (p q : Fin 2 → SimplexCategory) (c : q 1 ⟶ p 1) :
    (stepPlace ⦋0⦌).obj q ⟶ (appendZeroFunctor 2 1).obj p := fun i ↦ match i with
  | 0 => SimplexCategory.const ⦋0⦌ (p 0) 0
  | 1 => c
  | 2 => SimplexCategory.const (q 0) ⦋0⦌ 0

/-- The value of a cell of a power by a grid on a side at a chain. -/
def sideCell (p : Fin 2 → SimplexCategory) (q : (Fin 2 → SimplexCategory)ᵒᵖ)
    (c : q.unop 1 ⟶ p 1) :
    (((gridPower Z).obj q).obj (m : SegalGamma)).obj (op p) ⟶ (stepCells Z m ⦋0⦌).obj q :=
  gridCellValue Z m (sideChain p q.unop c) (generalPlace ⦋0⦌ q.unop)

/-- The values of sides are natural in the grid. -/
theorem map_sideCell (p : Fin 2 → SimplexCategory) {q q' : (Fin 2 → SimplexCategory)ᵒᵖ}
    (u : q ⟶ q') (c : q.unop 1 ⟶ p 1) :
    (((gridPower Z).map u).app (m : SegalGamma)).app (op p) ≫
        sideCell Z m p q' (u.unop 1 ≫ c) =
      sideCell Z m p q c ≫ (stepCells Z m ⦋0⦌).map u := by
  have hu : (stepPlace ⦋0⦌).map u.unop ≫ sideChain p q.unop c =
      sideChain p q'.unop (u.unop 1 ≫ c) := by
    funext i; fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  have hw : (stepPlace ⦋0⦌).map u.unop ≫ generalPlace ⦋0⦌ q.unop =
      generalPlace ⦋0⦌ q'.unop ≫ gridIndex.map u.unop := by
    funext i; fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  exact (gridPower_map_gridCellValue Z m u.unop (sideChain p q'.unop (u.unop 1 ≫ c))
    (generalPlace ⦋0⦌ q'.unop)).trans ((congrArg₂ (gridCellValue Z m) hu hw).symm.trans
      (gridCellValue_map Z m (sideChain p q.unop c) (generalPlace ⦋0⦌ q.unop)
        ((stepPlace ⦋0⦌).map u.unop)).symm)

/-- The start and the end of a pair of a cell and its first column, read at a chain. -/
def pairValue (q : (Fin 2 → SimplexCategory)ᵒᵖ) (c : q.unop 1 ⟶ ⦋1⦌) :
    (Codiagonal.cellsAt ((gridPower Z).obj q) (𝟭 _) ⊗
        Codiagonal.cellsAt ((gridPower Z).obj q) colLevels).obj
      ((m : SegalGamma), op (sidePlace ⦋1⦌)) ⟶
      (stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌).obj q :=
  crossPair (sideCell Z m (colLevels.obj (sidePlace ⦋1⦌)) q c) (sideCell Z m (sidePlace ⦋1⦌) q c)

/-- The path of a cell of a décalage read at a chain. -/
def endPath (q : (Fin 2 → SimplexCategory)ᵒᵖ) (c : q.unop 1 ⟶ ⦋1⦌) :
    (gridDecalage Z m (sidePlace ⦋1⦌)).obj q ⟶
      (Canon.pathDiagram (stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌)).obj q :=
  hoPullback.path ((Codiagonal.decalageLeg ((gridPower Z).obj q)).app _)
      ((Codiagonal.unitLeg ((gridPower Z).obj q)).app _) ≫
    (ihom Δ[1]).map (pairValue Z m q c)

/-- The paths read at chains are natural in the grid. -/
theorem map_endPath {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q') (c : q.unop 1 ⟶ ⦋1⦌) :
    (gridDecalage Z m (sidePlace ⦋1⦌)).map u ≫ endPath Z m q' (u.unop 1 ≫ c) =
      endPath Z m q c ≫
        (Canon.pathDiagram (stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌)).map u := by
  let t : (gridPower Z).obj q ⟶ (gridPower Z).obj q' := (gridPower Z).map u
  let d : CobordismLow.Local.Index 2 := ((m : SegalGamma), op (sidePlace ⦋1⦌))
  let g : (Codiagonal.cellsAt ((gridPower Z).obj q) (𝟭 _) ⊗
      Codiagonal.cellsAt ((gridPower Z).obj q) colLevels).obj d ⟶
      (Codiagonal.cellsAt ((gridPower Z).obj q') (𝟭 _) ⊗
        Codiagonal.cellsAt ((gridPower Z).obj q') colLevels).obj d :=
    (t.app (m : SegalGamma)).app (op (sidePlace ⦋1⦌)) ⊗ₘ
      (t.app (m : SegalGamma)).app (op (colLevels.obj (sidePlace ⦋1⦌)))
  have hg : g ≫ pairValue Z m q' (u.unop 1 ≫ c) =
      pairValue Z m q c ≫ (stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌).map u :=
    (tensorHom_crossPair _ _ _ _).trans ((congrArg₂ crossPair
      (map_sideCell Z m (colLevels.obj (sidePlace ⦋1⦌)) u c)
      (map_sideCell Z m (sidePlace ⦋1⦌) u c)).trans
        (crossPair_tensorHom _ _ ((stepCells Z m ⦋0⦌).map u)).symm)
  have hp : (gridDecalage Z m (sidePlace ⦋1⦌)).map u ≫
      hoPullback.path ((Codiagonal.decalageLeg ((gridPower Z).obj q')).app d)
        ((Codiagonal.unitLeg ((gridPower Z).obj q')).app d) =
      hoPullback.path ((Codiagonal.decalageLeg ((gridPower Z).obj q)).app d)
        ((Codiagonal.unitLeg ((gridPower Z).obj q)).app d) ≫ (ihom Δ[1]).map g :=
    hoPullback.map_path _ _ _ (NatTrans.congr_app (Codiagonal.decalageLeg_cellsOf t) d)
      (NatTrans.congr_app (Codiagonal.unitLeg_cellsOf t) d)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp).trans
    ((Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)))
  exact ((ihom Δ[1]).map_comp _ _).symm.trans
    ((congrArg (ihom Δ[1]).map hg).trans ((ihom Δ[1]).map_comp _ _))

/-- The ends of the path at a chain. -/
theorem endPath_eval (e : Fin 2) (q : (Fin 2 → SimplexCategory)ᵒᵖ) (c : q.unop 1 ⟶ ⦋1⦌) :
    endPath Z m q c ≫ (Canon.pathDiagram.eval _ e).app q =
      hoPullback.path ((Codiagonal.decalageLeg ((gridPower Z).obj q)).app _)
          ((Codiagonal.unitLeg ((gridPower Z).obj q)).app _) ≫
        pathSpace.ev _ e ≫ pairValue Z m q c :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (Canon.ihom_map_evalVertex (pairValue Z m q c) (SSet.stdSimplex.obj₀Equiv.symm e)))

/-- A vertex of a shifted cell read at a chain is a side read at that chain. -/
theorem shift_sideCell (q : (Fin 2 → SimplexCategory)ᵒᵖ) (c : q.unop 1 ⟶ ⦋1⦌)
    {p : Fin 2 → SimplexCategory} (g : p ⟶ shiftLevels.obj (sidePlace ⦋1⦌))
    (c' : q.unop 1 ⟶ p 1) (e : Fin 2)
    (h : sideChain p q.unop c' ≫ (appendZeroFunctor 2 1).map g =
      endPlace e q.unop ≫ chainPlace (p := sidePlace ⦋1⦌) (𝟙 ⦋1⦌) q.unop c) :
    (((gridPower Z).obj q).obj (m : SegalGamma)).map g.op ≫ sideCell Z m p q c' =
      gridCellValue Z m (chainPlace (p := sidePlace ⦋1⦌) (𝟙 ⦋1⦌) q.unop c)
        (generalPlace ⦋1⦌ q.unop) ≫ (endCells Z m e).app q := by
  refine (map_gridCellValue Z m g _ _).trans (Eq.trans ?_ (gridCellValue_map Z m _ _ _).symm)
  refine congrArg₂ (gridCellValue Z m) h (funext fun i ↦ ?_)
  fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- The maps of cells of a map of places. -/
theorem cellsMap_app (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ)
    {K K' : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory)} (τ : K ⟶ K')
    (p : Fin 2 → SimplexCategory) :
    (Codiagonal.cellsMap C τ).app ((r : SegalGamma), op p) =
      (C.obj (r : SegalGamma)).map (τ.app p).op :=
  (congrArg (fun t ↦ NatTrans.app t (op (K'.obj p)) ≫ (C.obj (r : SegalGamma)).map (τ.app p).op)
    (C.map_id (r : SegalGamma))).trans (Category.id_comp _)

/-- The ends of the shifted cell read at a chain are those of the square. -/
theorem decalageLeg_pairValue (q : (Fin 2 → SimplexCategory)ᵒᵖ) (c : q.unop 1 ⟶ ⦋1⦌) :
    (Codiagonal.decalageLeg ((gridPower Z).obj q)).app
        ((m : SegalGamma), op (sidePlace ⦋1⦌)) ≫ pairValue Z m q c =
      gridCellValue Z m (chainPlace (p := sidePlace ⦋1⦌) (𝟙 ⦋1⦌) q.unop c)
        (generalPlace ⦋1⦌ q.unop) ≫ (stepEnds Z m).app q := by
  let d : CobordismLow.Local.Index 2 := ((m : SegalGamma), op (sidePlace ⦋1⦌))
  let C := (gridPower Z).obj q
  let p := sidePlace ⦋1⦌
  have g₀ : (Codiagonal.cellsMap C Codiagonal.shiftHead).app d =
      (C.obj (m : SegalGamma)).map (Codiagonal.shiftHead.app p).op :=
    cellsMap_app C m Codiagonal.shiftHead p
  have u₀ : sideChain (colLevels.obj p) q.unop c ≫
      (appendZeroFunctor 2 1).map (Codiagonal.shiftHead.app p) =
      endPlace 0 q.unop ≫ chainPlace (p := p) (𝟙 ⦋1⦌) q.unop c := by
    funext i; fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  have h₁ := shift_sideCell Z m q c (p := colLevels.obj p) (Codiagonal.shiftHead.app p) c 0 u₀
  have g₁ : (Codiagonal.cellsMap C Codiagonal.shiftTail).app d =
      (C.obj (m : SegalGamma)).map (Codiagonal.shiftTail.app p).op :=
    cellsMap_app C m Codiagonal.shiftTail p
  have u₁ : sideChain p q.unop c ≫ (appendZeroFunctor 2 1).map (Codiagonal.shiftTail.app p) =
      endPlace 1 q.unop ≫ chainPlace (p := p) (𝟙 ⦋1⦌) q.unop c := by
    funext i; fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  have h₂ := shift_sideCell Z m q c (p := p) (Codiagonal.shiftTail.app p) c 1 u₁
  refine (lift_crossPair ((Codiagonal.cellsMap C Codiagonal.shiftTail).app d)
    ((Codiagonal.cellsMap C Codiagonal.shiftHead).app d)
    (sideCell Z m (colLevels.obj p) q c) (sideCell Z m p q c)).trans ?_
  rw [g₀, g₁]
  exact (congrArg₂ lift h₁ h₂).trans (CartesianMonoidalCategory.comp_lift _ _ _).symm

/-- The end of the path does not see the chain. -/
theorem endPath_end (q : (Fin 2 → SimplexCategory)ᵒᵖ) (c c' : q.unop 1 ⟶ ⦋1⦌) :
    endPath Z m q c ≫ (Canon.pathDiagram.eval _ 1).app q =
      endPath Z m q c' ≫ (Canon.pathDiagram.eval _ 1).app q := by
  have h : ∀ c : q.unop 1 ⟶ ⦋1⦌, endPath Z m q c ≫ (Canon.pathDiagram.eval _ 1).app q =
      hoPullback.snd _ _ ≫
        ((Codiagonal.unitLeg ((gridPower Z).obj q)).app _ ≫ pairValue Z m q c) := fun c ↦
    (endPath_eval Z m 1 q c).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hoPullback.condition₁ _ _).symm).trans (Category.assoc _ _ _)))
  refine (h c).trans (Eq.trans ?_ (h c').symm)
  refine congrArg (_ ≫ ·) ((tensorHom_crossPair _ _ _ _).trans (Eq.trans (congrArg₂ crossPair ?_ ?_)
    (tensorHom_crossPair _ _ _ _).symm))
  · refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
    refine (map_gridCellValue Z m _ _ _).trans (Eq.trans (congrArg (gridCellValue Z m · _) ?_)
      (map_gridCellValue Z m _ _ _).symm)
    funext i; fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _
  · refine (congrArg (· ≫ _) (cellsMap_app _ m Codiagonal.rowCollapse _)).trans
      (Eq.trans ?_ (congrArg (· ≫ _) (cellsMap_app _ m Codiagonal.rowCollapse _)).symm)
    refine (map_gridCellValue Z m _ _ _).trans (Eq.trans (congrArg (gridCellValue Z m · _) ?_)
      (map_gridCellValue Z m _ _ _).symm)
    funext i; fin_cases i
    · rfl
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
    · rfl

/-- Both ends in the first direction, over all labels. -/
def stepEndsFamily : stepFamily Z ⦋1⦌ ⟶ stepFamily Z ⦋0⦌ ⊗ stepFamily Z ⦋0⦌ where
  app r := stepEnds Z r
  naturality r r' f := by
    have h : ∀ e, (stepFamily Z ⦋1⦌).map f ≫ endCells Z r' e =
        endCells Z r e ≫ (stepFamily Z ⦋0⦌).map f := fun e ↦
      NatTrans.ext (funext fun q ↦ (Z.map_comp _ _).symm.trans ((congrArg Z.map
        (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((Category.id_comp _).trans (Category.comp_id _).symm))).trans (Z.map_comp _ _)))
    refine (CartesianMonoidalCategory.comp_lift _ _ _).trans ?_
    rw [h, h]
    exact (CartesianMonoidalCategory.lift_map _ _ _ _).symm

/-- The paths read at chains are natural in the label. -/
theorem map_label_endPath {r r' : SegalGamma} (f : r ⟶ r') (q : (Fin 2 → SimplexCategory)ᵒᵖ)
    (c : q.unop 1 ⟶ ⦋1⦌) :
    ((gridDecalageFamily Z (sidePlace ⦋1⦌)).map f).app q ≫ endPath Z r' q c =
      endPath Z r q c ≫
        ((pathFamily (stepFamily Z ⦋0⦌ ⊗ stepFamily Z ⦋0⦌)).map f).app q := by
  let p := sidePlace ⦋1⦌
  let C := (gridPower Z).obj q
  let v : CobordismLow.Local.Index.mk r p ⟶ CobordismLow.Local.Index.mk r' p := (f, 𝟙 _)
  let M := (Codiagonal.cellsAt C (𝟭 _) ⊗ Codiagonal.cellsAt C colLevels).map v
  have hs : ∀ p (c : q.unop 1 ⟶ p 1), (C.map f).app (op p) ≫ sideCell Z r' p q c =
      sideCell Z r p q c ≫ ((stepFamily Z ⦋0⦌).map f).app q :=
    fun p c ↦ map_label_gridCellValue Z f (sideChain p q.unop c) (generalPlace ⦋0⦌ q.unop)
  have hg : M ≫ pairValue Z r' q c =
      pairValue Z r q c ≫ ((stepFamily Z ⦋0⦌ ⊗ stepFamily Z ⦋0⦌).map f).app q :=
    (tensorHom_crossPair _ _ _ _).trans ((congrArg₂ crossPair
      ((congrArg (· ≫ _) (cellsAt_map_label C colLevels f p)).trans (hs (colLevels.obj p) c))
      ((congrArg (· ≫ _) (cellsAt_map_label C (𝟭 _) f p)).trans (hs p c))).trans
        (crossPair_tensorHom _ _ (((stepFamily Z ⦋0⦌).map f).app q)).symm)
  have hp : ((gridDecalageFamily Z p).map f).app q ≫
      hoPullback.path ((Codiagonal.decalageLeg C).app _) ((Codiagonal.unitLeg C).app _) =
      hoPullback.path ((Codiagonal.decalageLeg C).app _) ((Codiagonal.unitLeg C).app _) ≫
        (ihom Δ[1]).map M :=
    (hoPullbackPaths (Codiagonal.decalageLeg C) (Codiagonal.unitLeg C)).naturality v
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp).trans
    ((Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)))
  exact ((ihom Δ[1]).map_comp _ _).symm.trans
    ((congrArg (ihom Δ[1]).map hg).trans ((ihom Δ[1]).map_comp _ _))

/-- The paths read at chains, over all labels. -/
def endPathFamily : chainsFamily (gridDecalageFamily Z (sidePlace ⦋1⦌)) ⟶
    pathFamily (stepFamily Z ⦋0⦌ ⊗ stepFamily Z ⦋0⦌) where
  app r := chainsDesc (endPath Z r) fun u c ↦ map_endPath Z r u c
  naturality _ _ f := NatTrans.ext (funext fun q ↦ SSet.hom_ext fun l ↦
    ConcreteCategory.hom_ext _ _ fun z ↦ ConcreteCategory.congr_hom (NatTrans.congr_app
      (map_label_endPath Z f q z.1) l) z.2)

/-- Maps given chain by chain agree after maps when they agree chain by chain. -/
theorem chainsDesc_comp_eq {F G G' Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    {v : ∀ q, (q.unop 1 ⟶ ⦋1⦌) → (F.obj q ⟶ G.obj q)}
    (hv : ∀ {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q') (c : q.unop 1 ⟶ ⦋1⦌),
      F.map u ≫ v q' (u.unop 1 ≫ c) = v q c ≫ G.map u)
    {w : ∀ q, (q.unop 1 ⟶ ⦋1⦌) → (F.obj q ⟶ G'.obj q)}
    (hw : ∀ {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q') (c : q.unop 1 ⟶ ⦋1⦌),
      F.map u ≫ w q' (u.unop 1 ≫ c) = w q c ≫ G'.map u) (t : G ⟶ Y) (k : G' ⟶ Y)
    (h : ∀ q c, v q c ≫ t.app q = w q c ≫ k.app q) :
    chainsDesc v hv ≫ t = chainsDesc w hw ≫ k :=
  NatTrans.ext (funext fun q ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (h q z.1) l) z.2)

/-- Maps given chain by chain which do not see the chain are those at the last chain. -/
theorem snd_atChain_chainsDesc {F G Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    {v : ∀ q, (q.unop 1 ⟶ ⦋1⦌) → (F.obj q ⟶ G.obj q)}
    (hv : ∀ {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q') (c : q.unop 1 ⟶ ⦋1⦌),
      F.map u ≫ v q' (u.unop 1 ≫ c) = v q c ≫ G.map u) (t : G ⟶ Y)
    (h : ∀ q c c', v q c ≫ t.app q = v q c' ≫ t.app q) :
    snd _ _ ≫ atChain 1 _ ≫ chainsDesc v hv ≫ t = chainsDesc v hv ≫ t :=
  NatTrans.ext (funext fun q ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (h q _ z.1) l) z.2)

variable {Z}

/-- **The ends of the squares do not see the chain**, naturally in the label. -/
theorem isChainFree_squareValue (hZ' : Canon.IsInjectivelyFibrant Z) :
    IsChainFree (squareFamily Z ≫ stepEndsFamily Z) := by
  have hY := isFibrantFamily_tensor (isFibrantFamily_stepFamily hZ' ⦋0⦌)
    (isFibrantFamily_stepFamily hZ' ⦋0⦌)
  let H := endPathFamily Z
  have e₀ : H ≫ pathFamilyEval _ 0 = squareFamily Z ≫ stepEndsFamily Z :=
    NatTrans.ext (funext fun r ↦ chainsDesc_comp_eq (fun u c ↦ map_endPath Z r u c)
      (fun u c ↦ map_chainValue Z r (p := sidePlace ⦋1⦌) (𝟙 ⦋1⦌) u c)
      (Canon.pathDiagram.eval _ 0) (stepEnds Z r)
      fun q c ↦ (endPath_eval Z r 0 q c).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (hoPullback.condition₀ _ _).symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (decalageLeg_pairValue Z r q c)).trans
            (Category.assoc _ _ _).symm)))))
  have e₁ : sndFamily _ ≫ atFamily 1 _ ≫ H ≫ pathFamilyEval _ 1 = H ≫ pathFamilyEval _ 1 :=
    NatTrans.ext (funext fun r ↦ snd_atChain_chainsDesc (fun u c ↦ map_endPath Z r u c)
      (Canon.pathDiagram.eval _ 1) (endPath_end Z r))
  have h := sameFamily_of_paths hY H
  rw [e₀] at h
  exact IsChainFree.congr (SameFamily.of_eq e₁) h.symm

/-- The ends of a point of the cells with one step in the first direction. -/
abbrev endsPoint (o : ((stepCells Z m ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌) :
    ((stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌ :=
  ((stepEnds Z m).app (op (zeroIndex 2))).app (op ⦋0⦌) o

variable (o : ((stepCells Z m ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌)

/-- The diagram with one point everywhere is fibrant. -/
theorem isInjectivelyFibrant_tensorUnit :
    Canon.IsInjectivelyFibrant (𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})) :=
  fun _ B _ _ _ _ ↦ ⟨toUnit B, CartesianMonoidalCategory.toUnit_unique _ _⟩

/-- **The cells closed in the first direction at the ends of a point**: a cell with one step there
and paths from its ends to those of the point. -/
def closedSteps : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  hoPullbackFunctor (stepEnds Z m) (pointMapOf _ (endsPoint m o))

/-- The closed cells of a fibrant target are fibrant. -/
theorem isInjectivelyFibrant_closedSteps (hZ' : Canon.IsInjectivelyFibrant Z) :
    Canon.IsInjectivelyFibrant (closedSteps m o) :=
  isInjectivelyFibrant_hoPullbackFunctor (isInjectivelyFibrant_stepCells m hZ' ⦋1⦌)
    isInjectivelyFibrant_tensorUnit
    (Canon.isInjectivelyFibrant_tensor (isInjectivelyFibrant_stepCells m hZ' ⦋0⦌)
      (isInjectivelyFibrant_stepCells m hZ' ⦋0⦌))

/-- The closed cells without steps in the second direction are essentially constant. -/
theorem isWeakEquivalence_closedSteps_line (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z) (a : SimplexCategory) :
    HigherCat.IsWeakEquivalence
      ((firstLine.op ⋙ closedSteps m o).map (SimplexCategory.const a ⦋0⦌ 0).op) := by
  have hk : ∀ n q, SSet.KanComplex ((stepCells Z m n).obj q) := fun n q ↦
    (isInjectivelyFibrant_stepCells m hZ' n).kanComplex_obj q
  have := hk ⦋1⦌
  have : ∀ n b, SSet.KanComplex ((firstLine.op ⋙ stepCells Z m n).obj b) := fun n b ↦ hk n _
  have : ∀ q, SSet.KanComplex ((stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌).obj q) := fun q ↦
    (Canon.isInjectivelyFibrant_tensor (isInjectivelyFibrant_stepCells m hZ' ⦋0⦌)
      (isInjectivelyFibrant_stepCells m hZ' ⦋0⦌)).kanComplex_obj q
  have : ∀ q, SSet.KanComplex ((𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})).obj q) := fun q ↦
    isInjectivelyFibrant_tensorUnit.kanComplex_obj q
  refine isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_stepCells_line m hZ ⦋1⦌ a) ?_ ?_ ((stepEnds Z m).naturality _).symm
    ((pointMapOf _ (endsPoint m o)).naturality _).symm
  · exact @isWeakEquivalence_of_isIso _ _ _
      (inferInstanceAs (IsIso (𝟙 (𝟙_ SSet.{0}))))
  · exact (Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.tensorHom
      ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_stepCells_line m hZ ⦋0⦌ a))
      ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_stepCells_line m hZ ⦋0⦌ a)))

/-- A map from the point is the point at its value. -/
theorem eq_pointMapOf {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (t : 𝟙_ _ ⟶ Y) :
    t = pointMapOf Y ((t.app (op (zeroIndex 2))).app (op ⦋0⦌) PUnit.unit) := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  have h : t.app (op (zeroIndex 2)) =
      SSet.const ((t.app (op (zeroIndex 2))).app (op ⦋0⦌) PUnit.unit) :=
    SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      NatTrans.naturality_apply (t.app _) (SimplexCategory.const l.unop ⦋0⦌ 0).op PUnit.unit
  exact ((Category.id_comp _).symm.trans (t.naturality (toZero q.unop).op)).trans
    (congrArg (· ≫ Y.map (toZero q.unop).op) h)

/-- The point itself, with constant paths. -/
def closedStepsPoint : 𝟙_ _ ⟶ closedSteps m o :=
  hoPullbackMk (pointMapOf _ o) (𝟙 _) (pointMapOf _ (endsPoint m o) ≫ constPaths _)
    (by rw [Category.assoc, constPaths_eval, Category.comp_id, pointMapOf_comp])
    (by rw [Category.assoc, constPaths_eval, Category.comp_id, Category.id_comp])

variable {m} {o} in
/-- The first sides of values in the closed cells move, as cells, along the maps of grids which
fix the first column. -/
abbrev MovesAtStart {F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (V : SquareValues F (closedSteps (Z := Z) m o)) : Prop :=
  ∀ {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q') [IsIso (colLevels.map u.unop)]
    (y : (F.obj q') _⦋0⦌), ∃ w : ((stepCells Z m ⦋1⦌).obj q) _⦋0⦌,
      SSet.π₀.mk (((hoPullbackFunctor.fst (stepEnds Z m) (pointMapOf _ (endsPoint m o))).app
        q').app (op ⦋0⦌) (V.valueAt (SimplexCategory.const (q'.unop 1) ⦋1⦌ 0) y)) =
          SSet.π₀.mk (((stepCells Z m ⦋1⦌).map u).app (op ⦋0⦌) w)

omit m o in
/-- The image at a label of a cell with one step in the first direction at the label zero. -/
abbrev unitStep (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌) (m : ℕ) :
    ((stepCells Z m ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌ :=
  (((stepFamily Z ⦋1⦌).map (SegalGamma.unitHom (m : ℕ))).app (op (zeroIndex 2))).app (op ⦋0⦌) y

/-- The ends of the images of a cell from the label zero, as a map from the point. -/
def endsPointFamily (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌) :
    𝟙_ (SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⟶
      stepFamily Z ⦋0⦌ ⊗ stepFamily Z ⦋0⦌ where
  app r := pointMapOf _ (endsPoint r (unitStep y r))
  naturality r r' f :=
    (congrArg (_ ≫ ·) (pointMapOf_comp (unitStep y r') (stepEnds Z r')).symm).trans
      (((pointFamily (stepFamily Z ⦋1⦌) y ≫ stepEndsFamily Z).naturality f).trans
        (congrArg (· ≫ _) (pointMapOf_comp (unitStep y r) (stepEnds Z r))))

/-- **The closed cells at the images of a cell from the label zero**, over all labels: at a label
they are the cells closed at the ends of the image there. -/
def closedFamily (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌) :
    SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  hoFamily (stepEndsFamily Z) (endsPointFamily y)

omit m o in
/-- **The squares in the closed cells**, naturally in the label: the value at the label zero of an
object of the levels carries, at every label, values of the chains on the arrows with both ends at
the image of the object in the cells closed at the image of the value.  Their first sides move
with the grid and are read at the corners, their heads are constant on the degenerate cells, and
values and heads commute with the maps of labels. Up to homotopy the values are read at the
vertical edges of the arrows. -/
theorem exists_closedValues (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z)
    (x₀ : ((levelsModel Z 0 ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌) :
    ∃ (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌)
      (V : ∀ m : ℕ, SquareValues (endsDomain Z m (unitObject x₀ m))
        (closedSteps (Z := Z) m (unitStep y m))),
      (∀ m : ℕ, MovesAtStart (V m) ∧
        (∀ a : SimplexCategoryᵒᵖ, (firstLine.op ⋙ closedSteps m (unitStep y m)).map
              (SimplexCategory.const (shiftUp.obj a.unop) ⦋0⦌ 0).op ▷ Δ[1] ≫ (V m).head.app a =
            fst _ _ ≫ (firstLine.op ⋙ closedSteps m (unitStep y m)).map
              (SimplexCategory.const a.unop ⦋0⦌ 0).op) ∧
        (V m).base = ((closedStepsPoint m (unitStep y m)).app (op (zeroIndex 2))).app (op ⦋0⦌)
          PUnit.unit ∧
        ∃ (φ : gridModel Z m (sidePlace ⦋0⦌) ⟶ stepCells Z m ⦋1⦌)
          (Φ : levelsModel Z m ⦋0⦌ ⟶ stepCells Z m ⦋1⦌)
          (C : levelsModel Z m ⦋1⦌ ⟶ stepCells Z m ⦋1⦌),
          toGridModel Z m (sidePlace ⦋0⦌) ≫ φ = pointValue Z m ∧
          Codiagonal.toLevels ((levels Z).obj (op ⦋0⦌)) m ≫ Φ =
            (((toUnder Z).app (op ⦋0⦌)).app (m : SegalGamma) ≫ sidePoint Z m) ≫ φ ∧
          unitStep y m = (Φ.app (op (zeroIndex 2))).app (op ⦋0⦌) (unitObject x₀ m) ∧
          SameClass (Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) m ≫ C)
            (arrowCorner Z m ≫ φ) ∧
          SameClass (atChain 0 _ ≫ (V m).value ≫
              hoPullbackFunctor.fst (stepEnds Z m) (pointMapOf _ (endsPoint m (unitStep y m))))
            (endsArrow Z m (unitObject x₀ m) ≫ C)) ∧
      (∃ Ψ₀, IsEdgeRead Z Ψ₀ ∧ ∀ m : ℕ, SameClass
        ((V m).value ≫ hoPullbackFunctor.fst (stepEnds Z m)
          (pointMapOf _ (endsPoint m (unitStep y m))))
        (chainsInto ◁ endsArrow Z m (unitObject x₀ m) ≫ Ψ₀.app (m : SegalGamma))) ∧
      ∀ {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ m m'),
        chainsInto ◁ (endsFamily x₀).map f ≫ (V m').value =
          (V m).value ≫ (closedFamily y).map f ∧
        Functor.whiskerRight (Functor.whiskerLeft HigherCat.shiftUp.op
            (Functor.whiskerLeft firstLine.op ((closedFamily y).map f)))
          (tensorRight (Δ[1] : SSet.{0})) ≫ (V m').head =
          (V m).head ≫ Functor.whiskerLeft firstLine.op ((closedFamily y).map f) := by
  obtain ⟨Ψ, Φ, φ, hΨ, hφ, hΦ, hC, ⟨Ψ₀, hedge, hΨ₀⟩, hfree⟩ := exists_endValue x₀ hZ'
  let y := ((Φ.app ((0 : ℕ) : SegalGamma)).app (op (zeroIndex 2))).app (op ⦋0⦌) x₀
  have hS := fun a ↦ isFibrantFamily_stepFamily hZ' a
  have hY := isFibrantFamily_tensor (hS ⦋0⦌) (hS ⦋0⦌)
  let F := endsFamily x₀
  have hy : ∀ m : ℕ, unitStep y m =
      ((Φ.app (m : SegalGamma)).app (op (zeroIndex 2))).app (op ⦋0⦌) (unitObject x₀ m) :=
    fun m ↦ (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (Φ.naturality (SegalGamma.unitHom (m : ℕ))) (op (zeroIndex 2))) (op ⦋0⦌)) x₀).symm
  have hφ' : atFamily 1 F ≫ Ψ ≫ stepEndsFamily Z = toUnit _ ≫ endsPointFamily y := by
    rw [← Category.assoc, hΨ, Category.assoc]
    exact congrArg (toUnit _ ≫ ·) (NatTrans.ext (funext fun r ↦ pointMapOf_comp _ _))
  have hs : SameFamily (Ψ ≫ stepEndsFamily Z) (sndFamily F ≫ toUnit F ≫ endsPointFamily y) :=
    (hfree hY (stepEndsFamily Z) (isChainFree_squareValue hZ')).symm.trans
      (SameFamily.of_eq (congrArg (sndFamily F ≫ ·) hφ'))
  obtain ⟨q, hq₀, hq₁, hq⟩ := exists_familyPaths_retraction hY (atFamily 1 F)
    (fun r q ↦ inferInstanceAs (Mono ((atChain 1 _).app q))) (sndFamily F)
    (NatTrans.ext (funext fun _ ↦ CartesianMonoidalCategory.lift_snd _ _))
    (Ψ ≫ stepEndsFamily Z) _ hφ' hs
  have hq₁' : q ≫ pathFamilyEval _ 1 = toUnit _ ≫ endsPointFamily y :=
    hq₁.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (fun t : chainsFamily F ⟶ 𝟙_ _ ↦ t ≫ endsPointFamily y)
        (CartesianMonoidalCategory.toUnit_unique _ _)))
  let v : chainsFamily F ⟶ closedFamily y := hoFamilyMk Ψ (toUnit _) q hq₀ hq₁'
  have hfst : ∀ m : ℕ, v.app (m : SegalGamma) ≫ hoPullbackFunctor.fst (stepEnds Z m)
      (pointMapOf _ (endsPoint m (unitStep y m))) = Ψ.app (m : SegalGamma) := fun m ↦
    hoPullbackMk_fst _ _ _ (NatTrans.congr_app hq₀ (m : SegalGamma))
      (NatTrans.congr_app hq₁' (m : SegalGamma))
  have hpath : ∀ m : ℕ, v.app (m : SegalGamma) ≫ hoPullbackPaths (stepEnds Z m)
      (pointMapOf _ (endsPoint m (unitStep y m))) = q.app (m : SegalGamma) := fun m ↦
    hoPullbackMk_path _ _ _ (NatTrans.congr_app hq₀ (m : SegalGamma))
      (NatTrans.congr_app hq₁' (m : SegalGamma))
  have hv : ∀ m : ℕ, atChain 1 (endsDomain Z m (unitObject x₀ m)) ≫ v.app (m : SegalGamma) =
      toUnit _ ≫ closedStepsPoint m (unitStep y m) := fun m ↦ by
    have p₁ : closedStepsPoint m (unitStep y m) ≫ hoPullbackFunctor.fst (stepEnds Z m)
        (pointMapOf _ (endsPoint m (unitStep y m))) = pointMapOf _ (unitStep y m) := by
      simp only [closedStepsPoint, closedSteps, hoPullbackMk_fst]
    have p₂ : closedStepsPoint m (unitStep y m) ≫ hoPullbackPaths (stepEnds Z m)
        (pointMapOf _ (endsPoint m (unitStep y m))) =
        pointMapOf _ (endsPoint m (unitStep y m)) ≫ constPaths _ := by
      simp only [closedStepsPoint, closedSteps, hoPullbackMk_path]
    refine hoPullback_ext ?_ ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hfst m)).trans
        ((NatTrans.congr_app hΨ (m : SegalGamma)).trans ?_))
      refine Eq.trans ?_ ((congrArg (_ ≫ ·) p₁).symm.trans (Category.assoc _ _ _).symm)
      exact congrArg (fun t : endsDomain Z m (unitObject x₀ m) ⟶ 𝟙_ _ ↦
        t ≫ pointMapOf (stepCells Z m ⦋1⦌) (unitStep y m))
        (CartesianMonoidalCategory.toUnit_unique _ _)
    · exact CartesianMonoidalCategory.toUnit_unique _ _
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hpath m)).trans
        ((NatTrans.congr_app hq (m : SegalGamma)).trans ?_))
      refine Eq.trans ?_ ((congrArg (_ ≫ ·) p₂).symm.trans (Category.assoc _ _ _).symm)
      refine (Category.assoc _ _ _).trans ?_
      exact congrArg (fun t : endsDomain Z m (unitObject x₀ m) ⟶ 𝟙_ _ ↦
        t ≫ pointMapOf _ (endsPoint m (unitStep y m)) ≫ constPaths _)
        (CartesianMonoidalCategory.toUnit_unique _ _)
  obtain ⟨H, h₀, h₁, hs', hH⟩ := exists_headHomotopy
    (G := closedFamily y) (isFibrantFamily_hoFamily _ _ (hS ⦋1⦌) isFibrantFamily_unit hY)
    (fun r a ↦ isWeakEquivalence_closedSteps_line r (unitStep y r) hZ hZ' a)
  let V : ∀ m : ℕ, SquareValues (endsDomain Z m (unitObject x₀ m))
      (closedSteps (Z := Z) m (unitStep y m)) := fun m ↦
    { value := v.app (m : SegalGamma)
      base := ((closedStepsPoint m (unitStep y m)).app (op (zeroIndex 2))).app (op ⦋0⦌) PUnit.unit
      value_last := (hv m).trans (congrArg (toUnit _ ≫ ·)
        (eq_pointMapOf (closedStepsPoint m (unitStep y m))))
      head := H (m : SegalGamma)
      head_start := h₀ (m : SegalGamma)
      head_end := h₁ (m : SegalGamma) }
  refine ⟨y, V, fun m ↦ ?_, ⟨Ψ₀, hedge, fun m ↦
    (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) (hfst m)).trans
      (sameFamily_app (hS ⦋1⦌) hΨ₀.symm (m : SegalGamma))⟩, fun f ↦ ⟨v.naturality f, hH f⟩⟩
  obtain ⟨C, hC, hs₀⟩ := hC m
  have e : (V m).value ≫ hoPullbackFunctor.fst (stepEnds Z m)
      (pointMapOf _ (endsPoint m (unitStep y m))) = Ψ.app (m : SegalGamma) := hfst m
  refine ⟨fun {t t'} u _ z ↦ ?_, hs' (m : SegalGamma), rfl, φ.app (m : SegalGamma),
    Φ.app (m : SegalGamma), C,
    NatTrans.congr_app hφ (m : SegalGamma), NatTrans.congr_app hΦ (m : SegalGamma), hy m, hC,
    (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom (atChain 0 _ ≫ t))) e).trans hs₀⟩
  have hm := isInjectivelyFibrant_stepCells m hZ' ⦋1⦌
  obtain ⟨w, hw⟩ := exists_π₀_map_of_corner m hZ hZ' hm ⟨_, hC⟩ u
    (((endsArrow Z m (unitObject x₀ m)).app t').app (op ⦋0⦌) z)
  refine ⟨w, Eq.trans ?_ hw⟩
  refine (congrArg SSet.π₀.mk ?_).trans (π₀_mk_app_eq_of_sameClass hm hs₀ z)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e t') (op ⦋0⦌)) _

section Segal

variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)

include hZ

/-- A line of places with fixed steps in the first direction. -/
theorem isSegalSpace_line_stepCells (n : SimplexCategory) (i : Fin 3)
    (L : SimplexCategory ⥤ (Fin 2 → SimplexCategory)) (k : Fin 3 → SimplexCategory)
    (e : L ⋙ stepPlace n ≅ sliceFunctor i k) :
    IsSegalSpace (L.op ⋙ stepCells Z m n) :=
  (Bridge.isNUpleSegal_of_canon (hZ.isComplete m).toIsNUpleSegalSpace i k).of_iso
    (Functor.isoWhiskerRight (NatIso.op e) _)

/-- The rows of the cells with fixed steps in the first direction are Segal spaces. -/
theorem isSegalSpace_row_stepCells (n s : SimplexCategory) :
    IsSegalSpace ((rowLine s).op ⋙ stepCells Z m n) :=
  isSegalSpace_line_stepCells m hZ n 2 (rowLine s) ((stepPlace n).obj (pairIndex ⦋0⦌ s))
    (NatIso.ofComponents (fun a ↦ Pi.isoMk fun j ↦ match j with
      | 0 => Iso.refl _
      | 1 => Iso.refl _
      | 2 => Iso.refl _) fun u ↦ by funext j; fin_cases j <;> rfl)

/-- The columns of the cells with fixed steps in the first direction are Segal spaces. -/
theorem isSegalSpace_column_stepCells (n : SimplexCategory) (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace (stepSpace (stepCells Z m n) ⋙ (evaluation _ _).obj b) := by
  let L : SimplexCategory ⥤ (Fin 2 → SimplexCategory) :=
    { obj := fun s ↦ pairIndex b.unop s
      map := fun t ↦ pairHom (𝟙 b.unop) t
      map_id := fun s ↦ Codiagonal.pairHom_id b.unop s
      map_comp := fun t t' ↦ ((Codiagonal.pairHom_comp (𝟙 _) t (𝟙 _) t').trans
        (congrArg (pairHom · _) (Category.id_comp _))).symm }
  exact (isSegalSpace_line_stepCells m hZ n 1 L ((stepPlace n).obj (pairIndex b.unop ⦋0⦌))
    (NatIso.ofComponents (fun s ↦ Pi.isoMk fun j ↦ match j with
      | 0 => Iso.refl _
      | 1 => Iso.refl _
      | 2 => Iso.refl _) fun u ↦ by funext j; fin_cases j <;> rfl)).of_iso (Iso.refl _)

/-- **The rows and the columns of the closed cells are Segal spaces**, so their pinned space is
marked. -/
theorem isSegalSpace_stepSpace_closedSteps :
    (∀ s, IsSegalSpace ((stepSpace (closedSteps m o)).obj s)) ∧
      ∀ b, IsSegalSpace (stepSpace (closedSteps m o) ⋙ (evaluation _ _).obj b) := by
  have hk : SSet.KanComplex (𝟙_ SSet.{0}) :=
    isInjectivelyFibrant_tensorUnit.kanComplex_obj (op (zeroIndex 2))
  have hu : ∀ L : SimplexCategory ⥤ (Fin 2 → SimplexCategory),
      IsSegalSpace (L.op ⋙ 𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})) := fun L ↦
    (@isSegalSpace_const (𝟙_ SSet.{0}) hk).of_iso (Iso.refl _)
  refine ⟨fun s ↦ ?_, fun b ↦ ?_⟩
  · exact isSegalSpace_comp_hoPullbackFunctor (rowLine s.unop).op _ _
      (isSegalSpace_row_stepCells m hZ ⦋1⦌ s.unop)
      ((Bridge.isSegalSpace_tensor (isSegalSpace_row_stepCells m hZ ⦋0⦌ s.unop)
        (isSegalSpace_row_stepCells m hZ ⦋0⦌ s.unop)).of_iso (Iso.refl _))
      (hu (rowLine s.unop))
  · let L : SimplexCategory ⥤ (Fin 2 → SimplexCategory) :=
      { obj := fun s ↦ pairIndex b.unop s
        map := fun t ↦ pairHom (𝟙 b.unop) t
        map_id := fun s ↦ Codiagonal.pairHom_id b.unop s
        map_comp := fun t t' ↦ ((Codiagonal.pairHom_comp (𝟙 _) t (𝟙 _) t').trans
          (congrArg (pairHom · _) (Category.id_comp _))).symm }
    have h : ∀ n, IsSegalSpace (L.op ⋙ stepCells Z m n) := fun n ↦
      isSegalSpace_column_stepCells m hZ n b
    have h' : IsSegalSpace (L.op ⋙ (stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌)) :=
      (Bridge.isSegalSpace_tensor (h ⦋0⦌) (h ⦋0⦌)).of_iso (Iso.refl _)
    have key : IsSegalSpace (L.op ⋙ closedSteps m o) :=
      isSegalSpace_comp_hoPullbackFunctor L.op _ _ (h ⦋1⦌) h' (hu L)
    exact key

end Segal

end FusionFieldTheory.CosliceTwo
