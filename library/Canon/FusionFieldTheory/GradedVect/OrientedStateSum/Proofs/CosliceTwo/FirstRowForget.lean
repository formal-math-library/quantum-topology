import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.FirstRow
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Forget
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular

/-!
# The first row over the base

Over the grid without steps the evaluation of the grid powers is the identification of the cells
of the first two directions, so on the first row of the two-level lax coslice the projection to
the base is the projection of the undercategory of the truncation.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.zeroRowUnit`: the first row of the base.
* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_zeroRowUnit`
* `FusionFieldTheory.CosliceTwo.firstRow_forget`: **the first row lies over the base by the
  projection of the undercategory.**
* `FusionFieldTheory.CosliceTwo.baseUnit_zeroRowUnit`: the units of the rows and of the base.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HigherCat
open FusionFieldTheory.Codiagonal (colLevels colCollapse lastEntry lineFunctor rowPlace)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

attribute [local instance] Functor.functorCategoryMonoidalClosed

/-- The height zero of the grid without steps. -/
abbrev zeroHeight : (Fin 1 → SimplexCategory)ᵒᵖ :=
  lastEntry.op.obj (op (zeroIndex 2))

/-- The indices of the row at height zero. -/
def zeroHeightPlace : rowAtPlace (zeroHeight.unop 0) ≅ rowPlace :=
  NatIso.ofComponents
    (fun a ↦ Pi.isoMk fun i ↦ match i with
      | 0 => Iso.refl (a 0)
      | 1 => Iso.refl ⦋0⦌)
    fun u ↦ funext fun i ↦ by
      fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- The first row is the row at height zero. -/
def zeroRowsIso (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    Codiagonal.rowCells C ≅ (rowsAt C).obj zeroHeight :=
  NatIso.ofComponents
    (fun r ↦ Functor.isoWhiskerRight (NatIso.op zeroHeightPlace) (C.obj r) ≪≫
      (rowsAtIso C zeroHeight r).symm)
    fun {r r'} f ↦ NatTrans.ext (funext fun a ↦ by
      have hf : (((rowsAt C).obj zeroHeight).map f).app a =
          (C.map f).app (rowEntries.obj (zeroHeight, (r, a))).2 := by
        change (C.map f).app _ ≫ (C.obj r').map (rowEntries.map (X := (zeroHeight, (r, a)))
          (Y := (zeroHeight, (r', a))) (𝟙 zeroHeight, (f, 𝟙 a))).2 = _
        exact (congrArg ((C.map f).app (rowEntries.obj (zeroHeight, (r, a))).2 ≫ ·)
          ((congrArg (C.obj r').map (Quiver.Hom.unop_inj (funext fun i ↦ by
            fin_cases i <;> rfl))).trans ((C.obj r').map_id _))).trans (Category.comp_id _)
      change (C.map f).app _ ≫ ((C.obj r').map _ ≫ (C.obj r').map _) =
        ((C.obj r).map _ ≫ (C.obj r).map _) ≫ (((rowsAt C).obj zeroHeight).map f).app a
      rw [hf, ← Functor.map_comp, ← Functor.map_comp]
      exact ((C.map f).naturality _).symm)

variable (Z : Canon.GammaSpace.{0} 3)

/-- The identification of the grid without steps is the map to constant cells. -/
theorem unit_pre_gridShapeZero :
    MonoidalClosed.unitNatIso.hom.app Z ≫
      (MonoidalClosed.pre gridShapeZeroIso.hom).app Z =
      CobordismLow.Powers.constPow Z (representables.obj (gridIndex.obj (zeroIndex 2))) := by
  apply MonoidalClosed.uncurry_injective
  refine (MonoidalClosed.uncurry_natural_left _ _).trans ?_
  refine Eq.trans ?_ (MonoidalClosed.uncurry_curry _).symm
  rw [MonoidalClosed.uncurry_pre]
  have h : (𝟙_ (Canon.GammaSpace.{0} 3)) ◁ MonoidalClosed.unitNatIso.hom.app Z ≫
      (ihom.ev (𝟙_ (Canon.GammaSpace.{0} 3))).app Z = (λ_ Z).hom :=
    (conjugateEquiv_counit (Adjunction.id (C := Canon.GammaSpace.{0} 3))
      (ihom.adjunction (𝟙_ (Canon.GammaSpace.{0} 3))) (leftUnitorNatIso _).hom Z).trans
        (Category.comp_id _)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (whisker_exchange gridShapeZeroIso.hom (MonoidalClosed.unitNatIso.hom.app Z))).trans
      ((Category.assoc _ _ _).trans ((congrArg (gridShapeZeroIso.hom ▷ Z ≫ ·) h).trans ?_)))
  rw [CartesianMonoidalCategory.leftUnitor_hom]
  exact CartesianMonoidalCategory.whiskerRight_snd _ _

/-- Constant cells restrict to constant cells. -/
theorem constPow_pre {W W' : Canon.MultiSimplicialSpace.{0} 3} (f : W' ⟶ W) :
    CobordismLow.Powers.constPow Z W ≫
      (MonoidalClosed.pre (Functor.whiskerLeft (CategoryTheory.Prod.snd _ _) f :
        Canon.GammaSpace.constantLevels W' ⟶ Canon.GammaSpace.constantLevels W)).app Z =
      CobordismLow.Powers.constPow Z W' := by
  let f' : Canon.GammaSpace.constantLevels W' ⟶ Canon.GammaSpace.constantLevels W :=
    Functor.whiskerLeft (CategoryTheory.Prod.snd _ _) f
  apply MonoidalClosed.uncurry_injective
  refine (MonoidalClosed.uncurry_natural_left _ _).trans ?_
  refine Eq.trans ?_ (MonoidalClosed.uncurry_curry _).symm
  rw [MonoidalClosed.uncurry_pre]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (whisker_exchange f' (CobordismLow.Powers.constPow Z W))).trans ((Category.assoc _ _ _).trans
      ((congrArg (f' ▷ Z ≫ ·) ((MonoidalClosed.uncurry_eq _).symm.trans
        (MonoidalClosed.uncurry_curry _))).trans
          (CartesianMonoidalCategory.whiskerRight_snd _ _))))

/-- The cells of the first two directions, constant over the grid without steps. -/
def zeroRowConst : Codiagonal.rowCells (firstTwo.obj Z) ⟶ (gridRows Z).obj (op (zeroIndex 2)) :=
  Codiagonal.rowCellsFunctor.map (firstTwo.map (CobordismLow.Powers.constPow Z
    (representables.obj (gridIndex.obj (colLevels.obj (zeroIndex 2))))))

/-- The identification of the truncation factors through the constant cells. -/
theorem zeroRowConst_collapse :
    zeroRowConst Z ≫
        Codiagonal.rowCellsFunctor.map ((gridPower Z).map (colCollapse.app (zeroIndex 2)).op) =
      Codiagonal.rowCellsFunctor.map (gridPowerZeroIso Z).hom := by
  refine (Codiagonal.rowCellsFunctor.map_comp _ _).symm.trans
    (congrArg Codiagonal.rowCellsFunctor.map ?_)
  exact (firstTwo.map_comp _ _).symm.trans (congrArg firstTwo.map
    ((constPow_pre Z (representables.map (gridIndex.map (colCollapse.app (zeroIndex 2))))).trans
      (unit_pre_gridShapeZero Z).symm))

/-- The evaluation at the grid without steps undoes the constant cells. -/
theorem zeroRowConst_gridEval :
    zeroRowConst Z ≫ (gridEval Z).app (op (zeroIndex 2)) = (zeroRowsIso (firstTwo.obj Z)).hom := by
  refine NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun a ↦ ?_))
  let q := zeroIndex 2
  let W := representables.obj (gridIndex.obj (colLevels.obj q))
  let j : (Fin 3 → SimplexCategory) → Canon.SegalGamma × (Canon.MultiSimplex 3)ᵒᵖ :=
    fun k ↦ (HigherCat.Bridge.toCanonGamma.obj m, op k)
  let c : j ((appendZeroFunctor 2 1).obj (rowPlace.obj a.unop)) ⟶ j (evalPlace q a.unop) :=
    (𝟙 _, (evalCollapse q a.unop).op)
  let κ := CobordismLow.Powers.constPow Z W
  change κ.app (j _) ≫ (CobordismLow.Powers.cotensor Z W).map c ≫
      CobordismLow.Powers.evalPow Z W (j (evalPlace q a.unop)) (evalGeneric q a.unop) =
    ((firstTwo.obj Z).obj m).map _ ≫ ((firstTwo.obj Z).obj m).map _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (κ.naturality c).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (Z.map c ≫ ·)
      (CobordismLow.Powers.constPow_app_comp_evalPow Z W _ _)).trans
        ((Category.comp_id _).trans ?_))))
  refine Eq.trans ?_ (((firstTwo.obj Z).obj m).map_comp _ _)
  refine congrArg Z.map (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
  fin_cases i <;> first
    | exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
    | exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The totals of the rows at height zero, by the length of the chains, in the first row of the
base. -/
def zeroRowUnit (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    Codiagonal.obj (Codiagonal.constantColumns (Codiagonal.rowCells C)) ⟶
      doubleBase C ⋙ (Functor.whiskeringLeft _ _ _).obj rowPlace.op :=
  (Codiagonal.constantColumnsFunctor ⋙ Codiagonal.totalFunctor).map (zeroRowsIso C).hom ≫
    (zeroLengthIso (lastEntry.op ⋙ rowsAt C ⋙ Codiagonal.constantColumnsFunctor ⋙
      Codiagonal.totalFunctor)).hom ≫
      Functor.whiskerRight (Functor.whiskerRight ((flipFunctor _ _ _).map (baseRelabel C)) zeroGrid)
        lineEntry ≫ pointUnit (baseFamily C)

/-- The first row of the base is the total spaces of the rows. -/
theorem isWeakEquivalence_zeroRowUnit (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ)
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((zeroRowUnit C).app (r : SegalGamma)).app k) :=
  (@isWeakEquivalence_of_isIso _ _ _ ((((Codiagonal.constantColumnsFunctor ⋙
    Codiagonal.totalFunctor).mapIso (zeroRowsIso C)).app (r : SegalGamma)).app k).isIso_hom).comp
      ((isWeakEquivalence_of_isIso _).comp ((isWeakEquivalence_id _).comp
        (isWeakEquivalence_pointUnit _ r k)))

/-- Maps into diagrams over grids agree in the first row when they agree at every length. -/
theorem rowSquare {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    {G G' : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)}
    {T T' : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
    (φ : A ⟶ G.obj (op (zeroIndex 2))) (ψ : A ⟶ G'.obj (op (zeroIndex 2)))
    (p : byLength.obj G ⋙ zeroGrid ⟶ T.flip ⋙ zeroGrid) (α : T ⟶ T')
    (ρ : (byLength.obj G').flip ⟶ T')
    (h : ∀ (r : SegalGamma) (n : SimplexCategoryᵒᵖ),
      (φ.app r).app (op (Codiagonal.lineFunctor.obj n.unop)) ≫ (p.app r).app n ≫
          ((α.app n).app r).app (op (zeroIndex 2)) =
        (ψ.app r).app (op (Codiagonal.lineFunctor.obj n.unop)) ≫
          ((ρ.app n).app r).app (op (zeroIndex 2))) :
    φ ≫ (zeroLengthIso G).hom ≫ Functor.whiskerRight p lineEntry ≫
        Functor.whiskerRight (Functor.whiskerRight ((flipFunctor _ _ _).map α) zeroGrid) lineEntry =
      ψ ≫ (zeroLengthIso G').hom ≫
        Functor.whiskerRight (Functor.whiskerRight ((flipFunctor _ _ _).map ρ) zeroGrid)
          lineEntry := by
  refine NatTrans.ext (funext fun r ↦ NatTrans.ext (funext fun k ↦ ?_))
  let n : SimplexCategoryᵒᵖ := op (k.unop 0)
  let ι := (Codiagonal.lineIso.app k.unop).inv.op
  let Y := (G.obj (op (zeroIndex 2))).obj r
  let Y' := (G'.obj (op (zeroIndex 2))).obj r
  let f := (p.app r).app n ≫ ((α.app n).app r).app (op (zeroIndex 2))
  let g := ((ρ.app n).app r).app (op (zeroIndex 2))
  change (φ.app r).app k ≫ Y.map ι ≫ f = (ψ.app r).app k ≫ Y'.map ι ≫ g
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) ((φ.app r).naturality ι).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg ((A.obj r).map ι ≫ ·) (h r n)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) ((ψ.app r).naturality ι)).trans
        (Category.assoc _ _ _))))))

/-- Relabelling at the grid without steps changes nothing. -/
theorem comp_baseRelabel_app (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (ψ : A ⟶ (lastEntry.op ⋙ rowsAt C ⋙ Codiagonal.constantColumnsFunctor ⋙
      Codiagonal.totalFunctor).obj (op (zeroIndex 2))) (r : SegalGamma) (n : SimplexCategoryᵒᵖ) :
    (ψ.app r).app (op (Codiagonal.lineFunctor.obj n.unop)) ≫
        (((baseRelabel C).app n).app r).app (op (zeroIndex 2)) =
      (ψ.app r).app (op (Codiagonal.lineFunctor.obj n.unop)) :=
  Category.comp_id _

/-- A map of families at a point. -/
theorem pointUnit_naturality
    {T T' : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
    (α : T ⟶ T') :
    pointUnit T ≫ Functor.whiskerRight (Functor.curry.map (Functor.whiskerLeft entries
        (Functor.uncurry.map (Functor.whiskerRight α diagramFunctor))) : familyObj T ⟶ familyObj T')
      ((Functor.whiskeringLeft _ _ _).obj rowPlace.op) =
      Functor.whiskerRight (Functor.whiskerRight ((flipFunctor _ _ _).map α) zeroGrid) lineEntry ≫
        pointUnit T' :=
  NatTrans.ext (funext fun r ↦ NatTrans.ext (funext fun k ↦
    congrArg (fun t ↦ (t.app r).app (pointLine r).2)
      (Codiagonal.ofSquares_map (α.app (op (k.unop 0))))))

/-- At the grid without steps the pinned levels lie over the constant cells. -/
theorem zeroBase_eq (r : SegalGamma) (n : SimplexCategoryᵒᵖ) :
    ((Codiagonal.underFunctor.map (gridPowerZeroIso Z).hom).app r).app
        (op (Codiagonal.lineFunctor.obj n.unop)) ≫ (zeroBase Z).app (r, n) =
      ((Codiagonal.proj (firstTwo.obj Z)).app r).app (op (Codiagonal.lineFunctor.obj n.unop)) ≫
        (((Codiagonal.constantColumnsFunctor ⋙ Codiagonal.totalFunctor).map (zeroRowConst Z)).app
          r).app (op (Codiagonal.lineFunctor.obj n.unop)) := by
  have := isIso_strictBase_zeroCells Z
  let a := op (Codiagonal.lineFunctor.obj n.unop)
  let F := Codiagonal.constantColumnsFunctor ⋙ Codiagonal.totalFunctor
  have h₁ := congrArg (fun t ↦ (t.app r).app a)
    (Codiagonal.projNat.naturality (gridPowerZeroIso Z).hom)
  have h₂ := congrArg (fun t ↦ ((F.map t).app r).app a) (zeroRowConst_collapse Z)
  refine (cancel_mono ((Functor.whiskerLeft zeroCells
    ((byLength ⋙ asCells).map (strictBase Z))).app (r, n))).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (NatTrans.congr_app (zeroBase_spec Z).symm (r, n))).trans ?_)
  refine ((congrArg (_ ≫ ·) (Category.id_comp _)).trans h₁).trans ?_
  refine (congrArg (((Codiagonal.proj (firstTwo.obj Z)).app r).app a ≫ ·)
    (h₂.symm.trans (congrArg (fun t : F.obj _ ⟶ F.obj _ ↦ (t.app r).app a)
      (F.map_comp (zeroRowConst Z) (Codiagonal.rowCellsFunctor.map
        ((gridPower Z).map (colCollapse.app (zeroIndex 2)).op)))))).trans ?_
  exact (Category.assoc _ _ _).symm

/-- The pinned objects at the grid without steps project back. -/
theorem pinObjects_restrictObjectsι (S : SimplicialObject (NUpleSimplicialSpace.{0} 2))
    (n : SimplexCategoryᵒᵖ) :
    (pinObjects.app S).app n ≫
      (((restrictObjectsι 2).app S).app n).app (op (zeroIndex 2)) = 𝟙 _ := by
  have e : (hoPullbackFunctor.lift zeroVertices_spec).app (S, n) ≫
      (hoPullbackFunctor.fst _ _).app (S, n) = 𝟙 _ :=
    hoPullback.lift_fst (congrArg (fun t ↦ t.app (S, n)) zeroVertices_spec)
  rw [restrictObjectsι_app_app_app]
  exact e

/-- The pinned base at the grid without steps lies over the bases. -/
theorem pinBase_basePinnedBase (r : SegalGamma) (n : SimplexCategoryᵒᵖ) :
    ((pinBase Z).app r).app n ≫ (((basePinnedBase Z).app r).app n).app (op (zeroIndex 2)) =
      (zeroBase Z).app (r, n) := by
  have e : (hoPullbackFunctor.lift (zeroBase_spec Z)).app (r, n) ≫
      (hoPullbackFunctor.snd _ _).app (r, n) = (zeroBase Z).app (r, n) :=
    hoPullback.lift_snd (congrArg (fun t ↦ t.app (r, n)) (zeroBase_spec Z))
  refine Eq.trans ?_ e
  refine congrArg (((pinBase Z).app r).app n ≫ ·) ?_
  refine Eq.trans (b := (((hoPullbackFunctor.snd ((byLength ⋙ asCells).map (gridProj Z))
    ((byLength ⋙ asCells).map (strictBase Z))).app ((r, n), op (zeroIndex 2))) ≫ 𝟙 _) ≫ 𝟙 _) rfl ?_
  exact (Category.comp_id _).trans (Category.comp_id _)

/-- At the grid without steps the pinned levels lie over the evaluated bases. -/
theorem zeroPinned_levelsBase (r : SegalGamma) (n : SimplexCategoryᵒᵖ) :
    ((zeroPinned Z).app r).app n ≫ (((levelsBase Z).app n).app r).app (op (zeroIndex 2)) =
      (zeroBase Z).app (r, n) ≫ (((baseEval Z).app (op (zeroIndex 2))).app r).app
        (op (Codiagonal.lineFunctor.obj n.unop)) := by
  let x := ((pinBase Z).app r).app n
  let y := (pinObjects.app ((basePinned Z).obj r)).app n
  let i := (((restrictObjectsι 2).app ((basePinned Z).obj r)).app n).app (op (zeroIndex 2))
  let p := (((basePinnedBase Z).app r).app n).app (op (zeroIndex 2))
  let e := (((baseEval Z).app (op (zeroIndex 2))).app r).app
    (op (Codiagonal.lineFunctor.obj n.unop))
  have hy : y ≫ i = 𝟙 _ := pinObjects_restrictObjectsι ((basePinned Z).obj r) n
  have hx : x ≫ p = (zeroBase Z).app (r, n) := pinBase_basePinnedBase Z r n
  change (x ≫ y) ≫ (i ≫ 𝟙 _ ≫ p ≫ e) ≫ 𝟙 _ = _
  refine (congrArg ((x ≫ y) ≫ ·) ((Category.comp_id _).trans
    (congrArg (i ≫ ·) (Category.id_comp _)))).trans ?_
  exact (Category.assoc x y _).trans ((congrArg (x ≫ ·) ((Category.assoc y i _).symm.trans
    ((congrArg (· ≫ p ≫ e) hy).trans (Category.id_comp _)))).trans
      ((Category.assoc x p e).symm.trans (congrArg (· ≫ e) hx)))

/-- At one length the projection of the pinned undercategory is the identification of the rows. -/
theorem zeroPinned_forget (r : SegalGamma) (n : SimplexCategoryᵒᵖ) :
    ((Codiagonal.underFunctor.map (gridPowerZeroIso Z).hom).app r).app
        (op (Codiagonal.lineFunctor.obj n.unop)) ≫ ((zeroPinned Z).app r).app n ≫
      (((levelsBase Z).app n).app r).app (op (zeroIndex 2)) =
    ((Codiagonal.proj (firstTwo.obj Z) ≫
      (Codiagonal.constantColumnsFunctor ⋙ Codiagonal.totalFunctor).map
        (zeroRowsIso (firstTwo.obj Z)).hom).app r).app
          (op (Codiagonal.lineFunctor.obj n.unop)) := by
  let F := Codiagonal.constantColumnsFunctor ⋙ Codiagonal.totalFunctor
  change _ = ((Codiagonal.proj (firstTwo.obj Z)).app r).app _ ≫
    ((F.map (zeroRowsIso (firstTwo.obj Z)).hom).app r).app _
  refine (congrArg (_ ≫ ·) (zeroPinned_levelsBase Z r n)).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (zeroBase_eq Z r n)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ?_))))
  refine Eq.trans ?_ (congrArg (fun t : F.obj _ ⟶ F.obj _ ↦
    (t.app r).app (op (Codiagonal.lineFunctor.obj n.unop)))
      (congrArg F.map (zeroRowConst_gridEval Z)))
  exact (congrArg (fun t : F.obj _ ⟶ F.obj _ ↦
    (t.app r).app (op (Codiagonal.lineFunctor.obj n.unop))) (F.map_comp _ _)).symm

/-- **The first row lies over the base by the projection of the undercategory.** -/
theorem firstRow_forget :
    firstRow Z ≫ Functor.whiskerRight (forget Z) ((Functor.whiskeringLeft _ _ _).obj rowPlace.op) =
      Codiagonal.proj (firstTwo.obj Z) ≫ zeroRowUnit (firstTwo.obj Z) := by
  let ψ := Codiagonal.proj (firstTwo.obj Z) ≫
    (Codiagonal.constantColumnsFunctor ⋙ Codiagonal.totalFunctor).map
      (zeroRowsIso (firstTwo.obj Z)).hom
  have h : ∀ (r : SegalGamma) (n : SimplexCategoryᵒᵖ),
      ((Codiagonal.underFunctor.map (gridPowerZeroIso Z).hom).app r).app
          (op (Codiagonal.lineFunctor.obj n.unop)) ≫ ((zeroPinned Z).app r).app n ≫
        (((levelsBase Z).app n).app r).app (op (zeroIndex 2)) =
      (ψ.app r).app (op (Codiagonal.lineFunctor.obj n.unop)) ≫
        (((baseRelabel (firstTwo.obj Z)).app n).app r).app (op (zeroIndex 2)) := fun r n ↦
    (zeroPinned_forget Z r n).trans (comp_baseRelabel_app (firstTwo.obj Z)
      (Codiagonal.proj (firstTwo.obj Z) ≫
        (Codiagonal.constantColumnsFunctor ⋙ Codiagonal.totalFunctor).map
          (zeroRowsIso (firstTwo.obj Z)).hom) r n).symm
  have key := congrArg (· ≫ pointUnit (baseFamily (firstTwo.obj Z)))
    (rowSquare (G := gridUnder Z) (G' := lastEntry.op ⋙ rowsAt (firstTwo.obj Z) ⋙
        Codiagonal.constantColumnsFunctor ⋙ Codiagonal.totalFunctor)
      (Codiagonal.underFunctor.map (gridPowerZeroIso Z).hom) ψ (zeroPinned Z)
      (levelsBase Z) (baseRelabel (firstTwo.obj Z)) h)
  have hu := pointUnit_naturality (levelsBase Z)
  have hl : ∀ {A B C D E F F' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1} {f : A ⟶ B} {g : B ⟶ C}
      {h : C ⟶ D} {u : D ⟶ E} {w : E ⟶ F} {m : D ⟶ F'} {u' : F' ⟶ F},
      u ≫ w = m ≫ u' → (f ≫ g ≫ h ≫ u) ≫ w = (f ≫ g ≫ h ≫ m) ≫ u' := by
    intro A B C D E F F' f g h u w m u' e
    simp only [Category.assoc]
    rw [e]
  refine (hl hu).trans (key.trans ?_)
  exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (Codiagonal.proj (firstTwo.obj Z) ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

/-- The unit of the extension by a constant second direction is natural. -/
theorem baseUnit_naturality {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1} (α : B ⟶ B') :
    α ≫ Codiagonal.baseUnit B' = Codiagonal.baseUnit B ≫
      (Codiagonal.constantColumnsFunctor ⋙ Codiagonal.totalFunctor).map α := by
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Codiagonal.ofSquares _)
    (squaresIso_naturality_columns α)).trans ((Category.assoc _ _ _).trans
      ((congrArg ((Codiagonal.squaresIso B).hom ≫ ·) (Codiagonal.ofSquares_map _).symm).trans
        (Category.assoc _ _ _).symm)))

/-- A map into diagrams over grids, in the first row at a point, read at its length. -/
theorem comp_pointUnit_app {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    {G : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)}
    {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
    (ψ : A ⟶ G.obj (op (zeroIndex 2))) (ρ : (byLength.obj G).flip ⟶ T) (m : SegalGamma)
    (a : (Fin 1 → SimplexCategory)ᵒᵖ) :
    ((ψ ≫ (zeroLengthIso G).hom ≫
      Functor.whiskerRight (Functor.whiskerRight ((flipFunctor _ _ _).map ρ) zeroGrid) lineEntry ≫
        pointUnit T).app m).app a =
      (A.obj m).map (Codiagonal.lineIso.app a.unop).inv.op ≫
        ((ψ.app m).app (op (lineFunctor.obj (a.unop 0))) ≫
          ((ρ.app (op (a.unop 0))).app m).app (op (zeroIndex 2))) ≫
            (Codiagonal.ofSquaresDiagram (T.obj (op (a.unop 0)))).app (pointLine m) := by
  let ι := (Codiagonal.lineIso.app a.unop).inv.op
  let Y := (G.obj (op (zeroIndex 2))).obj m
  let g := ((ρ.app (op (a.unop 0))).app m).app (op (zeroIndex 2))
  let os := (Codiagonal.ofSquaresDiagram (T.obj (op (a.unop 0)))).app (pointLine m)
  change (ψ.app m).app a ≫ Y.map ι ≫ g ≫ os =
    (A.obj m).map ι ≫ ((ψ.app m).app (op (lineFunctor.obj (a.unop 0))) ≫ g) ≫ os
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ g ≫ os) ((ψ.app m).naturality ι).symm).trans
      ((Category.assoc _ _ _).trans (congrArg ((A.obj m).map ι ≫ ·) (Category.assoc _ _ _).symm)))

/-- The identification with the levels of the columns, on cells. -/
theorem columnsIso_app (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (m : SegalGamma)
    (k : (Fin 2 → SimplexCategory)ᵒᵖ) :
    ((columnsIso C).hom.app m).app k = (C.obj m).map (entriesIso.hom.app (m, k)).2 := by
  let e := entriesIso.hom.app (m, k)
  have h : ((columnsIso C).hom.app m).app k = (C.map e.1).app _ ≫ (C.obj m).map e.2 := by
    ext U x
    rfl
  refine h.trans ?_
  exact (congrArg (fun t : C.obj m ⟶ C.obj m ↦ t.app k ≫ (C.obj m).map e.2) (C.map_id m)).trans
    (Category.id_comp _)

/-- The identification of the first row is that of the cells with the levels of their columns. -/
theorem zeroRowsIso_columnsIso (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (m : SegalGamma)
    (a : (Fin 1 → SimplexCategory)ᵒᵖ) :
    ((Codiagonal.rowCells C).obj m).map (Codiagonal.lineIso.app a.unop).inv.op ≫
        ((zeroRowsIso C).hom.app m).app (op (lineFunctor.obj (a.unop 0))) =
      ((columnsIso C).hom.app m).app (rowPlace.op.obj a) := by
  rw [columnsIso_app]
  change (C.obj m).map _ ≫ (C.obj m).map _ ≫ (C.obj m).map _ = _
  refine ((congrArg (_ ≫ ·) ((C.obj m).map_comp _ _).symm).trans
    ((C.obj m).map_comp _ _).symm).trans ?_
  refine congrArg (C.obj m).map (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- The unit of an extension by a constant first direction, at a length. -/
theorem rowsUnit_app_line (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (m : SegalGamma)
    (n : SimplexCategory) :
    ((Codiagonal.rowsUnit B).app m).app (op (lineFunctor.obj n)) =
      (Codiagonal.ofSquaresDiagram (Codiagonal.constantRows B)).app (m, op (lineFunctor.obj n)) :=
  (congrArg (· ≫ (Codiagonal.ofSquaresDiagram (Codiagonal.constantRows B)).app
      (m, op (lineFunctor.obj n))) ((B.obj m).map_id _)).trans (Category.id_comp _)

/-- A map restricted to the first row, at one level. -/
theorem rowCellsFunctor_map_app_app {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (η : A ⟶ B)
    (m : SegalGamma) (a : (Fin 1 → SimplexCategory)ᵒᵖ) :
    ((Codiagonal.rowCellsFunctor.map η).app m).app a = (η.app m).app (rowPlace.op.obj a) :=
  rfl

/-- On the first row the unit of the base is the unit of the rows followed by their totals. -/
theorem baseUnit_zeroRowUnit (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    Codiagonal.baseUnit (Codiagonal.rowCells C) ≫ zeroRowUnit C =
      Codiagonal.rowCellsFunctor.map (doubleUnit C) := by
  unfold zeroRowUnit
  refine NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun a ↦ ?_))
  have hψ : Codiagonal.baseUnit (Codiagonal.rowCells C) ≫
      (Codiagonal.constantColumnsFunctor ⋙ Codiagonal.totalFunctor).map (zeroRowsIso C).hom =
        (zeroRowsIso C).hom ≫ Codiagonal.baseUnit ((rowsAt C).obj zeroHeight) :=
    (baseUnit_naturality _).symm
  have hn := congrArg (· ≫ (zeroLengthIso (lastEntry.op ⋙ rowsAt C ⋙
    Codiagonal.constantColumnsFunctor ⋙ Codiagonal.totalFunctor)).hom ≫
      Functor.whiskerRight (Functor.whiskerRight ((flipFunctor _ _ _).map (baseRelabel C)) zeroGrid)
        lineEntry ≫ pointUnit (baseFamily C)) hψ
  refine (congrArg (fun t ↦ (t.app m).app a) ((Category.assoc _ _ _).symm.trans hn)).trans ?_
  refine (comp_pointUnit_app _ (baseRelabel C) m a).trans ?_
  refine ((congrArg (fun t ↦ _ ≫ t ≫ _) (comp_baseRelabel_app C _ m (op (a.unop 0)))).trans ?_)
  refine Eq.trans ?_ (rowCellsFunctor_map_app_app (doubleUnit C) m a).symm
  refine Eq.trans ?_ (doubleUnit_app C m (rowPlace.op.obj a)).symm
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) (zeroRowsIso_columnsIso C m a)).trans
    (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  exact (rowsUnit_app_line ((baseColumns C).obj (op (a.unop 0))) m ⦋0⦌).symm

end FusionFieldTheory.CosliceTwo
