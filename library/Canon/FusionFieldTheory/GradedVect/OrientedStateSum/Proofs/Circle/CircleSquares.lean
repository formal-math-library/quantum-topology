/-
The circles of the arrows of the levels as shifted cells of vertical edges.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.StartValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.Surfaces
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.HeadedLift

/-!
# The circles of the arrows of the levels

The circle of an arrow of the levels over the grid without steps is its value along the identity
chain at the degenerate grid with one step in the second direction.  Read in the target it is the
shifted cell of the vertical edge of the element of the undercategory of the first two directions
under the arrow.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.chainCircle`: the values at the identity chain.
* `FusionFieldTheory.CosliceTwo.zeroEval`: the power by the grid without steps, evaluated.
* `FusionFieldTheory.CosliceTwo.π₀_mk_chainCircle`: **the circle of an arrow.**
* `FusionFieldTheory.CosliceTwo.exists_π₀_mk_closedCircle`: the circle of an arrow with ends.
* `FusionFieldTheory.CosliceTwo.pinnedι_circleArr`: the circle of a vertex of a family.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (lift)
open FusionFieldTheory.Codiagonal (pairIndex pairHom verEdge decalage decalageMap shiftLevels
  onLevels)
open FusionFieldTheory.CircleValue (decalageShift IsShiftedUpToPath)
open CobordismLow.Local (Index model)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

section Chains

variable {F G Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

/-- The values at the identity chain over the degenerate points. -/
def chainCircle (u : chainsTimes F ⟶ Y) :
    F.obj (op (zeroIndex 2)) ⟶ Y.obj (op (pairIndex ⦋0⦌ ⦋1⦌)) :=
  F.map (toZero (pairIndex ⦋0⦌ ⦋1⦌)).op ≫
    lift (SSet.const (X := F.obj _) (Y := chainsInto.obj (op (pairIndex ⦋0⦌ ⦋1⦌))) (𝟙 ⦋1⦌)) (𝟙 _) ≫
      u.app _

/-- Values after a map of diagrams. -/
theorem chainCircle_comp (α : F ⟶ G) (u : chainsTimes G ⟶ Y) :
    chainCircle (chainsInto ◁ α ≫ u) = α.app _ ≫ chainCircle u := by
  ext l x
  exact congrArg (fun t ↦ (u.app _).app l (_, t))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) l) x)

/-- Values which extend others along maps of families have their circles. -/
theorem chainCircle_app_of_comp_eq {J : Type} [SmallCategory J]
    {A B M W : J ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {i : A ⟶ B} {ρ : A ⟶ M}
    {Ψ : chainsFamily B ⟶ W} {v : chainsFamily M ⟶ W} (h : chainsMap i ≫ Ψ = chainsMap ρ ≫ v)
    (r : J) (x : ((A.obj r).obj (op (zeroIndex 2))) _⦋0⦌) :
    (chainCircle (Ψ.app r)).app (op ⦋0⦌) (((i.app r).app (op (zeroIndex 2))).app (op ⦋0⦌) x) =
      (chainCircle (v.app r)).app (op ⦋0⦌) (((ρ.app r).app (op (zeroIndex 2))).app (op ⦋0⦌) x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app ((chainCircle_comp (i.app r) (Ψ.app r)).symm.trans
    ((congrArg chainCircle (NatTrans.congr_app h r)).trans
      (chainCircle_comp (ρ.app r) (v.app r)))) (op ⦋0⦌)) x

end Chains

/-- Maps agree up to paths at a point in the component of one where they agree. -/
theorem π₀_mk_app_eq_of_component {A B Y : SSet.{0}} (j : A ⟶ B) (L R : B ⟶ Y) (a : A _⦋0⦌)
    (w : B _⦋0⦌) (ha : SSet.mapπ₀ j (SSet.π₀.mk a) = SSet.π₀.mk w)
    (h : SSet.π₀.mk ((j ≫ L).app (op ⦋0⦌) a) = SSet.π₀.mk ((j ≫ R).app (op ⦋0⦌) a)) :
    SSet.π₀.mk (L.app (op ⦋0⦌) w) = SSet.π₀.mk (R.app (op ⦋0⦌) w) :=
  (congrArg (SSet.mapπ₀ L) ha).symm.trans (h.trans (congrArg (SSet.mapπ₀ R) ha))

variable (Z : Canon.GammaSpace.{0} 3)

/-- A place over the grid without steps. -/
def overZero (l : Fin 3 → SimplexCategory) : l ⟶ gridIndex.obj (zeroIndex 2) := fun i ↦ match i with
  | 0 => SimplexCategory.const _ ⦋0⦌ 0
  | 1 => SimplexCategory.const _ ⦋0⦌ 0
  | 2 => SimplexCategory.const _ ⦋0⦌ 0

/-- There is one map of places to the grid without steps. -/
theorem hom_overZero {l : Fin 3 → SimplexCategory} (w : l ⟶ gridIndex.obj (zeroIndex 2)) :
    w = overZero l := by
  funext i
  fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- **The power by the grid without steps**, evaluated at its point. -/
def zeroEval : (gridPower Z).obj (op (zeroIndex 2)) ⟶ firstTwo.obj Z where
  app r :=
    { app := fun p ↦ gridCellValue Z r (𝟙 ((appendZeroFunctor 2 1).obj p.unop)) (overZero _)
      naturality := fun p p' u ↦ by
        have h := (map_gridCellValue Z r u.unop (𝟙 _) (overZero _)).trans
          (Eq.trans (congrArg₂ (gridCellValue Z r)
            ((Category.id_comp _).trans (Category.comp_id _).symm)
            (hom_overZero (_ ≫ overZero _)).symm)
            (gridCellValue_map Z r (𝟙 _) (overZero _) ((appendZeroFunctor 2 1).map u.unop)).symm)
        exact h }
  naturality r r' f := NatTrans.ext (funext fun p ↦
    map_label_gridCellValue Z f (𝟙 _) (overZero _))

/-- The place of the circle in the target. -/
abbrev circlePlace : (stepPlace ⦋1⦌).obj (pairIndex ⦋0⦌ ⦋1⦌) ⟶
    (appendZeroFunctor 2 1).obj (shiftLevels.obj (sidePlace ⦋1⦌)) :=
  chainPlace (p := sidePlace ⦋1⦌) (𝟙 ⦋1⦌) (pairIndex ⦋0⦌ ⦋1⦌) (𝟙 ⦋1⦌)

/-- The place of the circle in the target, backwards. -/
def circlePlaceInv : (appendZeroFunctor 2 1).obj (shiftLevels.obj (sidePlace ⦋1⦌)) ⟶
    (stepPlace ⦋1⦌).obj (pairIndex ⦋0⦌ ⦋1⦌) := fun i ↦ match i with
  | 0 => 𝟙 ⦋1⦌
  | 1 => 𝟙 ⦋1⦌
  | 2 => 𝟙 ⦋0⦌

/-- The two maps of places are inverse. -/
theorem circlePlaceInv_circlePlace : circlePlaceInv ≫ circlePlace = 𝟙 _ :=
  funext fun i ↦ match i with
    | 0 => Category.id_comp (𝟙 ⦋1⦌)
    | 1 => Category.id_comp (𝟙 ⦋1⦌)
    | 2 => SimplexCategory.isTerminalZero.hom_ext _ _

variable (m : ℕ)

/-- A cell at the place of the circle, in the replacement of the first two directions. -/
def circleCell : (stepCells Z m ⦋1⦌).obj (op (pairIndex ⦋0⦌ ⦋1⦌)) ⟶
    (onLevels shiftLevels ⋙ model (firstTwo.obj Z)).obj (Index.mk m (sidePlace ⦋1⦌)) :=
  Z.map (placeMap m circlePlaceInv) ≫
    (Canon.InjectiveReplacement.unit (Functor.uncurry.obj (firstTwo.obj Z))).app
      ((onLevels shiftLevels).obj (Index.mk m (sidePlace ⦋1⦌)))

/-- **The circle of the squares of the décalage** is the shifted cell. -/
theorem chainCircle_squareValue :
    chainCircle (squareValue Z m) ≫ circleCell Z m =
      (Functor.uncurry.map (decalageMap (zeroEval Z)) ≫ decalageShift (firstTwo.obj Z) ≫
        Functor.whiskerLeft (onLevels shiftLevels) (Canon.InjectiveReplacement.unit
          (Functor.uncurry.obj (firstTwo.obj Z)))).app (Index.mk m (sidePlace ⦋1⦌)) := by
  let q := pairIndex ⦋0⦌ ⦋1⦌
  let t : (gridPower Z).obj (op (zeroIndex 2)) ⟶ (gridPower Z).obj (op q) :=
    (gridPower Z).map (toZero q).op
  have h₁ : chainCircle (squareValue Z m) =
      (gridDecalage Z m (sidePlace ⦋1⦌)).map (toZero q).op ≫
        chainValue Z m (p := sidePlace ⦋1⦌) (𝟙 ⦋1⦌) (op q) (𝟙 ⦋1⦌) := by
    ext l x
    rfl
  have h₂ : (gridDecalage Z m (sidePlace ⦋1⦌)).map (toZero q).op ≫
        shiftCell Z m (sidePlace ⦋1⦌) (op q) =
      shiftCell Z m (sidePlace ⦋1⦌) (op (zeroIndex 2)) ≫
        (t.app (m : SegalGamma)).app (op (shiftLevels.obj (sidePlace ⦋1⦌))) :=
    hoPullback.map_fst _ _ _
      (NatTrans.congr_app (Codiagonal.decalageLeg_cellsOf t) ((m : SegalGamma), op (sidePlace _)))
      (NatTrans.congr_app (Codiagonal.unitLeg_cellsOf t) ((m : SegalGamma), op (sidePlace _)))
  have h₃ : chainCircle (squareValue Z m) = shiftCell Z m (sidePlace ⦋1⦌) (op (zeroIndex 2)) ≫
      gridCellValue Z m (𝟙 _) (overZero _) ≫ Z.map (placeMap m circlePlace) := by
    rw [h₁]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
    refine (gridPower_map_gridCellValue Z m (toZero q) _ _).trans ?_
    refine Eq.trans ?_ (gridCellValue_map Z m (𝟙 _) (overZero _) circlePlace).symm
    exact congrArg₂ (gridCellValue Z m) (Category.comp_id _).symm
      ((hom_overZero _).trans (hom_overZero _).symm)
  have h₄ : Z.map (placeMap m circlePlace) ≫ Z.map (placeMap m circlePlaceInv) = 𝟙 _ := by
    refine (Z.map_comp _ _).symm.trans ((congrArg Z.map ?_).trans (Z.map_id _))
    exact Prod.ext (Category.id_comp _) (congrArg Quiver.Hom.op circlePlaceInv_circlePlace)
  have h₅ : (Functor.uncurry.map (zeroEval Z)).app
        ((onLevels shiftLevels).obj (Index.mk m (sidePlace ⦋1⦌))) =
      gridCellValue Z m (𝟙 _) (overZero _) := rfl
  let η := (Canon.InjectiveReplacement.unit (Functor.uncurry.obj (firstTwo.obj Z))).app
    ((onLevels shiftLevels).obj (Index.mk m (sidePlace ⦋1⦌)))
  refine ((congrArg (· ≫ circleCell Z m) h₃).trans ?_).trans
    ((congrArg (· ≫ η) (NatTrans.congr_app (Codiagonal.decalageMap_decalageShift (zeroEval Z))
      (Index.mk m (sidePlace ⦋1⦌)))).symm.trans (Category.assoc _ _ _))
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (shiftCell Z m (sidePlace ⦋1⦌) (op (zeroIndex 2)) ≫ ·) ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (congrArg (· ≫ η) h₅).symm)
  refine congrArg (gridCellValue Z m (𝟙 _) (overZero _) ≫ ·) ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ η) h₄).trans (Category.id_comp _))

variable {Z}

variable {v : chainsFamily (gridModelFamily Z (sidePlace ⦋1⦌)) ⟶ stepFamily Z ⦋1⦌}
  {g : model (decalage (firstTwo.obj Z)) ⟶ onLevels shiftLevels ⋙ model (firstTwo.obj Z)}

/-- Values at the identity chain which are the squares on the décalages are, on the décalage, the
shifted cells. -/
theorem π₀_mk_chainCircle_strict (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hv : chainsMap (toGridModelFamily Z (sidePlace ⦋1⦌)) ≫ v = squareFamily Z)
    (hg : IsShiftedUpToPath g)
    (a : (((decalage ((gridPower Z).obj (op (zeroIndex 2)))).obj (m : SegalGamma)).obj
      (op (sidePlace ⦋1⦌))) _⦋0⦌) :
    SSet.π₀.mk ((((Codiagonal.toLevels (decalage ((gridPower Z).obj (op (zeroIndex 2)))) m).app
        (op (sidePlace ⦋1⦌))) ≫ chainCircle (v.app (m : SegalGamma)) ≫ circleCell Z m).app
          (op ⦋0⦌) a) =
      SSet.π₀.mk ((((Codiagonal.toLevels (decalage ((gridPower Z).obj (op (zeroIndex 2)))) m).app
        (op (sidePlace ⦋1⦌))) ≫ (Codiagonal.modelMap (decalageMap (zeroEval Z))).app
          (Index.mk m (sidePlace ⦋1⦌)) ≫ g.app (Index.mk m (sidePlace ⦋1⦌))).app (op ⦋0⦌) a) := by
  let C := firstTwo.obj Z
  let d := Index.mk m (sidePlace ⦋1⦌)
  have e₂ : (toGridModel Z m (sidePlace ⦋1⦌)).app (op (zeroIndex 2)) ≫
      chainCircle (v.app (m : SegalGamma)) = chainCircle (squareValue Z m) :=
    (chainCircle_comp _ _).symm.trans (congrArg chainCircle
      (NatTrans.congr_app hv (m : SegalGamma)))
  have hk : ∀ q, SSet.KanComplex ((onLevels shiftLevels ⋙ model C).obj q) := fun q ↦
    (Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete
        (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation
          (HigherCat.Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ))).kan x).kanComplex_obj _
  have hL : (Codiagonal.toLevels (decalage ((gridPower Z).obj (op (zeroIndex 2)))) m).app
      (op (sidePlace ⦋1⦌)) ≫ chainCircle (v.app (m : SegalGamma)) ≫ circleCell Z m =
      (Functor.uncurry.map (decalageMap (zeroEval Z))).app d ≫ (decalageShift C ≫
        Functor.whiskerLeft (onLevels shiftLevels)
          (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))).app d :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ circleCell Z m) e₂).trans
      (chainCircle_squareValue Z m))
  have hR : (Codiagonal.toLevels (decalage ((gridPower Z).obj (op (zeroIndex 2)))) m).app
      (op (sidePlace ⦋1⦌)) ≫ (Codiagonal.modelMap (decalageMap (zeroEval Z))).app d ≫ g.app d =
      (Functor.uncurry.map (decalageMap (zeroEval Z))).app d ≫
        (Canon.InjectiveReplacement.unit _ ≫ g).app d :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.app d) (NatTrans.congr_app
      (Canon.InjectiveReplacement.unit_map (Functor.uncurry.map (decalageMap (zeroEval Z))))
        d)).trans (Category.assoc _ _ _))
  rw [hL, hR]
  have key := π₀_mk_app_eq_of_sameClass
    (Canon.InjectiveReplacement.isInjectivelyFibrant hk) hg (j := d)
    (((Functor.uncurry.map (decalageMap (zeroEval Z))).app d).app (op ⦋0⦌) a)
  exact ((((Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit
      (onLevels shiftLevels ⋙ model C) d)).bijective_mapπ₀).1
        (a₁ := SSet.π₀.mk _) (a₂ := SSet.π₀.mk _) key).symm

/-- Values at the identity chain which are the squares on the décalages are the shifted cells, up
to paths. -/
theorem π₀_mk_chainCircle_edge (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hv : chainsMap (toGridModelFamily Z (sidePlace ⦋1⦌)) ≫ v = squareFamily Z)
    (hg : IsShiftedUpToPath g)
    (w : ((gridModel Z m (sidePlace ⦋1⦌)).obj (op (zeroIndex 2))) _⦋0⦌) :
    SSet.π₀.mk ((circleCell Z m).app (op ⦋0⦌)
        ((chainCircle (v.app (m : SegalGamma))).app (op ⦋0⦌) w)) =
      SSet.π₀.mk ((g.app (Index.mk m (sidePlace ⦋1⦌))).app (op ⦋0⦌)
        (((Codiagonal.modelMap (decalageMap (zeroEval Z))).app (Index.mk m (sidePlace ⦋1⦌))).app
          (op ⦋0⦌) w)) := by
  let j := Codiagonal.toLevels (decalage ((gridPower Z).obj (op (zeroIndex 2)))) m
  obtain ⟨a, ha⟩ := ((Codiagonal.isWeakEquivalence_toLevels
    (decalage ((gridPower Z).obj (op (zeroIndex 2)))) m (op (sidePlace ⦋1⦌))).bijective_mapπ₀).2
      (SSet.π₀.mk w)
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  exact π₀_mk_app_eq_of_component (j.app (op (sidePlace ⦋1⦌)))
    (chainCircle (v.app (m : SegalGamma)) ≫ circleCell Z m)
    ((Codiagonal.modelMap (decalageMap (zeroEval Z))).app (Index.mk m (sidePlace ⦋1⦌)) ≫
      g.app (Index.mk m (sidePlace ⦋1⦌))) a w ha (π₀_mk_chainCircle_strict m hZ hv hg a)

omit v in
/-- **The circle of an arrow.** Values along chains read at the vertical edges give at a strict
arrow of the levels over the grid without steps the shifted cell of the vertical edge of its
element of the undercategory of the first two directions, up to a path. -/
theorem π₀_mk_chainCircle (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    {Ψ : chainsFamily (levelsFamily Z ⦋1⦌) ⟶ stepFamily Z ⦋1⦌} (hΨ : IsEdgeRead Z Ψ)
    (hg : IsShiftedUpToPath g)
    (x : ((((levels Z).obj (op ⦋1⦌)).obj (m : SegalGamma)).obj (op (zeroIndex 2))) _⦋0⦌) :
    SSet.π₀.mk ((circleCell Z m).app (op ⦋0⦌) ((chainCircle (Ψ.app (m : SegalGamma))).app (op ⦋0⦌)
        (((Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) m).app (op (zeroIndex 2))).app
          (op ⦋0⦌) x))) =
      SSet.π₀.mk ((g.app (Index.mk m (sidePlace ⦋1⦌))).app (op ⦋0⦌)
        (((Codiagonal.modelMap (decalageMap (zeroEval Z))).app (Index.mk m (sidePlace ⦋1⦌))).app
          (op ⦋0⦌) (((((toUnder Z).app (op ⦋1⦌)).app (m : SegalGamma) ≫ sideEdge Z m).app
            (op (zeroIndex 2))).app (op ⦋0⦌) x))) := by
  obtain ⟨v, hv, hΨ⟩ := hΨ
  refine Eq.trans ?_ (π₀_mk_chainCircle_edge m hZ hv hg _)
  exact congrArg (fun y ↦ SSet.π₀.mk ((circleCell Z m).app (op ⦋0⦌) y))
    (chainCircle_app_of_comp_eq hΨ (m : SegalGamma) x)

omit v in
/-- **The circle of an arrow with ends**: the value at the identity chain of values in the class
of the squares is, up to a path, the shifted cell of the vertical edge of the element of the
undercategory under a strict arrow in the component of the arrow. -/
theorem exists_π₀_mk_closedCircle (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z)
    (x₀ : ((levelsModel Z 0 ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌)
    {u : chainsTimes (endsDomain Z m (unitObject x₀ m)) ⟶ stepCells Z m ⦋1⦌}
    {Ψ : chainsFamily (levelsFamily Z ⦋1⦌) ⟶ stepFamily Z ⦋1⦌} (hΨ : IsEdgeRead Z Ψ)
    (h : SameClass u (chainsInto ◁ endsArrow Z m (unitObject x₀ m) ≫ Ψ.app (m : SegalGamma)))
    (hg : IsShiftedUpToPath g)
    (z : ((endsDomain Z m (unitObject x₀ m)).obj (op (zeroIndex 2))) _⦋0⦌) :
    ∃ x : ((((levels Z).obj (op ⦋1⦌)).obj (m : SegalGamma)).obj (op (zeroIndex 2))) _⦋0⦌,
      SSet.π₀.mk (((Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) m).app
          (op (zeroIndex 2))).app (op ⦋0⦌) x) =
        SSet.π₀.mk (((endsArrow Z m (unitObject x₀ m)).app (op (zeroIndex 2))).app (op ⦋0⦌) z) ∧
      SSet.π₀.mk ((circleCell Z m).app (op ⦋0⦌) ((chainCircle u).app (op ⦋0⦌) z)) =
        SSet.π₀.mk ((g.app (Index.mk m (sidePlace ⦋1⦌))).app (op ⦋0⦌)
          (((Codiagonal.modelMap (decalageMap (zeroEval Z))).app (Index.mk m (sidePlace ⦋1⦌))).app
            (op ⦋0⦌) (((((toUnder Z).app (op ⦋1⦌)).app (m : SegalGamma) ≫ sideEdge Z m).app
              (op (zeroIndex 2))).app (op ⦋0⦌) x))) := by
  obtain ⟨x, hx⟩ := (Codiagonal.isWeakEquivalence_toLevels ((levels Z).obj (op ⦋1⦌)) m
    (op (zeroIndex 2))).bijective_mapπ₀.2
      (SSet.π₀.mk (((endsArrow Z m (unitObject x₀ m)).app (op (zeroIndex 2))).app (op ⦋0⦌) z))
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
  refine ⟨x, hx, Eq.trans ?_ (π₀_mk_chainCircle m hZ hΨ hg x)⟩
  have h₁ := π₀_mk_app_eq_of_sameClass (isInjectivelyFibrant_stepCells m hZ' ⦋1⦌) h
    (j := op (pairIndex ⦋0⦌ ⦋1⦌))
    (show ((chainsTimes (endsDomain Z m (unitObject x₀ m))).obj (op (pairIndex ⦋0⦌ ⦋1⦌))) _⦋0⦌
      from (𝟙 ⦋1⦌, ((endsDomain Z m (unitObject x₀ m)).map
        (toZero (pairIndex ⦋0⦌ ⦋1⦌)).op).app (op ⦋0⦌) z))
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (chainCircle_comp (endsArrow Z m (unitObject x₀ m)) (Ψ.app (m : SegalGamma))) (op ⦋0⦌)) z
  exact (congrArg (SSet.mapπ₀ (circleCell Z m)) (h₁.trans (congrArg SSet.π₀.mk h₂))).trans
    (congrArg (SSet.mapπ₀ (chainCircle (Ψ.app (m : SegalGamma)) ≫ circleCell Z m)) hx.symm)

omit v g in
/-- The circle of a vertex of a family is the value at the identity chain of its point there. -/
theorem pinnedι_circleArr {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (V : SquareValues F Y)
    {N : ℕ} (D : RectangleData F ⦋N⦌) {hW : IsMarked (pinnedMark (stepSpace Y))}
    (f i : Fin (N + 1)) (hi : i ≤ f)
    (h : Codiagonal.IsBelow (SimplexCategory.const ⦋0⦌ ⦋N⦌ f) (SimplexCategory.const ⦋0⦌ ⦋N⦌ i))
    (hp : pairIndex ⦋0⦌ ⦋0⦌ = zeroIndex 2) :
    (((pinnedι (stepSpace Y)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (V.circleArr (hW := hW) D f i hi).edge =
      (chainCircle V.value).app (op ⦋0⦌) ((F.map (eqToHom hp.symm).op).app (op ⦋0⦌)
        (D.point (SimplexCategory.const ⦋0⦌ ⦋N⦌ f) (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) h)) := by
  refine (pinnedι_pinPoint _).trans (congrArg (V.valueAt (q := op (pairIndex ⦋0⦌ ⦋1⦌)) (𝟙 ⦋1⦌)) ?_)
  refine Eq.trans (Eq.trans (D.point_congr (Category.id_comp _).symm
    (SimplexCategory.const_comp ⦋1⦌ (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) 0).symm _ _)
      (D.map_point _ _ h (𝟙 _) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).symm) ?_
  refine Eq.trans (congrArg (fun t ↦ (F.map t).app (op ⦋0⦌) _) ?_)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) (op ⦋0⦌)) _)
  refine Quiver.Hom.unop_inj (funext fun j ↦ ?_)
  fin_cases j <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

end FusionFieldTheory.CosliceTwo
