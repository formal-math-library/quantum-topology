/-
The closed cells at the units in the hubs, naturally in the label.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedHub
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ValuesMap

/-!
# The closed cells at the units in the hubs

At the image of one cell of the unit the cells closed at its ends are read in the relative cells
of the unit of every label with no path chosen, so a change of label commutes with the reading,
exactly: with the projection to the cells, the weak equivalences and the point.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.labelSteps`, `closedLabel`: the maps of a change of label.
* `FusionFieldTheory.CosliceTwo.hubLabel`: **the reading at a label.**
* `FusionFieldTheory.CosliceTwo.closedLabel_hubLabel`: **it is natural in the label.**
* `FusionFieldTheory.CosliceTwo.hubLabel_toCell`, `isWeakEquivalence_hubLabel`,
  `closedStepsPoint_hubLabel`: the cells, the equivalences, the point.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3}

/-- Maps out of the label zero are equal. -/
theorem unitHom_comp {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)) :
    SegalGamma.unitHom (m : ℕ) ≫ f = SegalGamma.unitHom (m' : ℕ) :=
  SegalGamma.hom_zero_ext _ _

variable (Z) in
/-- A change of label on the cells with fixed steps in the first direction. -/
abbrev labelSteps {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)) (n : SimplexCategory) :
    stepCells Z m n ⟶ stepCells Z m' n :=
  (stepFamily Z n).map f

variable {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ))

/-- A change of label carries the cells of the unit to those of the unit. -/
theorem stepsUnit_labelSteps (n : SimplexCategory) :
    stepsUnit Z m n ≫ labelSteps Z f n = stepsUnit Z m' n :=
  NatTrans.ext (funext fun _ ↦ (Z.map_comp _ _).symm.trans (congrArg Z.map (Prod.ext
    ((HigherCat.Bridge.toCanonGamma.map_comp _ _).symm.trans
      (congrArg HigherCat.Bridge.toCanonGamma.map (unitHom_comp f))) (Category.id_comp _))))

/-- A change of label commutes with currying. -/
theorem labelSteps_hubIso (n : SimplexCategory) :
    labelSteps Z f n ≫ (hubIso Z m' n).hom = (hubIso Z m n).hom ≫
      Functor.whiskerLeft hubPlace.op ((curryMap ((HigherCat.Bridge.ofGammaSpace Z).map f)).app
        (op n)) :=
  NatTrans.ext (funext fun _ ↦ (Z.map_comp _ _).symm.trans ((congrArg Z.map
    (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))).trans (Z.map_comp _ _)))

/-- A change of label commutes with the ends. -/
theorem labelSteps_stepEnds :
    stepEnds Z m ≫ (labelSteps Z f ⦋0⦌ ⊗ₘ labelSteps Z f ⦋0⦌) =
      labelSteps Z f ⦋1⦌ ≫ stepEnds Z m' := by
  have h : ∀ e, endCells Z m e ≫ labelSteps Z f ⦋0⦌ = labelSteps Z f ⦋1⦌ ≫ endCells Z m' e :=
    fun e ↦ NatTrans.ext (funext fun q ↦ (Z.map_comp _ _).symm.trans ((congrArg Z.map
      (Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))).trans (Z.map_comp _ _)))
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [stepEnds, h]

variable (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌)

/-- A change of label carries the ends of the point to those of the point. -/
theorem pointMapOf_labelSteps :
    pointMapOf _ (endsPoint m (unitStep y m)) ≫ (labelSteps Z f ⦋0⦌ ⊗ₘ labelSteps Z f ⦋0⦌) =
      𝟙 _ ≫ pointMapOf _ (endsPoint m' (unitStep y m')) := by
  rw [Category.id_comp, pointMapOf_comp]
  refine congrArg (pointMapOf _) ?_
  refine (congrArg (fun t ↦ (t.app (op (zeroIndex 2))).app (op ⦋0⦌) (unitStep y m))
    (labelSteps_stepEnds f)).trans ?_
  exact congrArg (fun t ↦ ((t ≫ stepEnds Z m').app (op (zeroIndex 2))).app (op ⦋0⦌) y)
    (stepsUnit_labelSteps f ⦋1⦌)

/-- **A change of label on the cells closed at the images of a cell of the unit.** -/
abbrev closedLabel : closedSteps m (unitStep y m) ⟶ closedSteps m' (unitStep y m') :=
  (closedFamily y).map f

variable (m) in
/-- **The reading of the closed cells at a label in its hub.** -/
def hubLabel : stepSpace (closedSteps m (unitStep y m)) ⟶
    (relHom ((HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (m : ℕ)))).cells 1 :=
  hubReading (closedHubMap (m := m) (y := y) (p := endsPoint m (unitStep y m)) rfl)

/-- The square of a change of label at the units. -/
theorem unit_comp_map :
    (HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (m : ℕ)) ≫
        (HigherCat.Bridge.ofGammaSpace Z).map f =
      𝟙 _ ≫ (HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (m' : ℕ)) := by
  rw [Category.id_comp, ← Functor.map_comp, unitHom_comp]

/-- Currying commutes with a change of label. -/
theorem closedLabel_closedHubMap :
    closedLabel f y ≫ closedHubMap (p := endsPoint m' (unitStep y m')) rfl =
      closedHubMap (p := endsPoint m (unitStep y m)) rfl ≫ Functor.whiskerLeft hubPlace.op
        (relHomMap (𝟙 _) ((HigherCat.Bridge.ofGammaSpace Z).map f) (unit_comp_map f)) := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  let A := HigherCat.Bridge.ofGammaSpace Z
  let k := hubPlace.op.obj q
  let v := ((curryMap (A.map f)).app (op ⦋0⦌) ⊗ₘ (curryMap (A.map f)).app (op ⦋0⦌)).app k
  let i := ((curryMap (𝟙 (A.obj (0 : ℕ)))).app (op ⦋0⦌) ⊗ₘ
    (curryMap (𝟙 (A.obj (0 : ℕ)))).app (op ⦋0⦌)).app k
  have hg : ((curryMap (A.map (SegalGamma.unitHom (m : ℕ)))).app (op ⦋0⦌) ⊗ₘ
        (curryMap (A.map (SegalGamma.unitHom (m : ℕ)))).app (op ⦋0⦌)) ≫
      ((curryMap (A.map f)).app (op ⦋0⦌) ⊗ₘ (curryMap (A.map f)).app (op ⦋0⦌)) =
      ((curryMap (𝟙 (A.obj (0 : ℕ)))).app (op ⦋0⦌) ⊗ₘ
        (curryMap (𝟙 (A.obj (0 : ℕ)))).app (op ⦋0⦌)) ≫
      ((curryMap (A.map (SegalGamma.unitHom (m' : ℕ)))).app (op ⦋0⦌) ⊗ₘ
        (curryMap (A.map (SegalGamma.unitHom (m' : ℕ)))).app (op ⦋0⦌)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ← NatTrans.comp_app,
      ← NatTrans.comp_app, ← curryMap_comp, ← curryMap_comp, unit_comp_map f]
  change hoPullback.map _ _ _ (NatTrans.congr_app (labelSteps_stepEnds f) q)
      (NatTrans.congr_app (pointMapOf_labelSteps f y) q) ≫
    hoPullback.map _ _ _ (NatTrans.congr_app (stepEnds_hubIso Z m') q)
      (NatTrans.congr_app (pointMapOf_hubIso Z m' y rfl) q) =
    hoPullback.map _ _ _ (NatTrans.congr_app (stepEnds_hubIso Z m) q)
      (NatTrans.congr_app (pointMapOf_hubIso Z m y rfl) q) ≫
    hoPullback.map (((curryMap (A.map f)).app (op ⦋1⦌)).app k) i v
      (NatTrans.congr_app (ends_comp_tensorHom (A.map f)) k) (NatTrans.congr_app hg k)
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans (Eq.trans ?_
    (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  refine hoPullback.map_congr _ _ ?_ ?_ ?_
  · exact NatTrans.congr_app (labelSteps_hubIso f ⦋1⦌) q
  · rw [CategoryTheory.NatTrans.id_app, Category.id_comp]
    refine (Category.comp_id _).symm.trans (congrArg ((unitEnds Z y).app q ≫ ·) ?_)
    refine (NatTrans.congr_app (?_ : ((curryMap (𝟙 (A.obj (0 : ℕ)))).app (op ⦋0⦌) ⊗ₘ
      (curryMap (𝟙 (A.obj (0 : ℕ)))).app (op ⦋0⦌)) = 𝟙 _) k).symm
    rw [curryMap_id]
    simp
  · have h := NatTrans.congr_app (labelSteps_hubIso (Z := Z) f ⦋0⦌) q
    exact (tensorHom_comp_tensorHom _ _ _ _).trans ((congrArg₂ (· ⊗ₘ ·) h h).trans
      (tensorHom_comp_tensorHom _ _ _ _).symm)

/-- **The reading is natural in the label.** -/
theorem closedLabel_hubLabel :
    stepSpaceMap (closedLabel f y) ≫ hubLabel m' y = hubLabel m y ≫ HigherCat.Bridge.cellsMap 1
      (relHomMap (𝟙 _) ((HigherCat.Bridge.ofGammaSpace Z).map f) (unit_comp_map f)) := by
  refine NatTrans.ext (funext fun s ↦ NatTrans.ext (funext fun a ↦ ?_))
  let φ := relHomMap (𝟙 _) ((HigherCat.Bridge.ofGammaSpace Z).map f) (unit_comp_map f)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (NatTrans.congr_app
    (closedLabel_closedHubMap f y) (op (pairIndex a.unop s.unop)))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (φ.naturality (hubShift s.unop a.unop).hom.op).symm).trans (Category.assoc _ _ _).symm)))

/-- The reading keeps the cells. -/
theorem hubLabel_toCell (s a : SimplexCategoryᵒᵖ) :
    ((hubLabel m y).app s).app a ≫ relLooping.toCell 1 (n := 2)
        ((HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (m : ℕ)))
        ((cellIndexFunctor 1 2).obj (s.unop, a.unop)) =
      (hoPullbackFunctor.fst (stepEnds Z m) (pointMapOf _ (endsPoint m (unitStep y m)))).app
          (op (pairIndex a.unop s.unop)) ≫
        Z.map (placeMap m (hubCellPlace s.unop a.unop)) := by
  refine (hubReading_toCell _ s a).trans ((congrArg (· ≫ _) (closedHubMap_fst _ _)).trans
    ((Category.assoc _ _ _).trans ?_))
  refine congrArg (_ ≫ ·) ((Z.map_comp _ _).symm.trans (congrArg Z.map ?_))
  exact Prod.ext (Category.id_comp _) rfl

/-- The reading is by weak equivalences. -/
theorem isWeakEquivalence_hubLabel (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z) (s a : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((hubLabel m y).app s).app a) :=
  isWeakEquivalence_hubReading (fun q ↦ isWeakEquivalence_closedHubMap _ hZ hZ' q) s a

/-- A point with constant paths is the lift of its value. -/
theorem hoPullbackMk_pointMapOf {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (g : F ⟶ Y)
    (o : (F.obj (op (zeroIndex 2))) _⦋0⦌)
    (p : (Y.obj (op (zeroIndex 2))) _⦋0⦌)
    (h₀ : (pointMapOf Y p ≫ constPaths Y) ≫ Canon.pathDiagram.eval Y 0 = pointMapOf F o ≫ g)
    (h₁ : (pointMapOf Y p ≫ constPaths Y) ≫ Canon.pathDiagram.eval Y 1 = 𝟙 _ ≫ pointMapOf Y p)
    (w : SSet.const o ≫ g.app (op (zeroIndex 2)) = 𝟙 _ ≫ (pointMapOf Y p).app _) :
    (hoPullbackMk _ _ _ h₀ h₁).app (op (zeroIndex 2)) = hoPullback.lift w := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · exact ((NatTrans.congr_app (hoPullbackMk_fst _ _ _ h₀ h₁) _).trans (pointMapOf_zero _)).trans
      (hoPullback.lift_fst _).symm
  · exact CartesianMonoidalCategory.toUnit_unique _ _
  · refine (NatTrans.congr_app (hoPullbackMk_path _ _ _ h₀ h₁) _).trans
      (Eq.trans ?_ (hoPullback.lift_path _).symm)
    exact congrArg (· ≫ (constPaths Y).app (op (zeroIndex 2)))
      ((Category.id_comp _).symm.trans w.symm)

/-- The reading carries the point to the cell of the unit. -/
theorem closedStepsPoint_hubLabel :
    (closedStepsPoint m (unitStep y m)).app (op (zeroIndex 2)) ≫
        (closedHubMap (p := endsPoint m (unitStep y m)) rfl).app (op (zeroIndex 2)) =
      (SSet.const y ≫ (hubIso Z 0 ⦋1⦌).hom.app (op (zeroIndex 2))) ≫
        (relUnit ((HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (m : ℕ)))).app
          (hubPlace.op.obj (op (zeroIndex 2))) := by
  let u := (HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (m : ℕ))
  let k := hubPlace.op.obj (op (zeroIndex 2))
  have w₀ : SSet.const (unitStep y m) ≫ (stepEnds Z m).app (op (zeroIndex 2)) =
      𝟙 _ ≫ (pointMapOf _ (endsPoint m (unitStep y m))).app (op (zeroIndex 2)) :=
    (SSet.const_comp _ _).trans ((pointMapOf_zero _).symm.trans (Category.id_comp _).symm)
  have w : ((curryMap u).app (op ⦋1⦌)).app k ≫ (ends _).app k =
      ((HigherCat.Bridge.ofGammaSpace Z).obj (0 : ℕ)).ends.app k ≫
        ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app k :=
    NatTrans.congr_app (ends_comp_tensorHom u).symm k
  refine (congrArg (· ≫ _) (hoPullbackMk_pointMapOf (stepEnds Z m) (unitStep y m) _
    (by rw [Category.assoc, constPaths_eval, Category.comp_id, pointMapOf_comp])
    (by rw [Category.assoc, constPaths_eval, Category.comp_id, Category.id_comp]) w₀)).trans ?_
  change _ = _ ≫ hoPullback.lift w
  refine Eq.trans ?_ (hoPullback.comp_lift w _).symm
  refine (hoPullback.lift_map w₀ _ _ _ (NatTrans.congr_app (stepEnds_hubIso Z m) _)
    (NatTrans.congr_app (pointMapOf_hubIso Z m y rfl) _)).trans ?_
  refine hoPullback.lift_congr _ ?_ ?_
  · change SSet.const (((stepsUnit Z m ⦋1⦌).app (op (zeroIndex 2))).app (op ⦋0⦌) y) ≫ _ = _
    rw [← SSet.const_comp y ((stepsUnit Z m ⦋1⦌).app (op (zeroIndex 2))), Category.assoc,
      Category.assoc]
    exact congrArg (_ ≫ ·) (NatTrans.congr_app (stepsUnit_hubIso Z m ⦋1⦌) _)
  · refine (Category.id_comp _).trans ?_
    exact (congrArg (· ≫ _) (pointMapOf_zero y)).trans (Category.assoc _ _ _).symm

end FusionFieldTheory.CosliceTwo
