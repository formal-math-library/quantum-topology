import Canon.CobordismGeneral.Values.Proofs.CapGood.Shapes
import Canon.CobordismGeneral.Values.Proofs.Reverse.Maps
import Canon.CobordismGeneral.Values.Proofs.Reverse.Model

/-!
# Reversed caps of one dimension less, read in three directions

A cap of the truncation of a target in `j + 3` directions with its last direction reversed is a
cap in the first two of the last three directions of the target, the second one backwards and the
last index zero.  It is universal exactly when it has a unit there.  A cap of the target itself is
read in the last two of the same three directions.

## Main definitions

* `CobordismGeneral.Values.reversedTwo j Z`: a diagram read in the first two of its last three
  directions, the second backwards, the last index being zero.
* `CobordismGeneral.Values.readReversed`: reversed maps, read in three directions.

## Main results

* `CobordismGeneral.Values.lastTwo_comp_revIndex`: reversing the last direction commutes with
  reading in the last two.
* `CobordismGeneral.Values.revReading_preimage_capClasses`: **the reversed universal caps.**
* `CobordismGeneral.Values.mk_mem_capClasses_iff_readEdge`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

/-- Reversing a later direction commutes with fixing the first index. -/
theorem fixIndex_comp_revIndex (q : SimplexCategory) {m : ℕ} (i : Fin m) :
    fixIndex q m ⋙ revIndex i.succ = revIndex i ⋙ fixIndex q m :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b f ↦ by
    erw [Category.id_comp, Category.comp_id]
    refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun k ↦ ?_))
    induction k using Fin.cases with
    | zero => exact revMap_of_ne _ _ (Fin.succ_ne_zero i).symm
    | succ k =>
      by_cases h : k = i
      · subst h
        exact (revMap_self _ _).trans (revMap_self k f.2.unop).symm
      · exact (revMap_of_ne _ _ fun e ↦ h (Fin.succ_inj.1 e)).trans
          (revMap_of_ne i f.2.unop h).symm

/-- Reversing the last direction commutes with reading in the last two. -/
theorem lastTwo_comp_revIndex (j : ℕ) :
    lastTwo j ⋙ revIndex (Fin.last (j + 1)) = revIndex (1 : Fin 2) ⋙ lastTwo j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change lastTwo j ⋙ (fixIndex (.mk 1) (j + 2) ⋙ revIndex (Fin.last (j + 1)).succ) =
      (revIndex (1 : Fin 2) ⋙ lastTwo j) ⋙ fixIndex (.mk 1) (j + 2)
    rw [fixIndex_comp_revIndex, ← ih]
    rfl

/-- A diagram read in the first two of its last three directions, the second backwards, the last
index being zero. -/
abbrev reversedTwo (j : ℕ) (Z : Local.Diagram (j + 3)) : Local.Diagram 2 :=
  revIndex (1 : Fin 2) ⋙ truncatedTwo j Z

/-- The reversed reading of the model of a complete target is complete. -/
theorem isSymmetricMonoidalComplete_reversedTwo_model {j : ℕ}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)} (hC : IsSymmetricMonoidalComplete C) :
    IsSymmetricMonoidalComplete (Functor.curry.obj (reversedTwo j (Local.model C))) :=
  isSymmetricMonoidalComplete_curry_revIndex 1
    (isSymmetricMonoidalComplete_truncatedTwo_model hC)

/-- The reversed reading is the reading of the reversal. -/
theorem lastTwo_revIndex_appendLast (j : ℕ) (Z : Local.Diagram (j + 3)) :
    lastTwo j ⋙ revIndex (Fin.last (j + 1)) ⋙ Slices.appendLast (j + 2) ⋙ Z =
      reversedTwo j Z := by
  change (lastTwo j ⋙ revIndex (Fin.last (j + 1))) ⋙ Slices.appendLast (j + 2) ⋙ Z = _
  rw [lastTwo_comp_revIndex]
  exact congrArg (fun G ↦ revIndex (1 : Fin 2) ⋙ G ⋙ Z) (lastTwo_comp_appendLast j)

/-- Maps out of a reversed cube read in one direction more are maps into the reversed reading. -/
def reversedMaps (j : ℕ) (W : Local.Diagram 2) (Z : Local.Diagram (j + 3)) :
    mapSpace (Slices.forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙ (cubeTwo j).obj W) Z ≅
      mapSpace W (reversedTwo j Z) :=
  (Canon.mapSpace.adjointIso ((Slices.appendLastAdjunction (j + 2)).whiskerLeft SSet.{0})
      (revIndex (Fin.last (j + 1)) ⋙ (cubeTwo j).obj W) Z).symm ≪≫
    (Canon.mapSpace.adjointIso ((revAdjunction (Fin.last (j + 1))).whiskerLeft SSet.{0})
      ((cubeTwo j).obj W) (Slices.appendLast (j + 2) ⋙ Z)).symm ≪≫
    cubeTwoMaps j W (revIndex (Fin.last (j + 1)) ⋙ Slices.appendLast (j + 2) ⋙ Z) ≪≫
      eqToIso (congrArg (mapSpace W) (lastTwo_revIndex_appendLast j Z))

/-- A map out of a reversed part of the configuration times the cube, in one direction more, read
in the first two of the last three directions, the second backwards. -/
abbrev readReversed (j : ℕ) (s : LowerSet (Local.Face 1 Local.pairIndex))
    (Z : Local.Diagram (j + 3)) :
    mapSpace (Slices.forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙ cubePart j s) Z ⟶
      mapSpace (Local.part s).toDiagram (reversedTwo j Z) :=
  (reversedMaps j (Local.part s).toDiagram Z).hom

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}

/-- **The reversed universal caps** of the truncation are the maps with a unit when read in the
first two of the last three directions, the second backwards. -/
theorem revReading_preimage_capClasses (hC : IsSymmetricMonoidalComplete C) :
    SSet.mapπ₀ (Slices.truncationReading C
        (revIndex (Fin.last (j + 1)) ⋙ cubePart j Local.pairCorner)) ⁻¹'
      (SSet.mapπ₀ (revReading (Fin.last (j + 1))
          (C ⋙ NUpleSimplicialSpace.truncation (j + 2) 1) (cubePart j Local.pairCorner)) ⁻¹'
        capClasses (isSymmetricMonoidalComplete_revTarget (Fin.last (j + 1))
          (Slices.isSymmetricMonoidalComplete_truncation hC))) =
      SSet.mapπ₀ (readReversed j Local.pairCorner (Local.model C)) ⁻¹'
        unitCorners (isSymmetricMonoidalComplete_reversedTwo_model hC) := by
  let D := C ⋙ NUpleSimplicialSpace.truncation (j + 2) 1
  let i := Fin.last (j + 1)
  let hD := Slices.isSymmetricMonoidalComplete_truncation hC
  let W := cubePart j Local.pairCorner
  let Z := Local.model C
  let r := Canon.InjectiveReplacement.reindex (Slices.appendLast (j + 2)) (Functor.uncurry.obj C)
  let φ : lastTwo j ⋙ revIndex i ⋙ Slices.appendLast (j + 2) ⋙ Z ⟶
      lastTwo j ⋙ Local.model ((revTarget i).obj D) :=
    Functor.whiskerLeft (lastTwo j) (Functor.whiskerLeft (revIndex i) r ≫ revComparison i D)
  have e := lastTwo_revIndex_appendLast j Z
  have hZ := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have hF : Canon.IsInjectivelyFibrant (lastTwo j ⋙ revIndex i ⋙ Slices.appendLast (j + 2) ⋙ Z) :=
    e ▸ isInjectivelyFibrant_revIndex 1 (isInjectivelyFibrant_truncatedTwo hZ)
  have hX : IsSymmetricMonoidalComplete
      (Functor.curry.obj (lastTwo j ⋙ revIndex i ⋙ Slices.appendLast (j + 2) ⋙ Z)) :=
    e.symm ▸ isSymmetricMonoidalComplete_reversedTwo_model hC
  have hφ : Canon.IsLevelwiseWeakEquivalence φ := fun d ↦
    (Bridge.isLevelwiseWeakEquivalence_reindex (Slices.appendLast (j + 2))
      (Functor.uncurry.obj C) ((revIndex i).obj ((lastTwo j).obj d))).comp
        (isLevelwiseWeakEquivalence_revComparison i D ((lastTwo j).obj d))
  have h := mapπ₀_preimage_unitCorners φ hX (isSymmetricMonoidalComplete_lastTwo_model
    (isSymmetricMonoidalComplete_revTarget i hD)) hF hφ
  rw [← mapπ₀_eqToHom_preimage Local.pairCorner (fun _ hW ↦ unitCorners hW) e hX
    (isSymmetricMonoidalComplete_reversedTwo_model hC)] at h
  let adj := (revAdjunction i).whiskerLeft SSet.{0}
  have key : Slices.truncationReading C (revIndex i ⋙ W) ≫ revReading i D W ≫
        readPart j Local.pairCorner (Local.model ((revTarget i).obj D)) =
      ((Canon.mapSpace.adjointIso ((Slices.appendLastAdjunction (j + 2)).whiskerLeft SSet.{0})
          (revIndex i ⋙ W) Z).inv ≫
        (Canon.mapSpace.adjointIso adj W (Slices.appendLast (j + 2) ⋙ Z)).inv ≫
          readPart j Local.pairCorner (revIndex i ⋙ Slices.appendLast (j + 2) ⋙ Z)) ≫
        mapSpace.postcomp (Local.part Local.pairCorner).toDiagram φ := by
    have hadj : mapSpace.postcomp (revIndex i ⋙ W) r ≫
          (Canon.mapSpace.adjointIso adj W (Local.model D)).inv =
        (Canon.mapSpace.adjointIso adj W (Slices.appendLast (j + 2) ⋙ Z)).inv ≫
          mapSpace.postcomp W (Functor.whiskerLeft (revIndex i) r) :=
      (Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2
        (Canon.mapSpace.postcomp_adjointIso adj W r).symm))
    simp only [Category.assoc]
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) hadj).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ readPart j Local.pairCorner _)
      (mapSpace.postcomp_comp W (Functor.whiskerLeft (revIndex i) r)
        (revComparison i D)).symm).trans ?_
    exact cubeTwoMaps_postcomp j _ _
  refine Set.ext fun c ↦ ?_
  have hc := Set.ext_iff.1 h
  simp only [Set.mem_preimage] at hc ⊢
  rw [capClasses, Set.mem_preimage, ← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply,
    ← Category.assoc, Category.assoc, key, SSet.mapπ₀_comp_apply, hc, ← SSet.mapπ₀_comp_apply]
  exact iff_of_eq (congrArg (fun f ↦ SSet.mapπ₀ f c ∈ _) (by
    simp only [reversedMaps, readReversed, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
      Category.assoc]
    rfl))

/-- A map of the target has a universal cap exactly when it has a unit read over an edge of the
first of the last three directions. -/
theorem mk_mem_capClasses_iff_readEdge (hC : IsSymmetricMonoidalComplete C)
    (hs : IsSymmetricMonoidalComplete
      (Functor.curry.obj (fixIndex (.mk 1) 2 ⋙ lastThree j ⋙ Local.model C)))
    (y : (mapSpace (cubePart (j + 1) Local.pairCorner) (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk y ∈ capClasses hC ↔
      IsUnitCorner ((readEdge j Local.pairCorner (Local.model C)).app (op ⦋0⦌) y) hs := by
  rw [mk_mem_capClasses_iff, readEdge, NatTrans.comp_app_apply]
  have key : ∀ {G G' : Local.Index 2 ⥤ Local.Index (j + 3)} (e : G = G')
      (u : (mapSpace (Local.part Local.pairCorner).toDiagram (G ⋙ Local.model C)) _⦋0⦌)
      (h : IsSymmetricMonoidalComplete (Functor.curry.obj (G ⋙ Local.model C)))
      (h' : IsSymmetricMonoidalComplete (Functor.curry.obj (G' ⋙ Local.model C))),
      IsUnitCorner ((eqToHom (congrArg (fun F ↦ mapSpace (Local.part Local.pairCorner).toDiagram
        (F ⋙ Local.model C)) e)).app (op ⦋0⦌) u) h' ↔ IsUnitCorner u h := by
    rintro G _ rfl u h h'
    exact Iff.rfl
  exact (key (fixIndex_comp_lastThree j).symm _ _ hs).symm

end CobordismGeneral.Values
