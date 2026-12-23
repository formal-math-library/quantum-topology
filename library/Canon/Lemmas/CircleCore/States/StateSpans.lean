/-
Pairs of states and pairs of double loops.
-/
import Canon.Lemmas.CircleCore.Labels.UnitStates
import Canon.Lemmas.CircleCore.States.ClosedEnds
import Canon.Lemmas.CircleCore.States.PairModels

/-!
# Pairs of states and pairs of double loops

In a model of the pairs of a symmetric monoidal 3-category there are states on the images of closed
curves, and strict double loops at the images of objects. The products with endomorphisms of the
unit that they define are those of 2-morphisms.

## Main definitions and results

* `AdditionalLemmas.CircleCore.stateSpan`, `AdditionalLemmas.CircleCore.stateSpanMap`: pairs of states.
* `AdditionalLemmas.CircleCore.loopSpan`, `AdditionalLemmas.CircleCore.loopSpanMap`: pairs of double loops.
* `AdditionalLemmas.CircleCore.stateSpan_side`, `AdditionalLemmas.CircleCore.loopSpan_side`: the second parts.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R R' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- Closed curves under strict functors that compose to the identity. -/
theorem objMap_loopCellsMap_of_comp {q : R ⟶ R'} {q' : R' ⟶ R} (h : q ≫ q' = 𝟙 R)
    (c : (loopCells (n := 1) R (1 : ℕ)).Obj) :
    objMap (loopCellsMap q') (objMap (loopCellsMap q) c) = c := by
  have key {r : R ⟶ R} (h : r = 𝟙 R) : objMap (loopCellsMap r) c = c := by
    subst h
    rfl
  exact key h

/-- The value of a closed curve under a strict functor, as a chain without steps. -/
theorem objMap_curve_of_eq {q : R ⟶ R'} {c : (loopCells (n := 1) R (1 : ℕ)).Obj}
    {c' : (loopCells (n := 1) R' (1 : ℕ)).Obj} (hc : objMap (loopCellsMap q) c = c') :
    objMap ((gridsHom (n := 1) q).app _) (curve c.1) = curve c'.1 :=
  hc ▸ objMap_gridsHom_curve q c

/-- The identity of the unit comes from `⟨0⟩`. -/
theorem idHom_gammaBase (e : (R.obj (0 : ℕ)).Obj) :
    objMap (homSpaceMapOfEq (𝟙 (R.obj (1 : ℕ))) rfl rfl)
      ((R.obj (1 : ℕ)).idHom (gammaBase R e (1 : ℕ))) =
    objMap (homSpaceMap (R.map (SegalGamma.unitHom (1 : ℕ))) e e) ((R.obj (0 : ℕ)).idHom e) :=
  (objMap_homSpaceMapOfEq_idHom (𝟙 (R.obj (1 : ℕ))) rfl).trans (objMap_homSpaceMap_idHom _ e).symm

theorem PairModel.subsingleton (M : PairModel R) (K L) :
    Subsingleton (((M.pairs.obj (0 : ℕ)).obj K).obj L) :=
  (M.point K L).some.instSubsingleton

variable (hR : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) (M : PairModel R)
  (e : (R.obj (0 : ℕ)).Obj)

section States

variable (e' : (M.pairs.obj (0 : ℕ)).Obj) (c : (loopCells (n := 1) R (1 : ℕ)).Obj)

/-- The 2-morphisms from the identity of the unit to a closed curve, and those of pairs. -/
abbrev curveSpan :=
  M.pairMaps.homSpan (objMap_gammaBase M.subsingleton e e' M.incl)
    (objMap_gammaBase M.subsingleton e e' M.incl)
    (objMap_loopCellsToHom hR M.subsingleton e e' M.incl
      (objMap_loopCellsMap_unitLoop (n := 1) M.subsingleton e e' M.incl))
    (objMap_loopCellsToHom hR M.subsingleton e e' M.incl (c := c) rfl)

/-- The states on a closed curve and on its image among the pairs. -/
def stateSpan : SpaceSpan (Fillings (n := 1) (curve c.1))
    (Fillings (n := 1) (curve (objMap (loopCellsMap M.incl) c).1))
    (closedTwo (R.map (SegalGamma.unitHom (1 : ℕ)))) where
  incl := fillingsMap (n := 1) M.incl (objMap_curve_of_eq rfl)
  first := fillingsMap (n := 1) (M.leg (SegalGamma.segalMorphism 2 1)) (objMap_curve_of_eq
    (objMap_loopCellsMap_of_comp (M.incl_comp_leg inclSecond_comp_segalMorphism_one) c))
  fold := fillingsMap (n := 1) (M.leg TensorCat.foldMorphism) (objMap_curve_of_eq
    (objMap_loopCellsMap_of_comp (M.incl_comp_leg inclSecond_comp_foldMorphism) c))
  side := Fillings.toTwoHom (n := 1) M.subsingleton e' _ ≫ (curveSpan hR M e e' c).side
  incl_first := fillingsMap_comp_eq_id _ (M.incl_comp_leg inclSecond_comp_segalMorphism_one) _ _
  incl_fold := fillingsMap_comp_eq_id _ (M.incl_comp_leg inclSecond_comp_foldMorphism) _ _

/-- **Products of states are those of 2-morphisms.** -/
def stateSpanMap : (stateSpan hR M e e' c).Map (curveSpan hR M e e' c) where
  base := Fillings.toTwoHom (n := 1) hR e c
  pair := Fillings.toTwoHom (n := 1) M.subsingleton e' _
  incl := (toTwoHom_comp hR M.subsingleton e e' M.incl rfl (objMap_curve_of_eq rfl)).symm
  first :=
    have h := objMap_loopCellsMap_of_comp (M.incl_comp_leg inclSecond_comp_segalMorphism_one) c
    toTwoHom_comp M.subsingleton hR e' e _ h (objMap_curve_of_eq h)
  fold :=
    have h := objMap_loopCellsMap_of_comp (M.incl_comp_leg inclSecond_comp_foldMorphism) c
    toTwoHom_comp M.subsingleton hR e' e _ h (objMap_curve_of_eq h)
  side := rfl

include hR in
/-- The second part of the image of a closed curve is the unit. -/
theorem objMap_loopCellsMap_leg_zero : objMap (loopCellsMap (M.leg (SegalGamma.segalMorphism 2 0)))
    (objMap (loopCellsMap M.incl) c) = unitLoop e := by
  let K := op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))
  have h := congrArg (fun t => (t.app K).app (op ⦋0⦌) c.1)
    ((M.incl_comp_leg_zero (1 : ℕ)).trans (R.map_comp _ _))
  exact Subtype.ext (h.trans (congrArg (((R.map (SegalGamma.unitHom (1 : ℕ))).app K).app (op ⦋0⦌))
    ((hR K _).elim _ _)))

/-- The second parts of pairs of states. -/
theorem stateSpan_side (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) :
    (stateSpan hR M e e' c).side = fillingsMap (n := 1) (M.leg (SegalGamma.segalMorphism 2 0))
        (objMap_curve_of_eq (objMap_loopCellsMap_leg_zero hR M e c)) ≫
      unitStates h₀ e (curve_unitLoop e h₀) ≫ toLoops ≫
        closedEnds (R.map (SegalGamma.unitHom (1 : ℕ))) rfl (idHom_gammaBase e)
          (idHom_gammaBase e) := by
  have h := objMap_loopCellsToHom_unitLoop (n := 0) (m := (1 : ℕ)) hR e
  have hi := (congrArg (objMap (homSpaceMapOfEq (𝟙 (R.obj (1 : ℕ))) rfl rfl)) h).trans
    (idHom_gammaBase e)
  have hc := objMap_loopCellsMap_leg_zero hR M e c
  have h₁ := homSide_comp_toClosedTwo M.pairMaps hR (objMap_gammaBase M.subsingleton e e' M.incl)
    (objMap_gammaBase M.subsingleton e e' M.incl)
    (objMap_loopCellsToHom hR M.subsingleton e e' M.incl
      (objMap_loopCellsMap_unitLoop (n := 1) M.subsingleton e e' M.incl))
    (objMap_loopCellsToHom hR M.subsingleton e e' M.incl (c := c) rfl) (e := e) rfl hi hi
    (objMap_gammaBase hR e' e (M.leg (SegalGamma.segalMorphism 2 0)))
    (objMap_gammaBase hR e' e (M.leg (SegalGamma.segalMorphism 2 0)))
    (objMap_loopCellsToHom M.subsingleton hR e' e _
      (objMap_loopCellsMap_unitLoop (n := 1) hR e' e _))
    (objMap_loopCellsToHom M.subsingleton hR e' e _ hc)
  have h₂ := toTwoHom_comp M.subsingleton hR e' e (M.leg (SegalGamma.segalMorphism 2 0)) hc
    (objMap_curve_of_eq hc)
  have h₃ := toTwoHom_unitLoop (n := 0) hR e h₀ h
  have h₄ := closedEnds_congr (u := R.map (SegalGamma.unitHom (1 : ℕ))) (e := e) rfl hi
    (idHom_gammaBase e) h
  have paste {C : Type _} [Category C] {A B D E F G H : C} {a : A ⟶ B} {s : B ⟶ D} {t : B ⟶ E}
      {k : E ⟶ D} {p : A ⟶ F} {l : F ⟶ E} {j : E ⟶ G} {k' : G ⟶ D} {v : F ⟶ H} {w : H ⟶ G}
      (h₁ : s = t ≫ k) (h₂ : a ≫ t = p ≫ l) (h₃ : l ≫ j = v ≫ w) (h₄ : j ≫ k' = k) :
      a ≫ s = p ≫ v ≫ w ≫ k' := by
    rw [h₁, reassoc_of% h₂, ← h₄, reassoc_of% h₃]
  exact paste h₁ h₂ h₃ h₄

end States

section Loops

variable {x : (R.obj (1 : ℕ)).Obj} {x' : (M.pairs.obj (1 : ℕ)).Obj}
  (hx : objMap (M.incl.app (1 : ℕ)) x = x')

/-- The endomorphisms of the identity of an object, and those of pairs. -/
abbrev idSpan :=
  M.pairMaps.homSpan hx hx (objMap_homSpaceMapOfEq_idHom _ hx) (objMap_homSpaceMapOfEq_idHom _ hx)

/-- The strict double loops and their images among the pairs. -/
def loopSpan : SpaceSpan (strictGrids x ⦋1⦌ ⦋1⦌) (strictGrids x' ⦋1⦌ ⦋1⦌)
    (closedTwo (R.map (SegalGamma.unitHom (1 : ℕ)))) where
  incl := strictGrids.push M.pairMaps.incl hx ⦋1⦌ ⦋1⦌
  first := strictGrids.push M.pairMaps.first (objMap_of_comp M.pairMaps.incl_first hx rfl) ⦋1⦌ ⦋1⦌
  fold := strictGrids.push M.pairMaps.fold (objMap_of_comp M.pairMaps.incl_fold hx rfl) ⦋1⦌ ⦋1⦌
  side := toLoops ≫ (idSpan M hx).side
  incl_first := strictGrids.push_comp_push_eq_id _ hx M.pairMaps.incl_first _ _ _
  incl_fold := strictGrids.push_comp_push_eq_id _ hx M.pairMaps.incl_fold _ _ _

/-- **Products of strict double loops are those of double loops.** -/
def loopSpanMap : (loopSpan M hx).Map (idSpan M hx) where
  base := toLoops
  pair := toLoops
  incl := by
    have h := toLoops_comp_loopMap M.pairMaps.incl hx
    unfold idSpan PairMaps.homSpan twoHomMap
    dsimp only [loopMap] at h ⊢
    exact h.symm
  first := by
    have h := toLoops_comp_loopMap M.pairMaps.first (objMap_of_comp M.pairMaps.incl_first hx rfl)
    unfold idSpan PairMaps.homSpan PairMaps.homRetract twoHomMap
    dsimp only [loopMap] at h ⊢
    exact h
  fold := by
    have h := toLoops_comp_loopMap M.pairMaps.fold (objMap_of_comp M.pairMaps.incl_fold hx rfl)
    unfold idSpan PairMaps.homSpan PairMaps.homRetract twoHomMap
    dsimp only [loopMap] at h ⊢
    exact h
  side := rfl

include hR in
/-- The second parts of pairs of strict double loops. -/
theorem loopSpan_side (hx' : objMap M.pairMaps.side x' = gammaBase R e (1 : ℕ)) :
    (loopSpan M hx).side = strictGrids.push M.pairMaps.side hx' ⦋1⦌ ⦋1⦌ ≫ toLoops ≫
      closedEnds (R.map (SegalGamma.unitHom (1 : ℕ))) rfl (idHom_gammaBase e)
        (idHom_gammaBase e) := by
  have h₁ := homSide_comp_toClosedTwo M.pairMaps hR hx hx (objMap_homSpaceMapOfEq_idHom _ hx)
    (objMap_homSpaceMapOfEq_idHom _ hx) (e := e) rfl (idHom_gammaBase e) (idHom_gammaBase e) hx' hx'
    (objMap_homSpaceMapOfEq_idHom _ hx') (objMap_homSpaceMapOfEq_idHom _ hx')
  have h₂ := toLoops_comp_loopMap M.pairMaps.side hx'
  have paste {C : Type _} [Category C] {A B D E F : C} {a : A ⟶ B} {s : B ⟶ D} {t : B ⟶ E}
      {k : E ⟶ D} {p : A ⟶ F} {l : F ⟶ E} (h₁ : s = t ≫ k) (h₂ : a ≫ t = p ≫ l) :
      a ≫ s = p ≫ l ≫ k := by
    rw [h₁, reassoc_of% h₂]
  exact paste h₁ h₂

end Loops

end AdditionalLemmas.CircleCore

end
