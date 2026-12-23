/-
The values of the states in a fixed sheet keep scalars.
-/
import Canon.Lemmas.CircleCore.Fillings.TwoHom
import Canon.Lemmas.CircleCore.States.StateSpans
import Canon.Lemmas.CircleCore.States.StateValues

/-!
# The values of states keep scalars

The states on a closed curve form a space of 2-morphisms of a symmetric monoidal 3-category, so the
double endomorphisms of the unit act on their 3-morphisms. States in the well of a sheet give double
loops at the object of the sheet, and this keeps the products with those endomorphisms: it is
natural in the 3-category, hence also works for the pairs of a morphism and an endomorphism of the
unit.

## Main results

* `AdditionalLemmas.CircleCore.WellSheet.isUnitMultiple`: the values of states keep scalars.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion
open Published3 (IsInjectivelyFibrant)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

open SpaceSpan (hoSquare hoTriangle)

namespace WellSheet

/-- Sheets with wells are equal if their cells are. -/
theorem ext {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2)} {x : (R.obj (1 : ℕ)).Obj}
    {b : ℕ} {s : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋b⦌)).Obj} {D D' : WellSheet x s}
    (h : D.floor = D'.floor) (h' : D.sheet = D'.sheet) : D = D' := by
  cases D
  cases D'
  subst h h'
  rfl

variable {R R' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x : (R.obj (1 : ℕ)).Obj} {b : ℕ}
  {s : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋b⦌)).Obj} (D : WellSheet x s)

/-- Strict functors that compose to the identity do so on sheets with wells. -/
theorem push_push_eq {q : R ⟶ R'} {q' : R' ⟶ R} (h : q ≫ q' = 𝟙 R) {x' : (R'.obj (1 : ℕ)).Obj}
    {s' : ((grids R').obj ((1 : ℕ), op ⦋1⦌, op ⦋b⦌)).Obj} (hx hx' hs hs') :
    (D.push q (x' := x') (s' := s') hx hs).push q' hx' hs' = D := by
  have key {r : R ⟶ R} (h : r = 𝟙 R) {j} (y : ((grids R).obj j).Obj) :
      objMap ((gridsHom r).app j) y = y := by
    subst h
    rfl
  exact ext (key h D.floor) (key h D.sheet)

end WellSheet

section Values

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (M : PairModel R)

theorem PairModel.isStrictTarget : IsStrictTarget M.pairs where
  fibrant := M.fibrant
  monoidal := M.complete.1
  segal m := (M.complete.2 m).1.1
  point := M.subsingleton

variable (hR : IsStrictTarget R) (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))

/-- The second part of a pair with trivial second part is the unit. -/
theorem objMap_gridsHom_leg_zero {j} (y : ((grids R).obj j).Obj) :
    objMap ((gridsHom (n := 1) (M.leg (SegalGamma.segalMorphism 2 0))).app j)
      (objMap ((gridsHom (n := 1) M.incl).app j) y) = unitObj h₀ j := by
  have h := congrArg (fun t => objMap ((curryMap ((curryMap t).app j.2.1)).app j.2.2) y)
    ((M.incl_comp_leg_zero j.1).trans (R.map_comp _ _))
  have h' (y) := congrArg (fun t => objMap t y)
    (grids_map_gamma (n := 1) R (SegalGamma.unitHom j.1) j.2.1 j.2.2)
  refine h.trans ((h' _).symm.trans ?_)
  exact congrArg (objMap ((grids R).map (SegalGamma.unitHom j.1 ×ₘ 𝟙 _))) (grids_zero_ext h₀
    (b := j.2) (k := op (zeroIndex 1)) (l := op ⦋0⦌) _ _)

variable {x : (R.obj (1 : ℕ)).Obj} {c : (loopCells (n := 1) R (1 : ℕ)).Obj}
  (D : WellSheet x (curve (n := 1) c.1)) {x' : (M.pairs.obj (1 : ℕ)).Obj}
  (hx : objMap (M.incl.app (1 : ℕ)) x = x')

/-- A sheet with wells as a pair with trivial second part. -/
abbrev pairSheet : WellSheet x' (curve (n := 1) (objMap (loopCellsMap M.incl) c).1) :=
  D.push M.incl hx (objMap_curve_of_eq rfl)

/-- The first part and the fold of the value of a pair of states. -/
def valueRetract {g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} (hg : M.incl ≫ M.leg g = 𝟙 R)
    (hx' : objMap ((M.leg g).app (1 : ℕ)) x' = x) :
    (pairSheet M D hx).value M.isStrictTarget M.point ⋙
        hoCat.map (strictGrids.push ((M.leg g).app (1 : ℕ)) hx' ⦋1⦌ ⦋1⦌) ≅
      hoCat.map (fillingsMap (n := 1) (M.leg g)
        (objMap_curve_of_eq (objMap_loopCellsMap_of_comp hg c))) ⋙ D.value hR h₀ :=
  (WellSheet.valuePush M.isStrictTarget hR M.point h₀ _ (M.leg g) hx'
      (objMap_curve_of_eq (objMap_loopCellsMap_of_comp hg c))).symm ≪≫
    Functor.isoWhiskerLeft _ (eqToIso (congrArg (WellSheet.value hR h₀)
      (D.push_push_eq hg _ _ _ _)))

variable (e : (R.obj (0 : ℕ)).Obj) (e' : (M.pairs.obj (0 : ℕ)).Obj)

/-- The second part of the value of a pair of states. -/
def valueSide :
    (pairSheet M D hx).value M.isStrictTarget M.point ⋙ hoCat.map (loopSpan M hx).side ≅
      hoCat.map (stateSpan hR.point M e e' c).side := by
  have hx' : objMap M.pairMaps.side x' = gammaBase R e (1 : ℕ) :=
    (objMap_of_comp M.pairMaps.incl_side hx rfl).trans (congrArg
      (objMap (R.map (SegalGamma.unitHom (1 : ℕ)))) ((hR.point _ _).elim _ _))
  have hc := objMap_loopCellsMap_leg_zero hR.point M e c
  have h : (pairSheet M D hx).push (M.leg (SegalGamma.segalMorphism 2 0)) hx'
      (objMap_curve_of_eq hc) = unitSheet h₀ e (curve_unitLoop e h₀) :=
    WellSheet.ext (objMap_gridsHom_leg_zero M h₀ _) (objMap_gridsHom_leg_zero M h₀ _)
  exact Functor.isoWhiskerLeft _ (hoTriangle (loopSpan_side hR.point M e hx hx').symm).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        ((WellSheet.valuePush M.isStrictTarget hR M.point h₀ _ _ hx' _).symm ≪≫
          Functor.isoWhiskerLeft _ (eqToIso (congrArg (WellSheet.value hR h₀) h) ≪≫
            unitValueIso hR h₀ e _)) _ ≪≫ Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft _ (hoTriangle rfl) ≪≫
              hoTriangle (stateSpan_side hR.point M e e' c h₀).symm

include hx in
/-- **Values of states keep products with endomorphisms of the unit**, as folds of pairs. -/
theorem isMultiple_value {a : hoCat (closedTwo (R.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    {v w : hoCat (Fillings (n := 1) (curve c.1))} {η θ : v ⟶ w}
    (h : (stateSpan hR.point M e e' c).ho.IsMultiple φ η θ) :
    (loopSpan M hx).ho.IsMultiple φ ((D.value hR h₀).map η) ((D.value hR h₀).map θ) :=
  PairSpan.IsMultiple.map (S := (stateSpan hR.point M e e' c).ho) (T := (loopSpan M hx).ho)
    (D.value hR h₀) ((pairSheet M D hx).value M.isStrictTarget M.point)
    (D.valuePush hR M.isStrictTarget h₀ M.point M.incl hx (objMap_curve_of_eq rfl))
    (valueRetract M hR h₀ D hx (M.incl_comp_leg inclSecond_comp_segalMorphism_one) _)
    (valueRetract M hR h₀ D hx (M.incl_comp_leg inclSecond_comp_foldMorphism) _)
    (valueSide M hR h₀ D hx e e') h

end Values

/-- **The double loops that states in the well of a sheet give keep products** with endomorphisms of
the unit. -/
theorem WellSheet.isUnitMultiple {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hR : IsStrictTarget R) (hC : IsSymmetricMonoidalComplete R)
    (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
    (e : (R.obj (0 : ℕ)).Obj) {x : (R.obj (1 : ℕ)).Obj}
    {c : (loopCells (n := 1) R (1 : ℕ)).Obj} (D : WellSheet x (curve (n := 1) c.1))
    {a : hoCat (closedTwo (R.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    {v w : hoCat (Fillings (n := 1) (curve c.1))} {η θ : v ⟶ w}
    (h : IsUnitMultiple φ ((hoCat.map (Fillings.toTwoHom (n := 1) hR.point e c)).map η)
      ((hoCat.map (Fillings.toTwoHom (n := 1) hR.point e c)).map θ)) :
    IsUnitMultiple φ ((hoCat.map toLoops).map ((D.value hR h₀).map η))
      ((hoCat.map toLoops).map ((D.value hR h₀).map θ)) := by
  obtain ⟨M⟩ := nonempty_pairModel hR.fibrant hC h₀
  let e' : (M.pairs.obj (0 : ℕ)).Obj := (M.point _ _).some.default
  have : (hoCat.map (stateSpanMap hR.point M e e' c).base).IsEquivalence :=
    isEquivalence_toTwoHom hR.point e hR.fibrant (hC.2 _).1 c
  have : (hoCat.map (stateSpanMap hR.point M e e' c).pair).IsEquivalence :=
    isEquivalence_toTwoHom M.subsingleton e' M.fibrant (M.complete.2 _).1
      (objMap (loopCellsMap M.incl) c)
  have h₁ := (M.isUnitMultiple_iff hC (objMap_gammaBase M.subsingleton e e' M.incl)
    (objMap_gammaBase M.subsingleton e e' M.incl) (objMap_loopCellsToHom hR.point
      M.subsingleton e e' M.incl (objMap_loopCellsMap_unitLoop (n := 1) M.subsingleton e e' M.incl))
    (objMap_loopCellsToHom hR.point M.subsingleton e e' M.incl (c := c) rfl)).1 h
  have h₂ := (stateSpanMap hR.point M e e' c).isMultiple_iff.1 h₁
  have h₃ := (loopSpanMap M rfl).isMultiple (isMultiple_value M hR h₀ D rfl e e' h₂)
  exact (M.isUnitMultiple_iff hC rfl rfl _ _).2 h₃

end AdditionalLemmas.CircleCore

end
