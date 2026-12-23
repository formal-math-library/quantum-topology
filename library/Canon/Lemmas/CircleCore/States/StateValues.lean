/-
The values of the states in the wells of a fixed sheet.
-/
import Canon.Lemmas.CircleCore.Labels.UnitSheets
import Canon.Lemmas.CircleCore.States.SheetValue
import Canon.Lemmas.CircleCore.States.SpaceSpans

/-!
# The values of states in a fixed sheet

The states in the wells of a fixed sheet give endomorphisms of the plain sheet. This is natural in
strict symmetric monoidal functors, and in the sheet of the unit the states on the unit give
themselves.

## Main definitions

* `AdditionalLemmas.CircleCore.WellSheet.value`: the endomorphisms that states in the wells give.
* `AdditionalLemmas.CircleCore.WellSheet.valuePush`: they are natural in strict functors.
* `AdditionalLemmas.CircleCore.unitValueIso`: the sheet of the unit.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

open SpaceSpan (hoSquare hoTriangle)

/-- The functor of a span on its middle. -/
def spanTotalIso {P Y Q : NUpleSimplicialSpace.{0} 1} {p : P ⟶ Y}
    (hp : (MorphismProperty.monomorphisms (NUpleSimplicialSpace.{0} 1)).rlp p) (q : P ⟶ Q)
    {D : Type*} [Category* D] (F : hoCat Q ⥤ D) :
    hoCat.map p ⋙ spanFunctor hp q F ≅ hoCat.map q ⋙ F :=
  have := isEquivalence_hoCat_map_of_rlp hp
  Functor.isoWhiskerRight (hoCat.map p).asEquivalence.unitIso.symm (hoCat.map q ⋙ F)

variable {R R' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hR : IsStrictTarget R)
  (hR' : IsStrictTarget R') (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
  (h₀' : ∀ K L, Nonempty (Unique (((R'.obj (0 : ℕ)).obj K).obj L))) {x : (R.obj (1 : ℕ)).Obj}
  {x' : (R'.obj (1 : ℕ)).Obj} {b : ℕ}

/-- The values of sheets with states in their wells are natural in strict functors. -/
def sheetValuePush (q : R ⟶ R') (hx : objMap (q.app (1 : ℕ)) x = x') :
    hoCat.map (ColumnSystem.push (S := labelledWells b) q hx) ⋙ sheetValue hR' (𝟭 _) b ≅
      sheetValue hR (𝟭 _) b ⋙ hoCat.map (strictGrids.push (q.app (1 : ℕ)) hx ⦋1⦌ ⦋1⦌) :=
  spanMap hR'.rlp (𝟭 _) hR.rlp (push_comp_toLabelledWells q hx)
      (filledWells.long_comp_push q hx).symm ≪≫
    Functor.isoWhiskerLeft _ (hoTriangle rfl).symm

namespace WellSheet

variable {s : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋b⦌)).Obj} (D : WellSheet x s)

/-- **The endomorphisms of the plain sheet that the states in the wells of a sheet give.** -/
def value : hoCat (Fillings s) ⥤ hoCat (strictGrids x ⦋1⦌ ⦋1⦌) :=
  hoCat.map (D.label h₀) ⋙ sheetValue hR (𝟭 _) b

/-- They are natural in strict functors. -/
def valuePush (q : R ⟶ R') (hx : objMap (q.app (1 : ℕ)) x = x')
    {s' : ((grids R').obj ((1 : ℕ), op ⦋1⦌, op ⦋b⦌)).Obj}
    (hs : objMap ((gridsHom q).app _) s = s') :
    hoCat.map (fillingsMap q hs) ⋙ (D.push q hx hs).value hR' h₀' ≅
      D.value hR h₀ ⋙ hoCat.map (strictGrids.push (q.app (1 : ℕ)) hx ⦋1⦌ ⦋1⦌) :=
  Functor.isoWhiskerRight (hoSquare (D.label_comp_push h₀ q hx hs h₀').symm)
    (sheetValue hR' (𝟭 _) b) ≪≫
      Functor.isoWhiskerLeft (hoCat.map (D.label h₀)) (sheetValuePush hR hR' q hx)

end WellSheet

/-- In the sheet of the unit the states on the unit give themselves. -/
def unitValueIso (e : (R.obj (0 : ℕ)).Obj) {s : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋0⦌)).Obj}
    (hs : s = unitObj h₀ _) :
    (unitSheet h₀ e hs).value hR h₀ ≅ hoCat.map (unitStates h₀ e hs) :=
  Functor.isoWhiskerRight (hoTriangle (unitFilled_comp_toLabelledWells h₀ e hs)).symm
    (sheetValue hR (𝟭 _) 0) ≪≫
      Functor.isoWhiskerLeft (hoCat.map (unitFilled h₀ e hs))
        (spanTotalIso hR.rlp filledWells.long (𝟭 _)) ≪≫
          hoTriangle (unitFilled_comp_long h₀ e hs)

end AdditionalLemmas.CircleCore

end
