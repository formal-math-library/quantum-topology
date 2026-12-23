/-
Systems of columns under strict functors.
-/
import Canon.Lemmas.CircleCore.Labels.LongEdges
import Canon.Lemmas.CircleCore.StrictGridsPush

/-!
# Systems of columns and strict functors

A strict symmetric monoidal functor acts on the families of cells of a system of columns, in
particular on sheets whose wells are filled by states.

## Main definitions

* `AdditionalLemmas.CircleCore.ColumnSystem.push`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ} {R R' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (q : R ⟶ R')
  {x : (R.obj (1 : ℕ)).Obj} {x' : (R'.obj (1 : ℕ)).Obj} (hx : objMap (q.app (1 : ℕ)) x = x')

include hx in
/-- The image of a degenerate cell. -/
theorem gridPoint_comp_gridsHom : ColumnSystem.gridPoint x ≫ (gridsHom q).app _ =
    ColumnSystem.gridPoint x' := by
  subst hx
  ext M : 2
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  exact congrArg (fun t => t.app (op ⦋0⦌) x) ((q.app (1 : ℕ)).naturality (toZero
    ((consFunctor (n + 1)).obj (⦋0⦌, (consFunctor n).obj (⦋0⦌, M.unop)))).op)

include hx in
/-- The image of a constant cell. -/
@[reassoc]
theorem constAt_comp_gridsHom {m : SegalGamma} (r : @Quiver.Hom SegalGamma _ (1 : ℕ) m)
    (a b : SimplexCategoryᵒᵖ) (W : NUpleSimplicialSpace.{u} n) :
    constAt x r a b W ≫ (gridsHom q).app (m, a, b) = constAt x' r a b W := by
  rw [constAt, constAt, ← gridPoint_comp_gridsHom q hx]
  simp only [Category.assoc, NatTrans.naturality]

namespace ColumnSystem

variable {S : ColumnSystem} {a : SimplexCategory}

/-- The image of a system of columns under a strict functor. -/
def push : S.space x a ⟶ S.space x' a :=
  lift (fun i => S.proj x a i ≫ (gridsHom q).app _)
    (fun k => by
      simp only [Category.assoc, ← NatTrans.naturality]
      rw [← Category.assoc, proj_comp, Category.assoc])
    (fun k => by
      rw [Category.assoc, ← NatTrans.naturality, ← Category.assoc, proj_face,
        constAt_comp_gridsHom q hx])
    fun i v => by
      rw [Category.assoc, ← NatTrans.naturality, ← Category.assoc, proj_line,
        constAt_comp_gridsHom q hx]

end ColumnSystem

variable {a : SimplexCategory} {b : ℕ}

@[reassoc]
theorem labelledWells.push_state : ColumnSystem.push q hx ≫ labelledWells.state x' a b =
    labelledWells.state x a b ≫ (gridsHom q).app _ :=
  rfl

@[reassoc]
theorem labelledWells.push_floor : ColumnSystem.push q hx ≫ labelledWells.floor x' a b =
    labelledWells.floor x a b ≫ (gridsHom q).app _ :=
  rfl

@[reassoc]
theorem labelledWells.push_sheet : ColumnSystem.push q hx ≫ labelledWells.sheet x' a b =
    labelledWells.sheet x a b ≫ (gridsHom q).app _ :=
  rfl

@[reassoc]
theorem filledWells.push_beside : ColumnSystem.push q hx ≫ filledWells.beside x' a b =
    filledWells.beside x a b ≫ (gridsHom q).app _ :=
  rfl

@[reassoc]
theorem filledWells.push_whole : ColumnSystem.push q hx ≫ filledWells.whole x' a b =
    filledWells.whole x a b ≫ (gridsHom q).app _ :=
  rfl

/-- The labels of the image of a sheet with filled wells. -/
@[reassoc]
theorem push_comp_toLabelledWells : ColumnSystem.push q hx ≫ toLabelledWells (a := a) (b := b) =
    toLabelledWells ≫ ColumnSystem.push q hx := by
  refine labelledWells.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, toLabelledWells_comp_state, filledWells.push_beside_assoc, Category.assoc,
      labelledWells.push_state, toLabelledWells_comp_state_assoc, NatTrans.naturality]
  · rw [Category.assoc, toLabelledWells_comp_floor, filledWells.push_beside_assoc, Category.assoc,
      labelledWells.push_floor, toLabelledWells_comp_floor_assoc, NatTrans.naturality]
  · rw [Category.assoc, toLabelledWells_comp_sheet, filledWells.push_whole_assoc, Category.assoc,
      labelledWells.push_sheet, toLabelledWells_comp_sheet_assoc, NatTrans.naturality]

/-- **The endomorphism of the plain sheet that filled wells give** is natural in strict functors. -/
theorem filledWells.long_comp_push {n : ℕ} {R R' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 3)}
    (q : R ⟶ R') {x : (R.obj (1 : ℕ)).Obj} {x' : (R'.obj (1 : ℕ)).Obj}
    (hx : objMap (q.app (1 : ℕ)) x = x') {a : SimplexCategory} {b : ℕ} :
    filledWells.long ≫ strictGrids.push (q.app (1 : ℕ)) hx a ⦋1⦌ =
      ColumnSystem.push (S := filledWells b) q hx ≫ filledWells.long := by
  rw [← cancel_mono (gridCells x' a ⦋1⦌)]
  have h := congrArg (filledWells.whole x a b ≫ ·) ((gridsHom q).naturality
    (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.diag (b + 2)).op))
  rw [← Category.assoc, ← Category.assoc] at h
  exact h

end AdditionalLemmas.CircleCore

end
