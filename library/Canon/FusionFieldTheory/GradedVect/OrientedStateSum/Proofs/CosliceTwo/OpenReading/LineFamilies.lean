/-
Families of cells with unit faces in one direction as families of lines.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LineCells
import Canon.Lemmas.FusionFieldTheory.ClosedCells.FamilyLift

/-!
# Families of lines of cells

A family of cells with unit faces in the first direction is a family of lines with ends at units,
natural in the parameters and in the length, which is constant where the cells are.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.cellLines`: the family of lines.
* `FusionFieldTheory.CosliceTwo.comp_cellLines_eq_const`: **at constant cells, their line.**
* `FusionFieldTheory.CosliceTwo.cellLines_comp_relHomMap`: **naturality in the functor.**
* `FusionFieldTheory.CosliceTwo.cellLines_map`: **naturality in the length.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} {a b : SimplexCategory}
  {W W' : SSet.{0}} {γ : W ⟶ lengthCells A a}

/-- A family of cells with unit faces in the first direction as a family of lines. -/
def cellLines (γ : W ⟶ lengthCells A a)
    (h : HasUnitFaceFamily 1 (n := 1) A (lineLevel a) γ) :
    W ⟶ (lineDiagram (gammaUnit A)).obj (op a) :=
  hoPullback.lift (HasFaceFamily.comp_ends (k := 0) (n := 1) h)

/-- Lines of equal families of cells are equal. -/
theorem cellLines_congr {γ' : W ⟶ lengthCells A a} (e : γ = γ')
    (h : HasUnitFaceFamily 1 (n := 1) A (lineLevel a) γ)
    (h' : HasUnitFaceFamily 1 (n := 1) A (lineLevel a) γ') : cellLines γ h = cellLines γ' h' := by
  subst e
  rfl

/-- Lines commute with a change of parameters. -/
theorem comp_cellLines (f : W' ⟶ W) (h : HasUnitFaceFamily 1 (n := 1) A (lineLevel a) γ) :
    f ≫ cellLines γ h = cellLines (f ≫ γ) (h.comp f) :=
  (hoPullback.comp_lift _ _).trans
    (hoPullback.lift_congr _ rfl ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (Category.assoc _ _ _).symm)))

/-- The lines of a constant family are constant. -/
theorem cellLines_const {q : (lengthCells A a) _⦋0⦌}
    (hq : closedCells.HasUnitFaces 1 (n := 1) A (lineLevel a) q)
    (h : HasUnitFaceFamily 1 (n := 1) A (lineLevel a) (SSet.const q : W ⟶ _)) :
    cellLines (SSet.const q) h = SSet.const (lineCell A q hq) := by
  have h0 : HasUnitFaceFamily 1 (n := 1) A (lineLevel a) (SSet.const q : Δ[0] ⟶ _) :=
    (hasUnitFaceFamily_const_iff 1 A _ q).2 hq
  have key : cellLines (SSet.const q : Δ[0] ⟶ _) h0 = SSet.const (lineCell A q hq) := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_const]
    unfold cellLines lineCell relVertex hoPullback.vertex
    refine congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ rfl ?_)
    exact (congrArg (· ≫ _) (SSet.const_comp _ _)).trans (SSet.const_comp _ _)
  rw [cellLines_congr (γ' := SSet.stdSimplex.isTerminalObj₀.from W ≫ SSet.const q)
    (SSet.comp_const _ _).symm _ (h0.comp _), ← comp_cellLines _ h0, key, SSet.comp_const]

/-- **Where the cells are constant the lines are constant at the line of the cell.** -/
theorem comp_cellLines_eq_const (f : W' ⟶ W)
    (h : HasUnitFaceFamily 1 (n := 1) A (lineLevel a) γ) {q : (lengthCells A a) _⦋0⦌}
    (e : f ≫ γ = SSet.const q) (hq : closedCells.HasUnitFaces 1 (n := 1) A (lineLevel a) q) :
    f ≫ cellLines γ h = SSet.const (lineCell A q hq) := by
  rw [comp_cellLines, cellLines_congr e _ (e ▸ h.comp f), cellLines_const hq]

/-- **Maps of functors carry lines of families to those of their images.** -/
theorem cellLines_comp_relHomMap {A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} (φ : A ⟶ A')
    (h : HasUnitFaceFamily 1 (n := 1) A (lineLevel a) γ) {γ' : W ⟶ lengthCells A' a}
    (hγ : γ ≫ (φ.app ((1 : ℕ) : SegalGamma)).app (op (loopIndex 1 (n := 1) (lineLevel a))) = γ')
    (h' : HasUnitFaceFamily 1 (n := 1) A' (lineLevel a) γ') :
    cellLines γ h ≫ (relHomMap (u := gammaUnit A) (u' := gammaUnit A')
      (φ.app ((0 : ℕ) : SegalGamma)) (φ.app ((1 : ℕ) : SegalGamma))
      (φ.naturality _)).app (op (lineLevel a)) = cellLines γ' h' := by
  subst hγ
  unfold cellLines
  dsimp only [relHomMap, hoPullbackFunctor.map]
  erw [hoPullback.lift_map]
  refine hoPullback.lift_congr _ rfl ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (NatTrans.congr_app (ends_comp_tensorHom (φ.app ((0 : ℕ) : SegalGamma))) _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))
  exact (Category.assoc _ _ _).trans ((congrArg (γ ≫ ·) (NatTrans.congr_app
    (φ.naturality (SegalGamma.zeroHom (1 : ℕ))) _)).trans (Category.assoc _ _ _).symm)

/-- Maps of functors carry lines of cells to those of their images. -/
theorem relHomMap_app_lineCell {A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} (φ : A ⟶ A')
    (q : (lengthCells A a) _⦋0⦌) (hq : closedCells.HasUnitFaces 1 (n := 1) A (lineLevel a) q)
    {q' : (lengthCells A' a) _⦋0⦌}
    (e : ((φ.app ((1 : ℕ) : SegalGamma)).app
      (op (loopIndex 1 (n := 1) (lineLevel a)))).app (op ⦋0⦌) q = q')
    (hq' : closedCells.HasUnitFaces 1 (n := 1) A' (lineLevel a) q') :
    ((relHomMap (u := gammaUnit A) (u' := gammaUnit A')
      (φ.app ((0 : ℕ) : SegalGamma)) (φ.app ((1 : ℕ) : SegalGamma))
      (φ.naturality _)).app (op (lineLevel a))).app (op ⦋0⦌) (lineCell A q hq) =
      lineCell A' q' hq' := by
  have h := (hasUnitFaceFamily_const_iff 1 A (lineLevel a) q).2 hq
  have h' := (hasUnitFaceFamily_const_iff 1 A' (lineLevel a) q').2 hq'
  have key := cellLines_comp_relHomMap φ h
    ((SSet.const_comp _ _).trans (congrArg SSet.const e)) h'
  rw [cellLines_const hq, cellLines_const hq', SSet.const_comp] at key
  exact eq_of_const_eq key

/-- **Lines of families restrict to lines of the restricted families.** -/
theorem cellLines_map (c : b ⟶ a) (h : HasUnitFaceFamily 1 (n := 1) A (lineLevel a) γ)
    (h' : HasUnitFaceFamily 1 (n := 1) A (lineLevel b)
      (γ ≫ (A.obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom c)).op)) :
    cellLines γ h ≫ (lineDiagram (gammaUnit A)).map c.op =
      cellLines (γ ≫ (A.obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom c)).op) h' := by
  unfold cellLines
  dsimp only [Functor.comp_map, hoPullbackFunctor.map]
  erw [hoPullback.lift_map]
  refine hoPullback.lift_congr _ rfl ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((A.obj ((0 : ℕ) : SegalGamma)).ends.naturality (lineHom c).op).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))
  exact (Category.assoc _ _ _).trans ((congrArg (γ ≫ ·)
    ((A.map (SegalGamma.zeroHom (1 : ℕ))).naturality
      (loopIndexMap 1 (n := 1) (lineHom c)).op).symm).trans (Category.assoc _ _ _).symm)
  · exact ((A.obj ((1 : ℕ) : SegalGamma)).ends.naturality (lineHom c).op).symm
  · exact (((curryMap (gammaUnit A)).app (op ⦋0⦌) ⊗ₘ
      (curryMap (gammaUnit A)).app (op ⦋0⦌)).naturality (lineHom c).op).symm

end FusionFieldTheory.CosliceTwo
