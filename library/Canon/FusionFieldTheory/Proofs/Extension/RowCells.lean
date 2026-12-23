/-
The cells of a strict family of boundaries at families of curves.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.TriangleChains

/-!
# The cells of boundaries at curves

Let shifted cells natural over a diagram of curves at the joins have a fixed vertex as first
column and exactly the values of a theory of curves as outer faces. At curves cut at several times
these give cells whose first column is degenerate at that vertex and whose other columns are
degenerate at the values at the cuts, so they are determined by their pins at the cuts.

## Main definitions

* `FusionFieldTheory.Extension.curveCells`: the cells of a theory of curves, natural.
* `FusionFieldTheory.Extension.IsStrictBoundary`: boundaries with fixed head and exact tail.

## Main results

* `FusionFieldTheory.Extension.IsStrictBoundary.column_zero`, `column_succ`: the columns.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat (cellIndexFunctor shiftUp)
open CobordismLow
open CobordismLow.DimensionTwo.DualPart (cellIndex labelCells)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels join joinIndex joinMap joinRight inRight
  lineIndex lineMap)
open FusionFieldTheory.CircleValue (shiftedValue cellMap)

noncomputable section

namespace FusionFieldTheory.Extension

variable {F : Local.Diagram 1} {M : Local.Diagram 2}

/-- Cuts of curves compose as the operators do. -/
theorem lineMap_comp (m : ℕ) {n n' n'' : SimplexCategory} (θ : n ⟶ n') (ψ : n' ⟶ n'') :
    lineMap m ψ ≫ lineMap m θ = lineMap m (θ ≫ ψ) :=
  Prod.ext (Category.id_comp _) (by
    show (Codiagonal.lineFunctor.map ψ).op ≫ (Codiagonal.lineFunctor.map θ).op = _
    rw [← op_comp, ← Codiagonal.lineFunctor.map_comp]
    rfl)

/-- Cutting curves twice is cutting them along the composite. -/
@[reassoc]
theorem map_lineMap_comp (F : Local.Diagram 1) (m : ℕ)
    {n n' n'' : SimplexCategory} (θ : n ⟶ n') (ψ : n' ⟶ n'') :
    F.map (lineMap m ψ) ≫ F.map (lineMap m θ) = F.map (lineMap m (θ ≫ ψ)) := by
  rw [← F.map_comp, lineMap_comp]

/-- Curves cut as the cells of a rectangle. -/
def lineCell (m a b : ℕ) :
    lineIndex m ⦋a⦌ ⟶ forgetLast.obj (Local.Index.mk m (cellIndex a b)) :=
  (𝟙 _, Quiver.Hom.op fun i ↦ match i with
    | 0 => (𝟙 ⦋a⦌ : _))

/-- The cells of cut curves are natural in the cuts. -/
theorem lineCell_map {m a b a' b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) :
    lineCell m a b ≫ forgetLast.map (cellMap m θ θ') = lineMap m θ ≫ lineCell m a' b' := by
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  fin_cases i
  exact (Category.comp_id θ).trans (Category.id_comp θ).symm

/-- The cells of a theory of curves. -/
abbrev curveCells (φ : forgetLast ⋙ F ⟶ M) (m a b : ℕ) :
    F.obj (lineIndex m ⦋a⦌) ⟶ M.obj (Local.Index.mk m (cellIndex a b)) :=
  F.map (lineCell m a b) ≫ φ.app _

/-- The cells of a theory of curves are natural in the cuts. -/
theorem curveCells_map (φ : forgetLast ⋙ F ⟶ M) {m a b a' b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    (θ' : ⦋b'⦌ ⟶ ⦋b⦌) :
    curveCells φ m a b ≫ M.map (cellMap m θ θ') =
      F.map (lineMap m θ) ≫ curveCells φ m a' b' := by
  rw [Category.assoc, ← φ.naturality]
  show F.map (lineCell m a b) ≫ F.map (forgetLast.map (cellMap m θ θ')) ≫ φ.app _ = _
  rw [← Category.assoc, ← F.map_comp, lineCell_map, F.map_comp, Category.assoc]

/-- An operator with a first vertex adjoined. -/
def shiftMap {a a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) : ⦋a' + 1⦌ ⟶ ⦋a + 1⦌ :=
  shiftUp.map θ

/-- The cells of shifted cells at curves cut at the times of a join. -/
def boxValue (W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M) (m a b : ℕ) :
    F.obj (lineIndex m (join ⦋a⦌ ⦋b⦌)) ⟶ M.obj (Local.Index.mk m (cellIndex (a + 1) b)) :=
  shiftedValue W m a b

/-- The cells of boundaries are natural in the cuts of both sides. -/
theorem boxValue_map (W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M) {m a b a' b' : ℕ}
    (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) :
    boxValue W m a b ≫ M.map (cellMap m (shiftMap θ) θ') =
      F.map (lineMap m (joinMap θ θ')) ≫ boxValue W m a' b' :=
  CircleValue.shiftedValue_naturality W θ θ'

/-- Boundaries with the vertex `h₀` as first column and the theory `φ` as outer faces. -/
structure IsStrictBoundary (φ : forgetLast ⋙ F ⟶ M)
    (W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M) (m : ℕ)
    (h₀ : 𝟙_ SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))) : Prop where
  head : ∀ a b, boxValue W m a b ≫
      M.map (cellMap m (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0) (𝟙 ⦋b⦌)) =
    toUnit _ ≫ h₀ ≫
      M.map (cellMap m (𝟙 ⦋0⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0))
  tail : ∀ a b, boxValue W m a b ≫
      M.map (cellMap m (SimplexCategory.δ (0 : Fin (a + 2))) (𝟙 ⦋b⦌)) =
    F.map (lineMap m (inRight ⦋a⦌ ⦋b⦌)) ≫ curveCells φ m a b

/-- Operators on cells compose in both directions. -/
theorem cellMap_comp {m a b a' b' a'' b'' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌)
    (ψ : ⦋a''⦌ ⟶ ⦋a'⦌) (ψ' : ⦋b''⦌ ⟶ ⦋b'⦌) :
    cellMap m θ θ' ≫ cellMap m ψ ψ' = cellMap m (ψ ≫ θ) (ψ' ≫ θ') :=
  (Local.vertexIndex_comp m _ _).trans
    (congrArg (Local.vertexIndex m) (funext fun i ↦ by fin_cases i <;> rfl))

/-- The column of a vertex after the first is the value at its cut, degenerate. -/
theorem IsStrictBoundary.column_succ {φ : forgetLast ⋙ F ⟶ M}
    {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m : ℕ}
    {h₀ : 𝟙_ SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))} (hW : IsStrictBoundary φ W m h₀)
    {a b : ℕ} (i : Fin (a + 1)) :
    boxValue W m a b ≫ M.map (cellMap m (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ i.succ) (𝟙 ⦋b⦌)) =
      F.map (lineMap m (SimplexCategory.const ⦋0⦌ ⦋a⦌ i ≫ inRight ⦋a⦌ ⦋b⦌)) ≫
        curveCells φ m 0 0 ≫ M.map (cellMap m (𝟙 ⦋0⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0)) := by
  have e : cellMap m (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ i.succ) (𝟙 ⦋b⦌) =
      cellMap m (SimplexCategory.δ (0 : Fin (a + 2))) (𝟙 ⦋b⦌) ≫
        cellMap m (SimplexCategory.const ⦋0⦌ ⦋a⦌ i) (𝟙 ⦋b⦌) := by
    rw [cellMap_comp, Category.id_comp]
    exact congrArg (cellMap m · _) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ ↦ (Fin.succAbove_zero_apply i).symm)))
  rw [e, M.map_comp, ← Category.assoc, hW.tail, Category.assoc, curveCells_map, curveCells_map,
    map_lineMap_comp_assoc, map_lineMap_comp_assoc, Category.id_comp]

/-- Shifted cells with first column a natural point and the rows of `φ` as outer faces are strict
boundaries. -/
theorem isStrictBoundary_of_eq (φ : forgetLast ⋙ F ⟶ M)
    (W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M)
    (z : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels Codiagonal.colLevels ⋙ M)
    (hh : W ≫ CircleValue.headRestrict M = CircleValue.pointFrom _ ≫ z)
    (ht : W ≫ CircleValue.tailRestrict M = Functor.whiskerRight joinRight F ≫ φ) (m : ℕ) :
    IsStrictBoundary φ W m
      (z.app (Local.Index.mk m (cellIndex 0 0)) ≫ M.map (CircleValue.headCell m 0 0)) where
  head a b := by
    refine (CircleValue.shiftedValue_head W z (fun d ↦ congrArg (fun t ↦ NatTrans.app t d) hh)
      a b).trans (congrArg (toUnit _ ≫ ·) ?_)
    have h := z.naturality (cellMap m (SimplexCategory.const ⦋a⦌ ⦋0⦌ 0)
      (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0))
    replace h := (Category.id_comp _).symm.trans h
    rw [h, Category.assoc, Category.assoc, Functor.comp_map, ← M.map_comp, ← M.map_comp]
    refine congrArg (fun t ↦ z.app _ ≫ M.map t)
      (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
    fin_cases i
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _))
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _))
  tail a b := by
    refine (CircleValue.shiftedValue_tail W a b).trans
      ((congrArg (fun t ↦ NatTrans.app t _) ht).trans ?_)
    rw [← Category.assoc, ← F.map_comp]
    refine congrArg (F.map · ≫ φ.app _) (Prod.ext (Category.id_comp _).symm
      (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
    fin_cases i
    exact (Category.id_comp _).symm

end FusionFieldTheory.Extension
