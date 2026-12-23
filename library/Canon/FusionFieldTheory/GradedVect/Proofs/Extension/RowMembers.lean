/-
The rows of oriented bordisms as curves.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RegularLift
import Canon.FusionFieldTheory.Proofs.Extension.LevelCurves

/-!
# The rows of oriented bordisms are curves

Over one level of the last time no point is critical. So the rows of all oriented bordisms lie
among those without critical points, and have, under a theory which is strict there, the cells of
the curves at their cuts, naturally in the members and their paths.

## Main definitions

* `FusionFieldTheory.Extension.rowCurves`: the curves of oriented bordisms over one level.

## Main results

* `FusionFieldTheory.Extension.rowCurves_comp_curveCells`: **values over one level are cells of
  curves**.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Canon.Bordism
open CobordismLow
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (lineIndex lineMap)
open FusionFieldTheory.CircleValue (cellMap)

noncomputable section

namespace FusionFieldTheory.Extension

/-- Oriented bordisms over one level, among those without critical points. -/
def regularRow (m a : ℕ) :
    (fieldBord (structureClassType 2 (Signs 2))).obj (Local.Index.mk m (cellIndex a 0)) ⟶
      orientedRegular.toDiagram.obj (Local.Index.mk m (cellIndex a 0)) where
  app _ := ↾fun z ↦ ⟨z, mem_regularSub_cell _ z⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl

/-- They are the bordisms themselves. -/
theorem regularRow_ι (m a : ℕ) :
    regularRow m a ≫ orientedRegular.ι.app (Local.Index.mk m (cellIndex a 0)) = 𝟙 _ :=
  rfl

/-- They are natural in the cuts. -/
theorem regularRow_map (m : ℕ) {a a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) :
    (fieldBord (structureClassType 2 (Signs 2))).map (cellMap m θ (𝟙 ⦋0⦌)) ≫ regularRow m a' =
      regularRow m a ≫ orientedRegular.toDiagram.map (cellMap m θ (𝟙 ⦋0⦌)) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl

/-- **The curves of oriented bordisms over one level**, at their cuts. -/
def rowCurves (m a : ℕ) :
    (fieldBord (structureClassType 2 (Signs 2))).obj (Local.Index.mk m (cellIndex a 0)) ⟶
      (fieldBord (frameType 1 1)).obj (lineIndex m ⦋a⦌) :=
  regularRow m a ≫ levelCurves orientedSlice m a

/-- The curves are natural in the cuts. -/
theorem rowCurves_map (m : ℕ) {a a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) :
    (fieldBord (structureClassType 2 (Signs 2))).map (cellMap m θ (𝟙 ⦋0⦌)) ≫ rowCurves m a' =
      rowCurves m a ≫ (fieldBord (frameType 1 1)).map (lineMap m θ) := by
  rw [rowCurves, rowCurves, ← Category.assoc, regularRow_map, Category.assoc, levelCurves_map,
    Category.assoc]

section Values

variable {M : Local.Diagram 2} {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ M}
  {φ : forgetLast ⋙ fieldBord (frameType 1 1) ⟶ M}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ φ)

include h in
/-- A map which is strict on the bordisms over one level has at all of them the cells of their
curves. -/
theorem rowCurves_comp_curveCells (m a : ℕ) :
    rowCurves m a ≫ curveCells φ m a 0 = G.app (Local.Index.mk m (cellIndex a 0)) := by
  have e := levelCurves_comp_curveCells (R := orientedRegular.toDiagram) (sl := orientedSlice)
    (Φ := orientedRegular.ι ≫ G) (φ := φ) ((Category.assoc _ _ _).symm.trans h) m a
  rw [rowCurves, Category.assoc, e, NatTrans.comp_app, ← Category.assoc, regularRow_ι,
    Category.id_comp]

end Values

end FusionFieldTheory.Extension
