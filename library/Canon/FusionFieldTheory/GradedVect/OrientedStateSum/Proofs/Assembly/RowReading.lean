/-
The hypotheses of a step from its rows, from the rows of pins in a model.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.InitJoin
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.SnocJoin
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.ChainRows

/-!
# The rows of pins as rows of a step

The pins of the row of a step give the two rows of four objects of a model which a cut of the
step asks for, with the cell between them.  A functor on the loops at the object carries their
long sides, read in the loops, to the morphism of the step.

## Main definitions

* `FusionFieldTheory.Handles.Tower.StepRows.pts`: the objects of the rows and one more.
* `FusionFieldTheory.Handles.Tower.StepRows.first`, `middle`, `last`: the sides of the rows.
* `FusionFieldTheory.Handles.Tower.StepRows.middleCell`: the cell between the middle sides.

## Main results

* `FusionFieldTheory.Handles.Tower.StepRows.comp_reading`: **the step read at the rows.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (pt isMarked_cells objMark)

noncomputable section

namespace FusionFieldTheory.Handles.Tower.StepRows

open CosliceTwo SimplexFamily

variable {X : NUpleSimplicialSpace.{0} 2} {hX : IsCompleteNFoldSegal X}
  {F : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {l : F ⟶ X.curry _⦋0⦌}
  {c : (Functor.const _).obj Δ[0] ⟶ F} {u : X.Obj}
  {hu : c ≫ l = X.objPoint u ≫ (curryMap (𝟙 X)).app (op ⦋0⦌)}
  {R : ((X.curry _⦋3⦌).obj (op bandIndex)) _⦋0⦌} {a b : hoCat (legsHom l l)} {f : a ⟶ b}
  (r : StepRows hX hu R f)

/-- The objects of the rows, and one more. -/
def pts (o : MarkedBicat (isMarked_cells hX)) (j : Option (Fin 4)) :
    MarkedBicat (isMarked_cells hX) :=
  match j with
  | none => o
  | some v => ⟨![objMark X u, r.Q.mark (1 : Fin 4), r.Q.mark (2 : Fin 4), objMark X u] v⟩

/-- The side of the row at an end between two of its objects. -/
def side (i : Fin 2) {v w : Fin 4} (h : v ≤ w) :
    (⟨![objMark X u, r.Q.mark (1 : Fin 4), r.Q.mark (2 : Fin 4), objMark X u] v⟩ :
      MarkedBicat (isMarked_cells hX)) ⟶
      ⟨![objMark X u, r.Q.mark (1 : Fin 4), r.Q.mark (2 : Fin 4), objMark X u] w⟩ :=
  rowArr hX _ _ (marksOf_end_rowPins r.Q r.mark_zero r.mark_three i) h

/-- The first side of the rows. -/
abbrev first (o : MarkedBicat (isMarked_cells hX)) : r.pts o (some 0) ⟶ r.pts o (some 1) :=
  r.side 0 (by decide : (0 : Fin 4) ≤ 1)

/-- The middle side of the row at an end. -/
abbrev middle (o : MarkedBicat (isMarked_cells hX)) (i : Fin 2) :
    r.pts o (some 1) ⟶ r.pts o (some 2) :=
  r.side i (by decide : (1 : Fin 4) ≤ 2)

/-- The last side of the rows. -/
abbrev last (o : MarkedBicat (isMarked_cells hX)) : r.pts o (some 2) ⟶ r.pts o (some 3) :=
  r.side 0 (by decide : (2 : Fin 4) ≤ 3)

/-- The cell between the middle sides of the rows. -/
def middleCell (o : MarkedBicat (isMarked_cells hX)) : r.middle o 0 ⟶ r.middle o 1 :=
  (rowCells hX r.Q).at_ (by decide : (1 : Fin 4) ≤ 2)

/-- **The step read at the rows.** A functor on the loops at the object which factors through the
reading in the loops takes the long side of the cell between the rows to the image of the
morphism, along that factorisation and the readings of the two long sides. -/
theorem comp_reading {C : Type*} [Category C] {E : (pt hX u ⟶ pt hX u) ⥤ C}
    (Λ : hoCat (legsHom l l) ⥤ C) (ω : E ≅ legsLoops hX hu ⋙ Λ) {a' b' : C}
    (εa : Λ.obj a ≅ a') (εb : Λ.obj b ≅ b') {g : a' ⟶ b'}
    (hg : Λ.map f ≫ εb.hom = εa.hom ≫ g) :
    E.map r.σt ≫ (ω.app r.t₂ ≪≫ Λ.mapIso r.κ₂ ≪≫ εb).hom =
      (ω.app r.t₁ ≪≫ Λ.mapIso r.κ₁ ≪≫ εa).hom ≫ g := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (ω.hom.naturality r.σt)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Λ.map_comp _ _).symm.trans
    ((congrArg Λ.map r.reading).trans (Λ.map_comp _ _)))).trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg (Λ.map r.κ₁.hom ≫ ·) hg

end FusionFieldTheory.Handles.Tower.StepRows
