/-
The squares of an oriented theory of surfaces in three directions, read in the truncation.
-/
import Canon.CobordismGeneral.Slices.Proofs.Reindex
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RightValue
import Canon.FusionFieldTheory.Proofs.Extension.CoherentRaise

/-!
# An oriented theory read back in the truncation

An oriented theory of surfaces in the truncation, read in three directions, reads back to itself.
So the values of the boundary at squares with classes of signs go, along the restriction of the
cobar construction to the indices with a zero appended, to the values of the theory itself.

## Main definitions

* `FusionFieldTheory.Extension.squareReading`: squares of the plane as squares of the truncation.

## Main results

* `FusionFieldTheory.Extension.truncationReading_raisedTheory`: the reading is the theory.
* `FusionFieldTheory.Extension.exists_memberSquares_squareReading`: as maps of the squares.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open CobordismLow
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (elementMap)
open CobordismGeneral.Slices (forgetLast appendLast appendLastAdjunction truncationReading)
open CobordismGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Extension

variable (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- Raised theories read back in the truncation are the theories one started with. -/
theorem raiseTheories_truncationReading (X : Local.Diagram 2) :
    raiseTheories D X ≫ (Bridge.coherentNatIso _ (Functor.uncurry.obj D)).hom ≫
        truncationReading D X =
      (Bridge.coherentNatIso X
        (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))).hom :=
  by
  refine (Category.assoc _ _ _).trans ?_
  exact raise_coherentNatIso (appendLastAdjunction 2)
    (fun d ↦ CobordismGeneral.Values.appendLastAdjunction_unit_app d) X (Functor.uncurry.obj D)

variable {D} (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)

/-- **The theory read in three directions reads back to itself.** -/
theorem truncationReading_raisedTheory :
    (truncationReading D (fieldBord (structureClassType 2 (Signs 2)))).app (op ⦋0⦌)
        (raisedTheory D W) =
      (Bridge.coherentNatIso _
        (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))).hom.app (op ⦋0⦌) W := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (raiseTheories_truncationReading D (fieldBord (structureClassType 2 (Signs 2)))) (op ⦋0⦌)) W
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h
  exact h

variable (D) in
/-- A square of the plane as a square of the truncation. -/
abbrev squareReading :
    (diagramCells (appendLast 2 ⋙ Local.model D) _⦋1⦌) _⦋1⦌ ⟶
      (diagramCells (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1)) _⦋1⦌) _⦋1⦌ :=
  (Canon.InjectiveReplacement.reindex (appendLast 2) (Functor.uncurry.obj D)).app
    (Local.Index.mk 1 (cellIndex 1 1))

/-- A map read in one direction more, after a map factoring through the unit and followed by a map
at the index, is its transpose followed by the same map. -/
theorem transpose_comp_app {A B E : Type*} [Category A] [Category B] [Category E]
    {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) {F : A ⥤ E} {G : B ⥤ E} {H : A ⥤ E} (f : R ⋙ F ⟶ G)
    (r : L ⋙ G ⟶ H) {c d : A} (u : c ⟶ R.obj (L.obj d)) (v : c ⟶ d)
    (h : F.map u = F.map v ≫ F.map (adj.unit.app d)) :
    (F.map u ≫ f.app (L.obj d)) ≫ r.app d =
      F.map v ≫ ((adj.whiskerLeft E).homEquiv F G f ≫ r).app d := by
  rw [h, NatTrans.comp_app, Adjunction.homEquiv_unit]
  simp [Adjunction.whiskerLeft]

/-- As maps of the squares: the values read in the truncation are the component of the theory. -/
theorem exists_memberSquares_squareReading :
    ∃ (ψ : fieldBord (structureClassType 2 (Signs 2)) ⟶
        Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1))
      (h : cubeCell 1 = Local.Index.mk 1 (cellIndex 1 1)),
      mapSpace.ofHom ψ = (Bridge.coherentNatIso _
        (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))).hom.app (op ⦋0⦌) W ∧
      memberSquares W ≫ squareReading D =
        (fieldBord (structureClassType 2 (Signs 2))).map (eqToHom h) ≫
          ψ.app (Local.Index.mk 1 (cellIndex 1 1)) := by
  let X := fieldBord (structureClassType 2 (Signs 2))
  let f := (mapSpace.ofHom_surjective (raisedTheory D W)).choose
  have hf : mapSpace.ofHom f = raisedTheory D W :=
    (mapSpace.ofHom_surjective (raisedTheory D W)).choose_spec
  let a := (appendLastAdjunction 2).whiskerLeft SSet.{0}
  let ψ : X ⟶ Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1) :=
    a.homEquiv X (Local.model D) f ≫
      Canon.InjectiveReplacement.reindex (appendLast 2) (Functor.uncurry.obj D)
  obtain ⟨e, he⟩ := CobordismGeneral.Values.appendLastAdjunction_unit_app
    (Local.Index.mk 1 (cellIndex 1 1) : Local.Index 2)
  refine ⟨ψ, squareFace_id_eq_eqToHom.choose, ?_, ?_⟩
  · rw [← truncationReading_raisedTheory W, ← hf]
    exact NatTrans.ext (funext fun _ ↦ rfl)
  · have hc : X.map (eqToHom cubeCell_eq_forgetLast) =
        X.map (eqToHom squareFace_id_eq_eqToHom.choose) ≫
          X.map ((appendLastAdjunction 2).unit.app (Local.Index.mk 1 (cellIndex 1 1))) := by
      rw [he, ← X.map_comp, eqToHom_trans]
    exact transpose_comp_app (appendLastAdjunction 2) f
      (Canon.InjectiveReplacement.reindex (appendLast 2) (Functor.uncurry.obj D))
      (eqToHom cubeCell_eq_forgetLast) (eqToHom squareFace_id_eq_eqToHom.choose) hc

end FusionFieldTheory.Extension
