/-
The square of the selected cap read as the label of a disc.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SelectedAdjoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.Point

/-!
# The value of the disc

The square of a selected point is, as a cell into the long edge of the boundary, the unit of its
short edges. So in the target, along the comparison of the long edge with the composite of the
coevaluation and the evaluation, it is the label `s` of the disc of the selected cap, to which the
transpose of the selected label is right adjoint.

## Main results

* `FusionFieldTheory.SelectedPointData.exists_disc_label`: **the value of the disc.**
-/

open CategoryTheory Simplicial Opposite MonoidalClosed HigherBord Canon.Bordism CobordismLow
open TensorCat
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast HasAdjointElbows)
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim FusionFieldTheory.Powers
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

open TensorCat.FinTensorCat (vect)
open TensorCat.FinBimodCat (regular)

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {P : TCPresentation k A}
  {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)}
  {hD₃ : IsSymmetricMonoidalComplete D} {ι : D ⟶ A}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)} {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  {T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c : FinBimodCat k (vect k) E}

/-- A cell over a conjugated unit, carried along an isomorphism of its target and one of the
conjugated composite. -/
theorem map₂_comp_conjugated_unit {B C : Type*} [Bicategory B] [Bicategory C] (F : B ⥤ᵖ C)
    {x : B} {y : C} (e : Bicategory.Equivalence (F.obj x) y) {l m : x ⟶ x} (i : l ≅ m)
    {Y Y' : y ⟶ y} (κ : F.map m ≅ e.hom ≫ Y ≫ e.inv) (w : Y ≅ Y') {η : 𝟙 x ⟶ m} {z : 𝟙 y ⟶ Y}
    (hη : F.map₂ η ≫ κ.hom =
      (F.mapId x).hom ≫ e.unit.hom ≫ e.hom ◁ ((λ_ e.inv).inv ≫ z ▷ e.inv)) :
    F.map₂ (η ≫ i.inv) ≫ (F.map₂Iso i ≪≫ κ ≪≫
        Bicategory.whiskerLeftIso e.hom (Bicategory.whiskerRightIso w e.inv)).hom =
      (F.mapId x).hom ≫ e.unit.hom ≫ e.hom ◁ ((λ_ e.inv).inv ≫ (z ≫ w.hom) ▷ e.inv) := by
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom]
  rw [← PrelaxFunctor.map₂_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    reassoc_of% hη, ← Bicategory.whiskerLeft_comp, Category.assoc,
    ← Bicategory.comp_whiskerRight]

/-- **The value of the disc.** The square of the selected point is, up to the identification of
the idle edge, a cell `d` into the long edge whose image in the target is, along `ξ`, the label
`s` of the disc, to which the transpose of the selected label is right adjoint. -/
theorem SelectedPointData.exists_disc_label
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c) :
    ∃ (Q : FinBimodCat k (vect k) (vect k)) (cQ : FinBimodCat.Composite c T.evaluation Q)
      (s : regular (vect k) ⟶ Q) (d : 𝟙 a ⟶ S.long)
      (ξ : (partLabels hN hC ι).map S.long ≅ S.e₀.hom ≫ S.cap.reading.one Q ≫ S.e₀.inv),
      (∃ φ : (isMarked_pinned
          (isSegalSpace_cells_row (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
          (isSegalSpace_cells_column
            (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))).isPinned.Cell
          (edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (levelMap
            (SimplexCategory.σ (0 : Fin 1)) (pinPoint (pointCell π 0 0))) 0 1) (idArr a).edge,
        IsIso φ ∧ φ ≫ (show (idArr a).point ⟶ S.long.point from d) =
          S.cell ≫ eqToHom (congrArg HoPoint.mk S.long_edge.symm)) ∧
      (partLabels hN hC ι).map₂ d ≫ ξ.hom =
        ((partLabels hN hC ι).mapId a).hom ≫ S.e₀.unit.hom ≫ S.e₀.hom ◁ ((λ_ S.e₀.inv).inv ≫
          ((S.cap.reading.unit (vect k)).inv ≫ S.cap.reading.two s) ▷ S.e₀.inv) ∧
      S.cap.reading.two s = (S.cap.reading.unit (vect k)).hom ≫ S.selection.cap.unit ≫
        (S.cap.reading.comp cQ).hom ∧
      ∀ (T' : (c ⟶ c) ≌ (Q ⟶ regular (vect k))) [T'.functor.Linear k],
        (∀ Y, S.cap.reading.two Y ▷ S.cap.reading.one T.evaluation ≫ S.halves.adj'.counit =
          (S.cap.reading.comp cQ).hom ≫ S.cap.reading.two (T'.functor.obj Y) ≫
            (S.cap.reading.unit (vect k)).hom) →
        Nonempty (Bicategory.Adjunction s (T'.functor.obj S.selection.label)) := by
  obtain ⟨Q, ⟨cQ⟩⟩ := FinBimodCat.exists_composite c T.evaluation
  obtain ⟨s, hs⟩ := S.cap.reading.exists_two ((S.cap.reading.unit (vect k)).hom ≫
    S.selection.cap.unit ≫ (S.cap.reading.comp cQ).hom)
  obtain ⟨φ, hφ, hcell⟩ := S.cell_unit
  let r : S.long ≅ f₁ ≫ f₂ := isoOfCell (Extension.rowComp h₁.symm h₂.symm S.long_edge.symm)
  refine ⟨Q, cQ, s, S.adjU.unit ≫ r.inv, (partLabels hN hC ι).map₂Iso r ≪≫
    conjugateMapCompIso (partLabels hN hC ι) S.e₀ S.e₁ S.j₁ S.j₂ ≪≫
      Bicategory.whiskerLeftIso S.e₀.hom
        (Bicategory.whiskerRightIso (S.cap.reading.comp cQ) S.e₀.inv), ⟨φ, hφ, ?_⟩, ?_, hs,
    fun T' _ hT' => ?_⟩
  · let C := Extension.rowComp h₁.symm h₂.symm S.long_edge.symm
    change φ ≫ ((show (idArr a).point ⟶ (compArr f₁ f₂).point from S.adjU.unit) ≫ C.inv) = _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ C.inv) hcell.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (S.cell ≫ ·) ?_)))
    rw [Iso.comp_inv_eq]
    simp [C, Extension.rowComp]
  · have hz : (S.cap.reading.unit (vect k)).inv ≫ S.cap.reading.two s =
        S.selection.cap.unit ≫ (S.cap.reading.comp cQ).hom :=
      (Iso.inv_comp_eq _).2 hs
    rw [hz]
    exact map₂_comp_conjugated_unit (partLabels hN hC ι) S.e₀ r
      (conjugateMapCompIso (partLabels hN hC ι) S.e₀ S.e₁ S.j₁ S.j₂) (S.cap.reading.comp cQ)
      S.adjU_unit
  · obtain ⟨s', hs', hadj⟩ := Handles.exists_adjunction_transpose_label S.selection cQ T' hT'
    obtain ⟨i⟩ := S.cap.reading.two_eq_iff.1 (hs'.trans hs.symm)
    exact hadj.map fun x => Canon.BicatAdjunction.ofIsoLeft x i

end FusionFieldTheory
