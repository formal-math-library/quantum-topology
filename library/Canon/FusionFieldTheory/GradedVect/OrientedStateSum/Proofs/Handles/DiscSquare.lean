/-
The square of the selected cap in the presented space.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.DiscValue
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SquareComponents

/-!
# The square of the disc

The cell of a selected point is, up to invertible cells and conjugation by an invertible
1-morphism, the label `s` of the disc. So the box of the cap of the plane theory, carried into
the model of the presented space, is in the component of the image of the 2-morphism of `s`, to
which the transpose of the selected label is right adjoint.

## Main results

* `FusionFieldTheory.SelectedPointData.exists_disc_square`: **the square of the disc.**
-/

open CategoryTheory Simplicial Opposite MonoidalClosed HigherBord Canon.Bordism CobordismLow
open TensorCat HigherCat.NUpleSimplicialSpace
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast HasAdjointElbows)
open CobordismLow.Opens (fieldBord)
open TensorCat.TCPresentation (doubleArrowMap)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim FusionFieldTheory.Powers
open FusionFieldTheory.Handles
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

/-- **The square of the disc.** The box of the cap of the selected point, carried into the model
of the presented space, is in the component of the image of the label `s` of the disc. -/
theorem SelectedPointData.exists_disc_square
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c) :
    ∃ (Q : FinBimodCat k (vect k) (vect k)) (cQ : FinBimodCat.Composite c T.evaluation Q)
      (s : regular (vect k) ⟶ Q),
      SSet.π₀.mk (imageAt (Bridge.cellsMap 1 ((Extension.modelMap
          (Functor.whiskerRight ι (truncation 2 1))).app oneLabel)) (cornerBox S.corner)) =
        SSet.mapπ₀ (((Bridge.cellsMap 1 ((Extension.toModel (A ⋙ truncation 2 1)).app oneLabel)).app
            (op ⦋1⦌)).app (op ⦋1⦌))
          (SSet.mapπ₀ (((Dualizable.truncationCells (A.obj (1 : ℕ))).hom.app (op ⦋1⦌)).app (op ⦋1⦌))
            (SSet.π₀.mk (((A.obj (1 : ℕ)).map (cellPlaceInv (n := 1) ⦋1⦌ ⦋1⦌).op).app (op ⦋0⦌)
              (objMap (doubleArrowMap (A.obj (1 : ℕ)) (P.one (regular (vect k))) (P.one Q))
                (P.two s))))) ∧
      S.cap.reading.two s = (S.cap.reading.unit (vect k)).hom ≫ S.selection.cap.unit ≫
        (S.cap.reading.comp cQ).hom ∧
      ∀ (T' : (c ⟶ c) ≌ (Q ⟶ regular (vect k))) [T'.functor.Linear k],
        (∀ Y, S.cap.reading.two Y ▷ S.cap.reading.one T.evaluation ≫ S.halves.adj'.counit =
          (S.cap.reading.comp cQ).hom ≫ S.cap.reading.two (T'.functor.obj Y) ≫
            (S.cap.reading.unit (vect k)).hom) →
        Nonempty (Bicategory.Adjunction s (T'.functor.obj S.selection.label)) := by
  obtain ⟨Q, cQ, s, d, ξ, ⟨φ, hφ, hd⟩, hval, hs, hadj⟩ := S.exists_disc_label
  refine ⟨Q, cQ, s, ?_, hs, hadj⟩
  let hM := Local.isSymmetricMonoidalComplete_curry_model hC
  have hc := CobordismLow.DimensionTwo.DualPart.isCompleteSegalSpace_cells_row hM oneLabel
  have he : DimensionTwo.DualPart.IsInvertible S.e₀.hom :=
    ⟨S.e₀.inv, ⟨S.e₀.unit⟩, ⟨S.e₀.counit⟩⟩
  have he' : DimensionTwo.DualPart.IsInvertible S.e₀.inv :=
    ⟨S.e₀.hom, ⟨S.e₀.counit.symm⟩, ⟨S.e₀.unit.symm⟩⟩
  have e₁ : cellClass d = SSet.π₀.mk (cornerBox S.corner) := by
    rw [← S.square_image, ← squareClass_of_arrow_eq _ S.square S.cell_arrow]
    exact ((squareClass_comp_left hc φ _).symm.trans
      (congrArg squareClass hd)).trans (squareClass_comp_right hc S.cell _)
  have e₂ : cellClass ((partLabels hN hC ι).map₂ d) = cellClass (S.cap.reading.two s) := by
    refine ((cellClass_comp_iso _ ξ).symm.trans (congrArg cellClass hval)).trans
      ((cellClass_iso_comp ((partLabels hN hC ι).mapId a) _).trans
        ((cellClass_iso_comp S.e₀.unit _).trans ((cellClass_whiskerLeft he _).trans
          ((cellClass_iso_comp (λ_ S.e₀.inv).symm _).trans ((cellClass_whiskerRight _ he').trans
            (cellClass_iso_comp (S.cap.reading.unit (vect k)).symm _))))))
  have e₃ : cellClass ((partLabels hN hC ι).map₂ d) = SSet.π₀.mk (imageAt (Bridge.cellsMap 1
      ((Extension.modelMap (Functor.whiskerRight ι (truncation 2 1))).app oneLabel))
      (cornerBox S.corner)) := by
    refine (cellClass_targetMap (hC := hM) (hC' := hN)
      (Extension.modelMap (Functor.whiskerRight ι (truncation 2 1))) d).trans ?_
    exact (congrArg (SSet.mapπ₀ _) e₁).trans (SSet.mapπ₀_mk _ _)
  have e₄ : cellClass (S.cap.reading.two s) =
      cellClass ((toModelReading hN (Dualizable.labelReading P hA₂)).two s) :=
    (cellClass_whiskerLeft
      ⟨(S.cap.e _).hom, ⟨(S.cap.e _).counit.symm⟩, ⟨(S.cap.e _).unit.symm⟩⟩ _).trans
      (cellClass_whiskerRight _
        ⟨(S.cap.e _).inv, ⟨(S.cap.e _).unit⟩, ⟨(S.cap.e _).counit⟩⟩)
  exact e₃.symm.trans (e₂.trans (e₄.trans (cellClass_toModelReading_two P hN s)))

end FusionFieldTheory
