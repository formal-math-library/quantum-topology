/-
The selected label of a selected point, with its left adjoint.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.DiscValue

/-!
# The selected label of a selected point

Over a composite `Q` of the coevaluation and the evaluation of a selected point, which is
semisimple, the transpose `t` of the selected label has the label `s` of the disc of the cap as
left adjoint.  These are the label and the adjunction along which a meridian is cut.

## Main results

* `FusionFieldTheory.SelectedPointData.exists_selectedLabel`: **the selected label.**
-/

open CategoryTheory Simplicial Opposite MonoidalClosed HigherBord Canon.Bordism CobordismLow
open TensorCat
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim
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

/-- **The selected label.** A composite `Q` of the coevaluation and the evaluation is semisimple
and carries the label `s` of the disc of the selected cap, left adjoint to the transpose of the
selected label into the vector spaces along the counit of the halves. -/
theorem SelectedPointData.exists_selectedLabel
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c) :
    ∃ (Q : FinBimodCat k (vect k) (vect k)) (_ : IsSemisimple Q.carrier) (s : regular (vect k) ⟶ Q)
      (t : Q ⟶ regular (vect k)), Nonempty (Bicategory.Adjunction s t) ∧
      ∃ (cQ : FinBimodCat.Composite c T.evaluation Q) (T' : (c ⟶ c) ≌ (Q ⟶ regular (vect k))),
        T'.functor.Linear k ∧
        (∀ Y, S.cap.reading.two Y ▷ S.cap.reading.one T.evaluation ≫ S.halves.adj'.counit =
          (S.cap.reading.comp cQ).hom ≫ S.cap.reading.two (T'.functor.obj Y) ≫
            (S.cap.reading.unit (vect k)).hom) ∧
        S.cap.reading.two s = (S.cap.reading.unit (vect k)).hom ≫ S.selection.cap.unit ≫
          (S.cap.reading.comp cQ).hom ∧
        t = T'.functor.obj S.selection.label := by
  have hV := Dualizable.isSplitSeparable_finTensorCat_vecG (k := k) ω
  have : IsSemisimple (VecG.finTensorCat k ω).carrier := hV.separable.2.1.toIsSemisimple
  have := Boundary.simple_unit_vecG (k := k) ω
  have hE : IsSeparable k E.carrier :=
    Separable.isSeparable_product T hV.separable (FinTensorCat.isSeparable_mop _ hV.separable)
  have hs := Dualizable.exists_eq_smul_id_product T hV.scalar
    (Dualizable.exists_eq_smul_id_mop hV.scalar)
  obtain ⟨Q, ⟨cQ⟩⟩ := FinBimodCat.exists_composite c T.evaluation
  have hQ : IsSemisimple Q.carrier := Boundary.isSemisimple_composite_evaluation T S.cap.reading
    S.selection.cap hE hs hV.scalar cQ
  obtain ⟨T', -, hT', hT'R, -⟩ := Handles.exists_regular_selected_label S.selection cQ
  obtain ⟨s, hs', hadj⟩ :=
    Handles.exists_adjunction_transpose_label S.selection cQ T' hT'R
  exact ⟨Q, hQ, s, _, hadj, cQ, T', hT', hT'R, hs', rfl⟩

end FusionFieldTheory
