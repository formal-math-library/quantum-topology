/-
The halves of the cut sphere at a selected point: the squares of the two discs.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SideScalars
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereSquares

/-!
# The halves of the cut sphere at a selected point

At a selected point the values of the image of the oriented theory at the two discs are the
squares of the label of the disc and of a label right adjoint to it, which have only scalar
transformations.

## Main results

* `FusionFieldTheory.SelectedPointData.exists_labelSquares`: **the squares of the halves.**
-/

open CategoryTheory Simplicial Opposite HigherBord Canon.Bordism TensorCat
open HigherCat hiding cellIndex pairIndex mapSpace
open HigherCat.NUpleSimplicialSpace HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.Extension (Signs frameAt)
open FusionFieldTheory.TwoDim (idleValue cornerSquare fromFieldModel)
open CobordismGeneral.Values (planeVertex)
open TensorCat.FinTensorCat (vect)
open TensorCat.FinBimodCat (regular)

noncomputable section

namespace FusionFieldTheory

section Squares

open CobordismLow FusionFieldTheory.TwoDim HigherCat.Bridge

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
  {c : FinBimodCat k (vect k) E} {x : (A.obj (1 : ℕ)).Obj}

/-- **The squares of the halves.** The values of the image of the oriented theory of a selected
fixed point at the two discs are the squares of two functors with only scalar transformations,
through a semisimple bimodule category. -/
theorem SelectedPointData.exists_labelSquares (hA : IsSymmetricMonoidalComplete A)
    (hcut : planeInclusion ≫ g =
      Functor.whiskerLeft forgetLast planeSlice ≫ RotationSphere.forgetColour ≫ strictHom u)
    (hempty : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π)
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)
    (S' : SelectedFixedPoint ι u π S.plane S.plane_restrict x) :
    ∃ (Q : FinBimodCat k (vect k) (vect k)) (s : regular (vect k) ⟶ Q)
      (t : Q ⟶ regular (vect k)), IsSemisimple Q.carrier ∧
      (∀ x : s ⟶ s, ∃ r : k, x = r • 𝟙 s) ∧ (∀ x : t ⟶ t, ∃ r : k, x = r • 𝟙 t) ∧
      SSet.π₀.mk (X := (A.obj (1 : ℕ)).obj (op ((appendZeroFunctor 2 1).obj (cellIndex 1 1))))
          (Handles.discValue (Normalisation.orientedImage ι S'.oriented) orientedDisc) =
        SSet.π₀.mk (Handles.labelSquare P s) ∧
      SSet.π₀.mk (X := (A.obj (1 : ℕ)).obj (op ((appendZeroFunctor 2 1).obj (cellIndex 1 1))))
          (Handles.discValue (Normalisation.orientedImage ι S'.oriented) reversedDisc) =
        SSet.π₀.mk (Handles.labelSquare P t) := by
  obtain ⟨Q, cQ, s, hso, hs, hst, -⟩ := S.exists_disc_squares hcut hempty hA
  have hQ : IsSemisimple Q.carrier := S.isSemisimple_disc cQ
  obtain ⟨t, ⟨adj⟩⟩ := FinBimodCat.exists_rightAdjoint_of_isSemisimple s
  obtain ⟨hs₁, ht₁⟩ := S.exists_eq_smul_id_disc cQ hs adj
  exact ⟨Q, s, t, hQ, hs₁, ht₁,
    Normalisation.π₀_mk_discValue_postcomp ι S'.oriented _ (hso S') _,
    Normalisation.π₀_mk_discValue_postcomp ι S'.oriented _ (hst S' ⟨adj⟩) _⟩

end Squares

end FusionFieldTheory
