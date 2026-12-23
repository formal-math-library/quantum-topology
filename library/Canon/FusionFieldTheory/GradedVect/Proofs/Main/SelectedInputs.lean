/-
The inputs of the selected cap from a theory of curves with a value over a tensor category.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.ObjectImage
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.PointValue
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedEdges
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedFibre
import Canon.Lemmas.FusionFieldTheory.RotationSphere.DetectsTurn

/-!
# Inputs of the selected cap

Let `ι : D ⟶ A` send `d` into the component of a tensor category `B`, the model of the truncation
of `D` having adjoint elbows at points in the component of `d`. A theory of curves with the value
`d` that is a point on empty curves extends to bordisms without critical points, and over every
direction the short edges of the selected boundary are adjoint and conjugate to a left adjoint of
the evaluation of `B` and to this evaluation.

## Main results

* `FusionFieldTheory.exists_selectedInputs`: **the inputs of the selected cap.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge Canon.Bordism CobordismLow
  TensorCat
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.Slices (directionSimplices forgetLast HasAdjointElbows)
open CobordismGeneral.Values (planeCapBoundary)
open FusionFieldTheory.Extension (targetMap modelMap)
open FusionFieldTheory.Dualizable FusionFieldTheory.TwoDim
open FusionFieldTheory.SeparablePart (toModelCells)
open HigherCat.NUpleSimplicialSpace (truncation)
open Canon (mapSpace)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hA : IsSymmetricMonoidalComplete A)
  (hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))
  (hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1))))
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ A) {d : (D.obj (1 : ℕ)).Obj}
  (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))

include hA hA₂ hN in
/-- **The inputs of the selected cap.** -/
theorem exists_selectedInputs (hd : HasDuals (D ⋙ truncation 2 1))
    (hel : ∀ {x : levelPoint (labelCells (model (D ⋙ truncation 2 1)) 1) 0},
      SSet.π₀.mk x = SSet.π₀.mk (mapPoint (toModelCells D) (objMark (D.obj (1 : ℕ)) d)) →
        HasAdjointElbows (Local.isSymmetricMonoidalComplete_curry_model hC) x)
    {B E : FinTensorCat.{0, 0, 1} k} [IsSemisimple B.carrier] [IsSemisimple B.mop.carrier]
    (T : FinTensorCat.Product B B.mop E)
    (hde : SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) d) =
      SSet.π₀.mk (P.obj B))
    {u : (coherentNat (forgetLast ⋙ CobordismLow.Opens.fieldBord (frameType 1 1))
      (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
    {p : (mapSpace pointDiagram (model (D ⋙ truncation 2 1))) _⦋0⦌}
    (hp : (mapSpace.precomp emptyCurves.ι (model _)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) u) =
      (mapSpace.precomp (toPoint emptyCurves.toDiagram) (model _)).app (op ⦋0⦌) p)
    (hu : SSet.π₀.mk ((evalBase _).app (op ⦋0⦌) ((constantColour _).app (op ⦋0⦌)
        ((RotationSphere.smoothTheory _).app (op ⦋0⦌) u))) =
      SSet.π₀.mk (((D.obj (1 : ℕ)).map
        (toZero ((appendZeroFunctor 2 1).obj (zeroIndex 2))).op).app (op ⦋0⦌) d))
    (s : directionSimplices _⦋0⦌) :
    ∃ (g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1))
      (π : pointDiagram ⟶ model (D ⋙ truncation 2 1))
      (L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2)
      (a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel)
      (f₁ : a ⟶ b) (f₂ : b ⟶ a)
      (e₀ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC)
        hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a)
          ((toModelReading hN (labelReading P hA₂)).pt (FinTensorCat.vect k)))
      (e₁ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC)
        hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj b)
          ((toModelReading hN (labelReading P hA₂)).pt E))
      (c : FinBimodCat k (FinTensorCat.vect k) E),
      emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π ∧
      emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π ∧
      planeInclusion ≫ g = Functor.whiskerLeft forgetLast planeSlice ≫
        RotationSphere.forgetColour ≫ strictHom u ∧
      RotationSphere.regularFields ≫ g = RotationSphere.forgetColour ≫ strictHom u ∧
      mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary s)
        (model _)).app (op ⦋0⦌) (mapSpace.ofHom g)) ∧
      (∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
        pinPoint (pointCell π 0 0)) ∧
      a.mark = pointCell π 0 0 ∧
      f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1 ∧
      f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2 ∧
      Nonempty (Bicategory.Adjunction f₁ f₂) ∧
      Nonempty (Bicategory.Adjunction ((toModelReading hN (labelReading P hA₂)).one c)
        ((toModelReading hN (labelReading P hA₂)).one T.evaluation)) ∧
      Nonempty ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
          (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map f₁ ≅
        (e₀.hom ≫ (toModelReading hN (labelReading P hA₂)).one c) ≫ e₁.inv) ∧
      Nonempty ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
          (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map f₂ ≅
        e₁.hom ≫ (toModelReading hN (labelReading P hA₂)).one T.evaluation ≫ e₀.inv) := by
  obtain ⟨g, π, -, hcu, he, hin, hreg⟩ := exists_selectedTheory hC hp
  have hv := π₀_mk_curveCell_strictHom_objMark u hu Slices.baseDirection
  obtain ⟨L, a, b, f₁, f₂, e₀, e₁, c, h⟩ :=
    exists_selectedEdges he hreg s hC P hA hA₂ (hN := hN)
      (Functor.whiskerRight ι (truncation 2 1)) hd (hel rfl) hv T
      (π₀_mk_modelMap_objMark ι hde rfl)
  exact ⟨g, π, L, a, b, f₁, f₂, e₀, e₁, c, hcu, he, hin, hreg, h⟩

end FusionFieldTheory
