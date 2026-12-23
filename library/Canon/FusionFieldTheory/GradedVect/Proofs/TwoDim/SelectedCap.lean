/-
The selected cap at graded vector spaces.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedLabel
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.UnitDetection
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedSnake

/-!
# The selected cap at graded vector spaces

In the model of a part of a presented target, let the first short edge of the top of the selected
boundary be conjugate to a boundary left adjoint to the evaluation of `Vec_G^ω`, and let the
arrow out of the long edge be, in some conjugation of both short edges to adjoint 1-morphisms,
over a cell which the unit inverts. The label of a unit of the boundary has endomorphisms zero or
invertible, so units of adjunctions between the short edges detect the loop of one turn, and the
selected square detects it with the arrow.

* `FusionFieldTheory.TwoDim.exists_selectedCap`: **the selected cap.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge Canon.Bordism CobordismLow
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Slices (directionSimplices)
open CobordismGeneral.Values (planeCapBoundary)
open FusionFieldTheory.Extension (targetMap modelMap)
open FusionFieldTheory.Dualizable FusionFieldTheory.RotationSphere TensorCat TensorCat.FinBimodCat
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.TwoDim

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {F : C ⟶ A ⋙ truncation 2 1}
  (hF : ∀ n K, IsComponentInclusion ((F.app n).app K))
  (harr : ∀ a, ContainsArrows ((Bridge.cellsMap 1 (F.app oneLabel)).app a))
  (hC : IsSymmetricMonoidalComplete C)
  {g : planeRegular.toDiagram ⟶ model C} {π : pointDiagram ⟶ model C}
  (hg : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π) (s : directionSimplices _⦋0⦌)
  {G : Type} [Group G] [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ)
  {E : FinTensorCat.{0, 0, 1} k}
  (T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)

include hF harr hg in
/-- **The selected cap.** Let the short edges be conjugate to a boundary left adjoint to the
evaluation of `Vec_G^ω`, and the arrow `x` out of the long edge be, in some conjugation of them to
adjoint 1-morphisms, over a cell which the unit inverts. Then the short edges are adjoint by a
unit over that one, and some universal cap with the selected boundary has a pinned square with
idle columns over it, whose class followed by those of `x` is invertible, composition with `x`
detecting the turn at its pinned squares with idle columns. -/
theorem exists_selectedCap {L : levelPoint (pinned (diagramCells (model C))) 2}
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary s)
        (model C)).app (op ⦋0⦌) (mapSpace.ofHom g)))
    (hLp : ∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      pinPoint (pointCell π 0 0))
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (ha : a.mark = pointCell π 0 0) {f₁ : a ⟶ b} {f₂ : b ⟶ a}
    (i₀₁ : (isMarked_pinned (isSegalSpace_cells_row
      (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)) (isSegalSpace_cells_column
        (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))).isPinned.Cell
          (edgeOf (pinned (diagramCells (model C))) L 0 1) f₁.edge) [IsIso i₀₁]
    (i₁₂ : (isMarked_pinned (isSegalSpace_cells_row
      (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)) (isSegalSpace_cells_column
        (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))).isPinned.Cell
          (edgeOf (pinned (diagramCells (model C))) L 1 2) f₂.edge) [IsIso i₁₂]
    {c : FinBimodCat k (FinTensorCat.vect k) E}
    (adj₀ : (toModelReading hN (labelReading P hA₂)).one c ⊣
      (toModelReading hN (labelReading P hA₂)).one T.evaluation)
    (i₀ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap F) oneLabel).obj a)
        ((toModelReading hN (labelReading P hA₂)).pt (FinTensorCat.vect k)))
    (i₁ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap F) oneLabel).obj b) ((toModelReading hN (labelReading P hA₂)).pt E))
    (j₀ : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap F) oneLabel).map f₁ ≅
        (i₀.hom ≫ (toModelReading hN (labelReading P hA₂)).one c) ≫ i₁.inv)
    {p q : LabelBicat hN oneLabel} {c' : p ⟶ q} {d' : q ⟶ p}
    (e₀ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap F) oneLabel).obj a) p)
    (e₁ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap F) oneLabel).obj b) q)
    (j₁ : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap F) oneLabel).map f₁ ≅ (e₀.hom ≫ c') ≫ e₁.inv)
    (j₂ : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap F) oneLabel).map f₂ ≅ e₁.hom ≫ d' ≫ e₀.inv)
    {h : p ⟶ p} (κ : c' ≫ d' ⟶ h) (adj : c' ⊣ d')
    [IsIso (adj.unit ≫ κ)]
    {d : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (x : (arrowsInto (pinned (diagramCells (model C)) _⦋1⦌) d) _⦋0⦌)
    (hx : ∀ r : (HigherCat.mapSpace (pinned (diagramCells (model C)) _⦋1⦌)
        (edgeOf (pinned (diagramCells (model C))) L 0 2) d) _⦋0⦌,
      (sourceIncl (pinned (diagramCells (model C)) _⦋1⦌) d _).app (op ⦋0⦌) r = x →
      ∀ v : (⟨edgeOf (pinned (diagramCells (model C))) L 0 2⟩ : HoPoint
          ((isMarked_pinned (isSegalSpace_cells_row
            (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)) (isSegalSpace_cells_column
              (Local.isSymmetricMonoidalComplete_curry_model hC)
                (1 : ℕ))).isPinned.segal 1)) ⟶ ⟨d⟩,
        HoPoint.arrow v =
            ⟨edgeOf (pinned (diagramCells (model C))) L 0 2, d, SSet.π₀.mk r⟩ →
        ∃ (g' : a ⟶ a) (ψ : f₁ ≫ f₂ ⟶ g')
          (o : g'.point ⟶ (⟨d⟩ : HoPoint ((isMarked_pinned (isSegalSpace_cells_row
            (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)) (isSegalSpace_cells_column
              (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))).isPinned.segal 1)))
          (t : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
            (modelMap F) oneLabel).map g' ≅ e₀.hom ≫ h ≫ e₀.inv),
          IsIso o ∧
          v = bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide) (by decide)
              i₀₁ i₁₂ ≫ (show (f₁ ≫ f₂).point ⟶ g'.point from ψ) ≫ o ∧
          (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
              (modelMap F) oneLabel).map₂ ψ ≫ t.hom =
            (conjugateMapCompIso (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
              (modelMap F) oneLabel) e₀ e₁ j₁ j₂).hom ≫ e₀.hom ◁ (κ ▷ e₀.inv)) :
    ∃ (y : (mapSpace (Local.part Local.pairCorner).toDiagram (model C)) _⦋0⦌)
      (k₀ : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (w : (isMarked_pinned (isSegalSpace_cells_row
        (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)) (isSegalSpace_cells_column
          (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))).isPinned.Cell
            (edgeOf (pinned (diagramCells (model C))) (Bridge.levelMap
              (SimplexCategory.σ (0 : Fin 1)) (pinPoint (pointCell π 0 0))) 0 1)
            (edgeOf (pinned (diagramCells (model C))) L 0 2))
      (adjU : f₁ ⊣ f₂),
      SSet.π₀.mk y ∈ Local.capClasses hC ∧
      (cornerBoundaryMap (model C)).app (op ⦋0⦌) y =
        (mapSpace.precomp (planeCapBoundary s) (model C)).app (op ⦋0⦌) (mapSpace.ofHom g) ∧
      (imageAt (pinnedι (diagramCells (model C))) k₀ = cornerBox y ∧
        (squareColumns (pinned (diagramCells (model C))) (op ⦋1⦌)).app (op ⦋0⦌) k₀ =
          (idleColumn (pinPoint (pointCell π 0 0)), idleColumn (pinPoint (pointCell π 0 0))) ∧
        HoPoint.arrow w = HoArrow.ofEdge k₀ ∧
        (∀ r : (HigherCat.mapSpace (pinned (diagramCells (model C)) _⦋1⦌)
            (edgeOf (pinned (diagramCells (model C))) L 0 2) d) _⦋0⦌,
          (sourceIncl (pinned (diagramCells (model C)) _⦋1⦌) d _).app (op ⦋0⦌) r = x →
          ∀ v : (⟨edgeOf (pinned (diagramCells (model C))) L 0 2⟩ : HoPoint
              ((isMarked_pinned (isSegalSpace_cells_row
                (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
                (isSegalSpace_cells_column (Local.isSymmetricMonoidalComplete_curry_model hC)
                  (1 : ℕ))).isPinned.segal 1)) ⟶ ⟨d⟩,
            HoPoint.arrow v =
                ⟨edgeOf (pinned (diagramCells (model C))) L 0 2, d, SSet.π₀.mk r⟩ →
              IsIso (w ≫ v)) ∧
        (∃ φ : (isMarked_pinned (isSegalSpace_cells_row
            (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)) (isSegalSpace_cells_column
              (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))).isPinned.Cell
                (edgeOf (pinned (diagramCells (model C))) (Bridge.levelMap
                  (SimplexCategory.σ (0 : Fin 1)) (pinPoint (pointCell π 0 0))) 0 1)
                (idArr a).edge,
          IsIso φ ∧ w ≫ bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide)
              (by decide) i₀₁ i₁₂ = φ ≫ adjU.unit) ∧
        (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
              (modelMap F) oneLabel).map₂ adjU.unit ≫
            (conjugateMapCompIso (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
              (modelMap F) oneLabel) e₀ e₁ j₁ j₂).hom =
          ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
              (modelMap F) oneLabel).mapId a).hom ≫
            e₀.unit.hom ≫ e₀.hom ◁ ((λ_ e₀.inv).inv ≫ adj.unit ▷ e₀.inv)) ∧
      ∀ k : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋1⦌) _⦋0⦌,
        imageAt (pinnedι (diagramCells (model C))) k = cornerBox y →
        (squareColumns (pinned (diagramCells (model C))) (op ⦋1⦌)).app (op ⦋0⦌) k =
            (idleColumn (pinPoint (pointCell π 0 0)), idleColumn (pinPoint (pointCell π 0 0))) →
        ∀ r : (HigherCat.mapSpace (pinned (diagramCells (model C)) _⦋1⦌)
          (edgeTarget (pinned (diagramCells (model C)) _⦋1⦌) k) d) _⦋0⦌,
          (sourceIncl (pinned (diagramCells (model C)) _⦋1⦌) d _).app (op ⦋0⦌) r = x →
            CompositionDetectsTurn (HigherCat.mapSpace.point _ k rfl rfl) r := by
  obtain ⟨Q, ⟨cQ⟩⟩ := exists_composite c T.evaluation
  obtain ⟨σ, hσ, hσ'⟩ := Boundary.exists_unit_label_vecG (toModelReading hN (labelReading P hA₂))
    ω T adj₀ cQ
  exact exists_selectedSquare hF harr hC hg s hL hLp ha i₀₁ i₁₂ e₀ e₁ j₁ j₂ κ adj
    (fun adj' _ ψ _ ↦ cellsDetectTurn_adjunction_unit P hA₂ hF adj' ψ adj₀ cQ σ hσ hσ'
      Boundary.id_id_regular_vect_ne_zero (i := i₀.hom) (j := i₁.inv)
      ⟨i₀.inv, ⟨i₀.unit⟩, ⟨i₀.counit⟩⟩ ⟨i₁.hom, ⟨i₁.counit.symm⟩, ⟨i₁.unit.symm⟩⟩
      (j₀ ≪≫ α_ _ _ _)) x hx

end FusionFieldTheory.TwoDim
