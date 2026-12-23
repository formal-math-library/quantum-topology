/-
The loop of one turn at a selected cap.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedCap
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedNullTurn

/-!
# The loop of one turn at a selected cap

Let a theory of curves which is a point on empty curves extend to bordisms without critical
points, the first short edge of the selected boundary being conjugate to a boundary left adjoint
to the evaluation of `Vec_G^ω`, and the arrow of the long side being, in some conjugation of both
short edges to adjoint 1-morphisms, over a cell inverted by the unit. Then a theory of the plane
over it has the selected cap and its loop of one turn bounds.

* `FusionFieldTheory.exists_selectedTurn`: **the selected point with a null turn.**
-/

open CategoryTheory Simplicial Opposite HigherBord Canon.Bordism CobordismLow TensorCat
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge (pinned pinnedι mapPoint levelPoint isMarked_pinned)
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Slices (directionSimplices forgetLast)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Values (planeCap planeCapBoundary)
open FusionFieldTheory.Extension (targetMap modelMap)
open FusionFieldTheory.Dualizable (labelReading)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {F : C ⟶ A ⋙ truncation 2 1}
  (hF : ∀ n K, IsComponentInclusion ((F.app n).app K))
  (harr : ∀ a, ContainsArrows ((Bridge.cellsMap 1 (F.app oneLabel)).app a))
  (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model C} {π : pointDiagram ⟶ model C}
  (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π)
  (hg : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π)
  (hcut : planeInclusion ≫ g =
    Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
  (hreg : regularFields ≫ g = forgetColour ≫ strictHom u)
  (s : directionSimplices _⦋0⦌) {G : Type} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ) {E : FinTensorCat.{0, 0, 1} k}
  (T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)

include hF harr hC hD hu hg hcut hreg in
/-- **The selected point with a null turn.** If `Φ` lifts the values on closed arcs, pinned at the
point, to arrows whose value at the square of the cap is over a cell which a unit of the short
edges inverts, then a universal cap with the selected boundary extends the theory without critical
points to a theory of the plane over the theory of curves along whose orbit the loop of one turn
bounds; a pinned square over the cap is given, over a unit of the short edges above the given
one, whose class followed by those of the arrows at the square of the cap is invertible. -/
theorem exists_selectedTurn {L : levelPoint (pinned (diagramCells (model C))) 2}
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary s)
        (model C)).app (op ⦋0⦌) (mapSpace.ofHom g)))
    (hLp : ∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      pinPoint (pointCell π 0 0))
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (ha : a.mark = pointCell π 0 0) {f₁ : a ⟶ b} {f₂ : b ⟶ a}
    (h₁ : f₁.edge = edgeOf (pinned (diagramCells (model C))) L 0 1)
    (h₂ : f₂.edge = edgeOf (pinned (diagramCells (model C))) L 1 2)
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
    (Φ : (closedArcs : SSet.{0}) ⟶ arrowsInto (pinned (diagramCells (model C)) _⦋1⦌) d)
    (hΦ : (Φ ≫ hoPullback.snd _ _) ≫
        ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌) =
      closedArcs.ι ≫ (strictHom u).app (Local.Index.mk 1 (cellIndex 1 0)))
    (hΦp : (Φ ≫ hoPullback.snd _ _) ≫ squareColumns (pinned (diagramCells (model C))) (op ⦋0⦌) =
      SSet.const (pinPoint (pointCell π 0 0), pinPoint (pointCell π 0 0)))
    (hx : ∀ r : (HigherCat.mapSpace (pinned (diagramCells (model C)) _⦋1⦌)
        (edgeOf (pinned (diagramCells (model C))) L 0 2) d) _⦋0⦌,
      (sourceIncl (pinned (diagramCells (model C)) _⦋1⦌) d _).app (op ⦋0⦌) r =
          Φ.app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)) →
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
              (eqToHom (congrArg HoPoint.mk h₁.symm)) (eqToHom (congrArg HoPoint.mk h₂.symm)) ≫
            (show (f₁ ≫ f₂).point ⟶ g'.point from ψ) ≫ o ∧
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
      (adjU : f₁ ⊣ f₂)
      (_ : SSet.π₀.mk y ∈ Local.capClasses hC)
      (_ : imageAt (pinnedι (diagramCells (model C))) k₀ = cornerBox y ∧
        (squareColumns (pinned (diagramCells (model C))) (op ⦋1⦌)).app (op ⦋0⦌) k₀ =
          (idleColumn (pinPoint (pointCell π 0 0)), idleColumn (pinPoint (pointCell π 0 0))) ∧
        HoPoint.arrow w = HoArrow.ofEdge k₀ ∧
        (∀ r : (HigherCat.mapSpace (pinned (diagramCells (model C)) _⦋1⦌)
            (edgeOf (pinned (diagramCells (model C))) L 0 2) d) _⦋0⦌,
          (sourceIncl (pinned (diagramCells (model C)) _⦋1⦌) d _).app (op ⦋0⦌) r =
              Φ.app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)) →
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
              (by decide) (eqToHom (congrArg HoPoint.mk h₁.symm))
                (eqToHom (congrArg HoPoint.mk h₂.symm)) = φ ≫ adjU.unit) ∧
        (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
              (modelMap F) oneLabel).map₂ adjU.unit ≫
            (conjugateMapCompIso (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
              (modelMap F) oneLabel) e₀ e₁ j₁ j₂).hom =
          ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
              (modelMap F) oneLabel).mapId a).hom ≫
            e₀.unit.hom ≫ e₀.hom ◁ ((λ_ e₀.inv).inv ≫ adj.unit ▷ e₀.inv))
      (hyg : (cornerBoundaryMap (model C)).app (op ⦋0⦌) y =
        (mapSpace.precomp (planeCapBoundary s) (model C)).app (op ⦋0⦌) (mapSpace.ofHom g))
      (t : fieldBord (frameType 2 2) ⟶ model C) (_ : planeRegular.ι ≫ t = g)
      (hc : (cornerBoundaryMap (model C)).app (op ⦋0⦌)
          ((mapSpace.precomp (planeCap s) (model C)).app (op ⦋0⦌) (mapSpace.ofHom t)) =
        (mapSpace.precomp (planeCapBoundary s) (model C)).app (op ⦋0⦌) (mapSpace.ofHom g))
      (ht : (restrictFields C).app (op ⦋0⦌) ((Bridge.coherentNatIso _
          (Functor.uncurry.obj C)).inv.app (op ⦋0⦌) (mapSpace.ofHom t)) =
        (forgetColourTheory C).app (op ⦋0⦌) u),
      SSet.π₀.mk (strictVertex (cornerBoundaryMap (model C)) _ hc) =
          SSet.π₀.mk (strictVertex (cornerBoundaryMap (model C)) y hyg) ∧
        (letI := fieldsFibreModObj C u
         IsNullTurn (orbitAt planeRotations (strictVertex (restrictFields C) _ ht) ≫
          discFibreEvaluation C u)) := by
  obtain ⟨y, k₀, w, adjU, hy, hyg, hk₀, hdet⟩ :=
    exists_selectedCap P hA₂ hF harr hC hg s ω T hL hLp ha
    (eqToHom (congrArg HoPoint.mk h₁.symm)) (eqToHom (congrArg HoPoint.mk h₂.symm))
    adj₀ i₀ i₁ j₀ e₀ e₁ j₁ j₂ κ adj _ hx
  exact ⟨y, k₀, w, adjU, hy, hk₀, hyg,
    exists_selectedNullTurn hC hD hu hg hcut hreg s hy hyg Φ hΦ hΦp hdet⟩

end FusionFieldTheory
