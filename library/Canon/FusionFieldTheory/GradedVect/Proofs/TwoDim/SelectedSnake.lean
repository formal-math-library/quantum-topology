/-
The square of a selected cap over a cell which a unit of the reading inverts.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.CapDetection
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedCorner
import Canon.FusionFieldTheory.Proofs.Adjoints.ReflectConjugate
import Canon.FusionFieldTheory.Proofs.Extension.ModelInclusion
import Canon.Lemmas.FusionFieldTheory.Dualizable.Reading

/-!
# The selected square over an invertible circle

Let the map of models of a part take the short edges of the top of the selected boundary to
conjugates of adjoint 1-morphisms `c ⊣ e` by equivalences, and let the classes of a given arrow
out of the long edge be, after the bracket of the short edges, over the conjugate of a cell out
of `c ≫ e` which the unit inverts, the conjugation being the same. Then the unit is reflected to
the square of a universal cap with exactly the selected boundary, where composition with the
arrow detects the turn as soon as units do so with the cells they invert.

## Main results

* `FusionFieldTheory.TwoDim.exists_selectedSquare`: **the selected square.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge Canon.Bordism CobordismLow
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Slices (directionSimplices)
open CobordismGeneral.Values (planeCapBoundary)
open FusionFieldTheory.Extension (targetMap modelMap)
open FusionFieldTheory.RotationSphere
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.TwoDim

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {F : C ⟶ C'}
  (hF : ∀ n K, IsComponentInclusion ((F.app n).app K))
  (harr : ∀ a, ContainsArrows ((Bridge.cellsMap 1 (F.app oneLabel)).app a))
  (hC : IsSymmetricMonoidalComplete C)
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model C'))}
  {g : planeRegular.toDiagram ⟶ model C} {π : pointDiagram ⟶ model C}
  (hg : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π) (s : directionSimplices _⦋0⦌)

include hF harr hg in
/-- **The selected square.** If the images of the short edges of the top are conjugates of
`c ⊣ e` and the classes of the arrow `x` out of the long edge are, after the bracket and up to
invertible cells, over the conjugate by the same isomorphisms of a cell `κ` which the unit
inverts, the short edges are adjoint by a unit over that of `c ⊣ e`, and some universal cap with
the selected boundary has a pinned square with idle columns over it, whose class followed by those
of `x` is invertible, composition with `x` detecting the turn at its pinned squares with idle
columns. -/
theorem exists_selectedSquare {L : levelPoint (pinned (diagramCells (model C))) 2}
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
    {p q : LabelBicat hN oneLabel} {c : p ⟶ q} {e : q ⟶ p}
    (e₀ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap F) oneLabel).obj a) p)
    (e₁ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap F) oneLabel).obj b) q)
    (j₁ : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap F) oneLabel).map f₁ ≅ (e₀.hom ≫ c) ≫ e₁.inv)
    (j₂ : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap F) oneLabel).map f₂ ≅ e₁.hom ≫ e ≫ e₀.inv)
    {h : p ⟶ p} (κ : c ≫ e ⟶ h) (adj : c ⊣ e) [IsIso (adj.unit ≫ κ)]
    (hη : ∀ (adj' : f₁ ⊣ f₂) {g' : a ⟶ a} (ψ : f₁ ≫ f₂ ⟶ g'),
      IsIso (adj'.unit ≫ ψ) → CellsDetectTurn adj'.unit ψ)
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
  let hM := Local.isSymmetricMonoidalComplete_curry_model hC
  let Φ := targetMap hM hN (modelMap F) oneLabel
  have hff := Extension.full_faithful_modelMap hF harr (hM := hM) (hM' := hN)
  have := (hff a a).1
  have := (hff b b).1
  have := (hff a a).2
  have := (hff a b).2
  have := (hff b a).2
  obtain ⟨adj', he⟩ := exists_adjunction_of_conjugate Φ e₀ e₁ j₁ j₂ adj
  obtain ⟨y, k₀, w, hy, hyb, hk₀, hk₀c, hwk, φ, hφ, hγ⟩ :=
    exists_selectedCorner hg s hC hL hLp ha i₀₁ i₁₂ adj'
  suffices hiso : ∀ r : (HigherCat.mapSpace (pinned (diagramCells (model C)) _⦋1⦌)
      (edgeOf (pinned (diagramCells (model C))) L 0 2) d) _⦋0⦌,
      (sourceIncl (pinned (diagramCells (model C)) _⦋1⦌) d _).app (op ⦋0⦌) r = x →
      ∀ v : (⟨edgeOf (pinned (diagramCells (model C))) L 0 2⟩ : HoPoint
          ((isMarked_pinned (isSegalSpace_cells_row hM (1 : ℕ))
            (isSegalSpace_cells_column hM (1 : ℕ))).isPinned.segal 1)) ⟶ ⟨d⟩,
        HoPoint.arrow v =
            ⟨edgeOf (pinned (diagramCells (model C))) L 0 2, d, SSet.π₀.mk r⟩ →
          IsIso (w ≫ v) by
    refine ⟨y, k₀, w, adj', hy, hyb, ⟨hk₀, hk₀c, hwk, hiso, ⟨φ, hφ, hγ⟩, he⟩,
      fun k hk hkc r hr ↦
      compositionDetectsTurn_selectedCorner hC i₀₁ i₁₂ adj'
        hk₀ hk₀c hwk φ hγ (fun {_} ψ hψ ↦ hη adj' ψ hψ) ?_ k hk hkc r hr⟩
    rw [show edgeTarget (pinned (diagramCells (model C)) _⦋1⦌) k₀ =
        edgeOf (pinned (diagramCells (model C))) L 0 2 from
      (congrArg (fun c : HoArrow _ ↦ c.tgt) hwk).symm]
    exact hiso
  intro r hr v hv
  obtain ⟨g', ψ, o, t, ho, rfl, hψ⟩ := hx r hr v hv
  have hi : IsIso (adj'.unit ≫ ψ) :=
    isIso_unit_comp_of_conjugate Φ e₀ e₁ j₁ j₂ he ψ κ t hψ
  have : IsIso ((show (idArr a).point ⟶ (f₁ ≫ f₂).point from adj'.unit) ≫
      (show (f₁ ≫ f₂).point ⟶ g'.point from ψ)) :=
    ⟨⟨hi.out.choose, hi.out.choose_spec⟩⟩
  rw [← Category.assoc w, hγ, Category.assoc, ← Category.assoc (show (idArr a).point ⟶ _ from
    adj'.unit)]
  infer_instance

end FusionFieldTheory.TwoDim
