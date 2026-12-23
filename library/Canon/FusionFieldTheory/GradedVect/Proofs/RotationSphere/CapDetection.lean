/-
Detection of the loop of one turn at the square of a selected cap.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.LabelTransport
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.PointDetection
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedCorner

/-!
# Detection at the square of a selected cap

The square of a cap is, between invertible cells, the unit of an adjunction. If the unit detects
the turn with every cell which composes with it to an isomorphism, composition detects the turn
at the square followed by any arrow which composes with it to an isomorphism.

## Main results

* `FusionFieldTheory.RotationSphere.compositionDetectsTurn_of_square`: the general square.
* `FusionFieldTheory.RotationSphere.compositionDetectsTurn_selectedCorner`: **at the square of a
  selected corner**, for every pinned square with the same image and columns.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open scoped Bicategory
open CobordismLow.Local (model)
open FusionFieldTheory.TwoDim (pointCell)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.RotationSphere

/-- A pinned square is determined by its image and its two columns. -/
theorem pinnedSquare_ext {W : SimplicialObject (SimplicialObject SSet.{0})}
    {k k' : ((pinned W _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (h : imageAt (pinnedι W) k = imageAt (pinnedι W) k')
    (hc : (squareColumns (pinned W) (op ⦋1⦌)).app (op ⦋0⦌) k =
      (squareColumns (pinned W) (op ⦋1⦌)).app (op ⦋0⦌) k') : k = k' := by
  refine eq_of_const_eq ((isPullback_pinned_columns (Y := W) (op ⦋1⦌)).hom_ext ?_ ?_)
  · rw [SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const h
  · rw [SSet.const_comp, SSet.const_comp, hc]

/-- Detection carried to a pair conjugate to a detecting one. -/
theorem detectsTurnAt_of_conjugate {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z}
    (hc : IsCompleteSegalSpace Z) {p q r p' q' : HoPoint hZ} {u : p ⟶ q} {v : q ⟶ r}
    {η : p' ⟶ q'} (i : p ⟶ p') [IsIso i] (j : q ⟶ q') [IsIso j] (hu : u ≫ j = i ≫ η)
    (h : DetectsTurnAt η (inv j ≫ v)) : DetectsTurnAt u v := by
  have hd := DetectsTurnAt.conj hc h (asIso i).symm (asIso j).symm (Iso.refl r)
  have e₁ : (asIso i).symm.inv ≫ η ≫ (asIso j).symm.hom = u := by
    simp only [Iso.symm_inv, Iso.symm_hom, asIso_hom, asIso_inv]
    rw [← Category.assoc, ← hu, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have e₂ : (asIso j).symm.inv ≫ (inv j ≫ v) ≫ (Iso.refl r).hom = v := by
    simp only [Iso.symm_inv, asIso_hom, Iso.refl_hom, Category.comp_id, IsIso.hom_inv_id_assoc]
  rwa [e₁, e₂] at hd

/-- A composite with a conjugate of an invertible composite is invertible. -/
theorem isIso_comp_inv_of_comm {D : Type*} [Category D] {p q r p' q' : D} {u : p ⟶ q} {v : q ⟶ r}
    {η : p' ⟶ q'} (i : p ⟶ p') [IsIso i] (j : q ⟶ q') [IsIso j] (hu : u ≫ j = i ≫ η)
    (h : IsIso (u ≫ v)) : IsIso (η ≫ inv j ≫ v) := by
  rw [show η = inv i ≫ u ≫ j by rw [hu, IsIso.inv_hom_id_assoc]]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  infer_instance

/-- **Detection at a square conjugate to a cell**: if the cell detects the turn with every cell
composing with it to an isomorphism, so does composition at the square and every arrow composing
with it to an isomorphism. -/
theorem compositionDetectsTurn_of_square {W : SimplicialObject (SimplicialObject SSet.{0})}
    {S : Type} {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}
    (hW : IsCompleteSegalSpace (W _⦋1⦌)) {a b : MarkedBicat h} {g g' : MarkedArr h a b}
    {η : g ⟶ g'} (hη : ∀ {g'' : MarkedArr h a b} (ψ : g' ⟶ g''),
      IsIso (η ≫ ψ) → CellsDetectTurn η ψ)
    {p q : HoPoint (h.isPinned.segal 1)} (w : p ⟶ q) (i : p ⟶ g.point) [IsIso i]
    (j : q ⟶ g'.point) [IsIso j] (hw : w ≫ j = i ≫ η) {k : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk : HoPoint.arrow w = HoArrow.ofEdge k) {d : ((W _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (r : (HigherCat.mapSpace (W _⦋1⦌) (edgeTarget (W _⦋1⦌) k) d) _⦋0⦌)
    {v : q ⟶ (⟨d⟩ : HoPoint (h.isPinned.segal 1))}
    (hv : HoPoint.arrow v = ⟨edgeTarget (W _⦋1⦌) k, d, SSet.π₀.mk r⟩) (hiso : IsIso (w ≫ v))
    {a' : ((W _⦋1⦌) _⦋0⦌) _⦋0⦌} (hs : edgeSource (W _⦋1⦌) k = a') :
    CompositionDetectsTurn (HigherCat.mapSpace.point (W _⦋1⦌) k hs rfl) r := by
  let v' : g'.point ⟶ (⟨d⟩ : HoPoint (h.isPinned.segal 1)) := inv j ≫ v
  obtain ⟨g'', ψ, hg'', hψ⟩ := exists_markedArr_arrow g' (HoPoint.arrow v') rfl
  obtain ⟨e, h₁, h₂⟩ := g''
  obtain rfl : e = d := hg''
  have hψ' : (show g'.point ⟶ (⟨e⟩ : HoPoint (h.isPinned.segal 1)) from ψ) = v' :=
    HoPoint.arrow_injective hψ
  have hcomp : IsIso ((show g.point ⟶ g'.point from η) ≫
      (show g'.point ⟶ (⟨e⟩ : HoPoint (h.isPinned.segal 1)) from ψ)) := by
    rw [hψ']
    exact isIso_comp_inv_of_comm i j hw hiso
  have hiso' : IsIso (η ≫ ψ) := ⟨⟨hcomp.out.choose, hcomp.out.choose_spec⟩⟩
  have hd : DetectsTurnAt (show g.point ⟶ g'.point from η) v' := hψ' ▸ hη ψ hiso'
  exact DetectsTurnAt.compositionDetectsTurn_point (u := w) (v := v)
    (detectsTurnAt_of_conjugate hW i j hw hd) hk hv hs r rfl

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Detection at the square of a selected corner.** With the data of
`TwoDim.exists_selectedCorner`, let the unit detect the turn with every cell composing with it to
an isomorphism, and let every class of an arrow given by `x` compose with the square to an
isomorphism. Then at every pinned square of `y` with the idle columns composition detects the
turn with the arrows given by `x`. -/
theorem compositionDetectsTurn_selectedCorner (hC : IsSymmetricMonoidalComplete C)
    {π : FusionFieldTheory.TwoDim.pointDiagram ⟶ model C}
    {L : levelPoint (pinned (diagramCells (model C))) 2}
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    {f₁ : a ⟶ b} {f₂ : b ⟶ a}
    (i₀₁ : (isMarked_pinned (isSegalSpace_cells_row
      (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)) (isSegalSpace_cells_column
        (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))).isPinned.Cell
          (edgeOf (pinned (diagramCells (model C))) L 0 1) f₁.edge) [IsIso i₀₁]
    (i₁₂ : (isMarked_pinned (isSegalSpace_cells_row
      (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)) (isSegalSpace_cells_column
        (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))).isPinned.Cell
          (edgeOf (pinned (diagramCells (model C))) L 1 2) f₂.edge) [IsIso i₁₂]
    (adj : f₁ ⊣ f₂) {y : (mapSpace (Local.part Local.pairCorner).toDiagram (model C)) _⦋0⦌}
    {k₀ : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk₀ : imageAt (pinnedι (diagramCells (model C))) k₀ = cornerBox y)
    (hk₀c : (squareColumns (pinned (diagramCells (model C))) (op ⦋1⦌)).app (op ⦋0⦌) k₀ =
      (idleColumn (pinPoint (pointCell π 0 0)), idleColumn (pinPoint (pointCell π 0 0))))
    {w : (isMarked_pinned (isSegalSpace_cells_row
      (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)) (isSegalSpace_cells_column
        (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))).isPinned.Cell
          (edgeOf (pinned (diagramCells (model C))) (Bridge.levelMap
            (SimplexCategory.σ (0 : Fin 1)) (pinPoint (pointCell π 0 0))) 0 1)
          (edgeOf (pinned (diagramCells (model C))) L 0 2)}
    (hwk : HoPoint.arrow w = HoArrow.ofEdge k₀)
    (φ : (isMarked_pinned (isSegalSpace_cells_row
      (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)) (isSegalSpace_cells_column
        (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))).isPinned.Cell
          (edgeOf (pinned (diagramCells (model C))) (Bridge.levelMap
            (SimplexCategory.σ (0 : Fin 1)) (pinPoint (pointCell π 0 0))) 0 1) (idArr a).edge)
    [IsIso φ]
    (hγ : w ≫ bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide) (by decide)
      i₀₁ i₁₂ = φ ≫ adj.unit)
    (hη : ∀ {g : a ⟶ a} (ψ : f₁ ≫ f₂ ⟶ g), IsIso (adj.unit ≫ ψ) → CellsDetectTurn adj.unit ψ)
    {d : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    {x : (arrowsInto (pinned (diagramCells (model C)) _⦋1⦌) d) _⦋0⦌}
    (hiso : ∀ r : (HigherCat.mapSpace (pinned (diagramCells (model C)) _⦋1⦌)
        (edgeTarget (pinned (diagramCells (model C)) _⦋1⦌) k₀) d) _⦋0⦌,
      (sourceIncl (pinned (diagramCells (model C)) _⦋1⦌) d _).app (op ⦋0⦌) r = x →
        ∀ v : (⟨edgeOf (pinned (diagramCells (model C))) L 0 2⟩ : HoPoint
            ((isMarked_pinned (isSegalSpace_cells_row
              (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)) (isSegalSpace_cells_column
                (Local.isSymmetricMonoidalComplete_curry_model hC)
                  (1 : ℕ))).isPinned.segal 1)) ⟶ ⟨d⟩,
          HoPoint.arrow v = ⟨edgeTarget _ k₀, d, SSet.π₀.mk r⟩ → IsIso (w ≫ v))
    (k : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hk : imageAt (pinnedι (diagramCells (model C))) k = cornerBox y)
    (hkc : (squareColumns (pinned (diagramCells (model C))) (op ⦋1⦌)).app (op ⦋0⦌) k =
      (idleColumn (pinPoint (pointCell π 0 0)), idleColumn (pinPoint (pointCell π 0 0))))
    (r : (HigherCat.mapSpace (pinned (diagramCells (model C)) _⦋1⦌)
      (edgeTarget (pinned (diagramCells (model C)) _⦋1⦌) k) d) _⦋0⦌)
    (hr : (sourceIncl (pinned (diagramCells (model C)) _⦋1⦌) d _).app (op ⦋0⦌) r = x) :
    CompositionDetectsTurn (HigherCat.mapSpace.point (pinned (diagramCells (model C)) _⦋1⦌) k
      rfl rfl) r := by
  obtain rfl := pinnedSquare_ext (hk.trans hk₀.symm) (hkc.trans hk₀c.symm)
  have : IsIso (bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide) (by decide)
      i₀₁ i₁₂) := isIso_bracket _ _
  obtain ⟨v, hv⟩ := HoPoint.exists_arrow_eq
    (hZ := ((isMarked_pinned (isSegalSpace_cells_row
      (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)) (isSegalSpace_cells_column
        (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))).isPinned.segal 1))
    (⟨edgeTarget _ k, d, SSet.π₀.mk r⟩ : HoArrow _)
    (p := ⟨edgeOf (pinned (diagramCells (model C))) L 0 2⟩) (q := ⟨d⟩)
    (congrArg (fun c : HoArrow _ => c.tgt) hwk).symm rfl
  exact compositionDetectsTurn_of_square
    (isCompleteSegalSpace_pinned_label (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel)
    (η := adj.unit) (fun ψ h => hη ψ h) w φ _ hγ hwk r hv (hiso r hr v hv) rfl

end FusionFieldTheory.RotationSphere
